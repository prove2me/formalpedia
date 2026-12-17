-- Prove2me | Definitions.hex_4d.hex_49.Def_OAIQ844VE564
-- name    : OAIQ844VE564
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:19:52.680617+00:00
-- url     : https://prove2.me/theorems/4d49db37-dfda-59d0-b529-d72ce3193fe5
-- title:
--   Definitions bundle OAIQ844VE564 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 779 declarations of OpenAI's Lean: 450 definitions and 329 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1000`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1006`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1007`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1008`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1009`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1014`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1015`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1022`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1024`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1027`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1029`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1034`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1036`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1054`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1057`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1067`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1070`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1078`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1081`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1083`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1085`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1087`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1092`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1095`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1223`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1230`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1254`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1287`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1289` and 410 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE555` and `OAIQ844VE556` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE569`, `OAIQ844VE570`, `OAIQ844VE571` and `OAIQ844VE572`.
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
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a2.hex_dd.Def_OAIQ844VE555
import Definitions.hex_c9.hex_46.Def_OAIQ844VE556

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence correction on a padded list

For small masks `x` and `y` congruent modulo `ℓ^s`, we transport each
`g * x` to `g * y` as `g` ranges over the repeated box. The matrix reduces
to the identity modulo `ℓ^b`.

Write `x⁻¹ * y` as a bounded word in elementary shifts divisible by `ℓ`,
using `ABC.Effective.Fold.Tiny.word`. Correct each shift by Hermite
interpolation and conjugate the correction by the permutation matching
the node offsets. Conjugation preserves the identity reduction. Applying
it again when composing the corrections avoids bounding prefixes of the word.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom alphabet)
open OAI.NumberTheory.ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open BoxAux

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {C : Setup P}

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {L : ℝ} (hL : span P 300 ≤ L) (A : SamplingPattern C (exp (-P.X / 5)))
include hL

omit hL in
@[reducible] noncomputable def ec47247_6126_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_138

omit hL in
@[reducible] noncomputable def ec47247_6126_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_140

omit hL in
@[reducible] noncomputable def ec47247_6126_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_128

omit hL in
@[reducible] noncomputable def ec47247_6126_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_128

omit hL in
@[reducible] noncomputable def ec47247_6126_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_140

omit hL in
@[reducible] noncomputable def ec47247_6126_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_141

omit hL in
@[reducible] noncomputable def ec47247_6126_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_141

omit hL in
@[reducible] noncomputable def ec47247_6126_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_145

omit hL in
@[reducible] noncomputable def ec47247_6126_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_119

omit hL in
@[reducible] noncomputable def ec47247_6126_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_138

omit hL in
theorem ec47247_6126_1_183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale y (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_111 P) y) (ec47247_6126_1_111 P) s n d :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec47247_6126_1_111 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_119

omit hL in
theorem ec47247_6126_1_190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec47247_6126_1_155 P) y) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_155 P) y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec47247_6126_1_155 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_145

omit hL in
@[reducible] noncomputable def ec47247_6126_1_195 :
    Nat :=
  ec47247_6126_1_161 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_201 :
    Nat :=
  ec47247_6126_1_191 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_204 :
    Nat :=
  ec47247_6126_1_172 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_208 :
    Nat :=
  ec47247_6126_1_158 (nat_lit 1)

omit hL in
theorem ec47247_6126_1_210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_169 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec47247_6126_1_169 P)

omit hL in
theorem ec47247_6126_1_215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y) b → @Eq.{1} Real x y → @Eq.{1} Real a b :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec47247_6126_1_169 P)

omit hL in
theorem ec47247_6126_1_216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y) b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) x y)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a b) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec47247_6126_1_169 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_217 :
    Nat :=
  ec47247_6126_1_159 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_221 :
    Nat :=
  ec47247_6126_1_165 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_227 :
    Nat :=
  ec47247_6126_1_162 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_233 :
    Nat :=
  ec47247_6126_1_180 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_240 :
    Nat :=
  ec47247_6126_1_173 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_249 :
    Nat :=
  ec47247_6126_1_185 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_251 :
    Nat :=
  ec47247_6126_1_182 (nat_lit 1)

omit hL in
theorem ec47247_6126_1_253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), (@LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_169 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec47247_6126_1_169 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit hL in
@[reducible] noncomputable def ec47247_6126_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_236

omit hL in
theorem ec47247_6126_1_259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_169 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_169 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec47247_6126_1_169 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_260 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_237

omit hL in
@[reducible] noncomputable def ec47247_6126_1_261 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_234

omit hL in
@[reducible] noncomputable def ec47247_6126_1_262 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_232

omit hL in
@[reducible] noncomputable def ec47247_6126_1_263 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_248

omit hL in
@[reducible] noncomputable def ec47247_6126_1_270 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_234

omit hL in
@[reducible] noncomputable def ec47247_6126_1_272 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_224

omit hL in
@[reducible] noncomputable def ec47247_6126_1_273 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_252

omit hL in
@[reducible] noncomputable def ec47247_6126_1_274 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_248

omit hL in
@[reducible] noncomputable def ec47247_6126_1_275 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_203

omit hL in
@[reducible] noncomputable def ec47247_6126_1_277 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_209

omit hL in
@[reducible] noncomputable def ec47247_6126_1_278 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_236

omit hL in
@[reducible] noncomputable def ec47247_6126_1_280 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_207

omit hL in
@[reducible] noncomputable def ec47247_6126_1_282 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_232

omit hL in
@[reducible] noncomputable def ec47247_6126_1_283 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_209

omit hL in
@[reducible] noncomputable def ec47247_6126_1_284 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_203

omit hL in
@[reducible] noncomputable def ec47247_6126_1_287 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_237

omit hL in
@[reducible] noncomputable def ec47247_6126_1_288 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_252

omit hL in
@[reducible] noncomputable def ec47247_6126_1_289 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_224

omit hL in
@[reducible] noncomputable def ec47247_6126_1_290 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_207

omit hL in
theorem ec47247_6126_1_293 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6126_1_252) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6126_1_252 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_252 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1056212) ec47247_6126_1_252

omit hL in
theorem ec47247_6126_1_294 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec47247_6126_1_236) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_236 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec47247_6126_1_236

omit hL in
@[reducible] noncomputable def ec47247_6126_1_296 :
    Nat :=
  ec47247_6126_1_273 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_298 :
    Nat :=
  ec47247_6126_1_277 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_301 :
    Nat :=
  ec47247_6126_1_288 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_302 :
    Nat :=
  Nat.mul (nat_lit 269104000) ec47247_6126_1_195

omit hL in
@[reducible] noncomputable def ec47247_6126_1_303 :
    Nat :=
  ec47247_6126_1_178 ec47247_6126_1_49

omit hL in
@[reducible] noncomputable def ec47247_6126_1_304 :
    Nat :=
  ec47247_6126_1_282 (nat_lit 1)

omit hL in
theorem ec47247_6126_1_308 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6126_1_252) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6126_1_252 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6126_1_252 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1056212) ec47247_6126_1_252 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6126_1_252 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1056212) ec47247_6126_1_252

omit hL in
theorem ec47247_6126_1_309 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec47247_6126_1_207) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec47247_6126_1_207

omit hL in
@[reducible] noncomputable def ec47247_6126_1_310 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_233

omit hL in
theorem ec47247_6126_1_311 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6126_1_252), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 s ec47247_6126_1_252 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1056212) ec47247_6126_1_252

omit hL in
theorem ec47247_6126_1_312 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6126_1_237) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_237 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec47247_6126_1_237

omit hL in
theorem ec47247_6126_1_316 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec47247_6126_1_207), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 s ec47247_6126_1_207 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec47247_6126_1_207

omit hL in
theorem ec47247_6126_1_320 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6126_1_237) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec47247_6126_1_237

omit hL in
theorem ec47247_6126_1_321 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec47247_6126_1_207) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6126_1_207 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6126_1_207 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1076) ec47247_6126_1_207 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6126_1_207 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec47247_6126_1_207

omit hL in
@[reducible] noncomputable def ec47247_6126_1_322 :
    Nat :=
  ec47247_6126_1_161 ec47247_6126_1_57

omit hL in
theorem ec47247_6126_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (A B : Prop), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_169 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → A → B) → A → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_169 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → B :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_169 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_327 :
    Nat :=
  ec47247_6126_1_287 (nat_lit 1)

omit hL in
theorem ec47247_6126_1_328 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6126_1_237), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 s ec47247_6126_1_237 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec47247_6126_1_237

omit hL in
@[reducible] noncomputable def ec47247_6126_1_329 :
    Nat :=
  ec47247_6126_1_290 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_330 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_221

omit hL in
@[reducible] noncomputable def ec47247_6126_1_331 :
    Nat :=
  ec47247_6126_1_278 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_333 :
    Nat :=
  ec47247_6126_1_289 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_334 :
    Nat :=
  ec47247_6126_1_165 ec47247_6126_1_13

omit hL in
@[reducible] noncomputable def ec47247_6126_1_336 :
    Nat :=
  ec47247_6126_1_272 (nat_lit 1)

omit hL in
theorem ec47247_6126_1_339 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6126_1_237) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec47247_6126_1_237 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec47247_6126_1_237

omit hL in
@[reducible] noncomputable def ec47247_6126_1_340 :
    Nat :=
  ec47247_6126_1_275 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_342 :
    Nat :=
  ec47247_6126_1_172 ec47247_6126_1_84

omit hL in
theorem ec47247_6126_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (a b : Real), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_169 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → @LE.le.{0} Real Real.instLE a b) → @LT.lt.{0} Real Real.instLT b a → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_169 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec47247_6126_1_169 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_344 :
    Nat :=
  ec47247_6126_1_182 ec47247_6126_1_65

omit hL in
@[reducible] noncomputable def ec47247_6126_1_345 :
    Nat :=
  ec47247_6126_1_191 ec47247_6126_1_49

omit hL in
@[reducible] noncomputable def ec47247_6126_1_346 :
    Nat :=
  ec47247_6126_1_263 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_347 :
    Nat :=
  ec47247_6126_1_274 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_349 :
    Nat :=
  ec47247_6126_1_162 ec47247_6126_1_57

omit hL in
theorem ec47247_6126_1_350 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec47247_6126_1_207) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6126_1_207 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_207 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec47247_6126_1_207

omit hL in
@[reducible] noncomputable def ec47247_6126_1_351 :
    Nat :=
  ec47247_6126_1_261 (nat_lit 1)

omit hL in
theorem ec47247_6126_1_352 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec47247_6126_1_236) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_236 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec47247_6126_1_236

omit hL in
@[reducible] noncomputable def ec47247_6126_1_353 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_227

omit hL in
@[reducible] noncomputable def ec47247_6126_1_354 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_217

omit hL in
theorem ec47247_6126_1_355 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec47247_6126_1_236), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 s ec47247_6126_1_236 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec47247_6126_1_236

omit hL in
@[reducible] noncomputable def ec47247_6126_1_356 :
    Nat :=
  ec47247_6126_1_284 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_358 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_251

omit hL in
@[reducible] noncomputable def ec47247_6126_1_359 :
    Nat :=
  Nat.mul (nat_lit 70) ec47247_6126_1_204

omit hL in
@[reducible] noncomputable def ec47247_6126_1_364 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec47247_6126_1_208

omit hL in
@[reducible] noncomputable def ec47247_6126_1_365 :
    Nat :=
  ec47247_6126_1_270 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_367 :
    Nat :=
  ec47247_6126_1_280 (nat_lit 1)

omit hL in
theorem ec47247_6126_1_369 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6126_1_252) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1056212) ec47247_6126_1_252

omit hL in
theorem ec47247_6126_1_373 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec47247_6126_1_236) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec47247_6126_1_236

omit hL in
theorem ec47247_6126_1_374 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec47247_6126_1_237) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_237 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec47247_6126_1_237

omit hL in
theorem ec47247_6126_1_376 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec47247_6126_1_252) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6126_1_252 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_252 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1056212) ec47247_6126_1_252

omit hL in
@[reducible] noncomputable def ec47247_6126_1_377 :
    Nat :=
  ec47247_6126_1_283 (nat_lit 1)

omit hL in
theorem ec47247_6126_1_378 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec47247_6126_1_236) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec47247_6126_1_236 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec47247_6126_1_236

omit hL in
@[reducible] noncomputable def ec47247_6126_1_379 :
    Nat :=
  ec47247_6126_1_257 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_381 :
    Nat :=
  ec47247_6126_1_159 ec47247_6126_1_13

omit hL in
@[reducible] noncomputable def ec47247_6126_1_382 :
    Nat :=
  ec47247_6126_1_173 ec47247_6126_1_84

omit hL in
@[reducible] noncomputable def ec47247_6126_1_383 :
    Nat :=
  Nat.mul (nat_lit 5) ec47247_6126_1_201

omit hL in
@[reducible] noncomputable def ec47247_6126_1_387 :
    Nat :=
  ec47247_6126_1_185 ec47247_6126_1_0

omit hL in
@[reducible] noncomputable def ec47247_6126_1_388 :
    Nat :=
  ec47247_6126_1_260 (nat_lit 1)

omit hL in
theorem ec47247_6126_1_389 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec47247_6126_1_207) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6126_1_207 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_207 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec47247_6126_1_207

omit hL in
@[reducible] noncomputable def ec47247_6126_1_392 :
    Nat :=
  ec47247_6126_1_262 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_394 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_360

omit hL in
@[reducible] noncomputable def ec47247_6126_1_395 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_380

omit hL in
@[reducible] noncomputable def ec47247_6126_1_396 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_380

omit hL in
@[reducible] noncomputable def ec47247_6126_1_397 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_348

omit hL in
@[reducible] noncomputable def ec47247_6126_1_398 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_348

omit hL in
@[reducible] noncomputable def ec47247_6126_1_399 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_385

omit hL in
@[reducible] noncomputable def ec47247_6126_1_400 :
    Nat → Nat :=
  Nat.add ec47247_6126_1_379

omit hL in
@[reducible] noncomputable def ec47247_6126_1_402 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_360

omit hL in
@[reducible] noncomputable def ec47247_6126_1_403 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_385

omit hL in
@[reducible] noncomputable def ec47247_6126_1_418 :
    Nat :=
  Nat.mul (nat_lit 7) ec47247_6126_1_346

omit hL in
@[reducible] noncomputable def ec47247_6126_1_420 :
    Nat :=
  ec47247_6126_1_274 ec47247_6126_1_20

omit hL in
@[reducible] noncomputable def ec47247_6126_1_421 :
    Nat :=
  ec47247_6126_1_402 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_422 :
    Nat :=
  ec47247_6126_1_282 ec47247_6126_1_31

omit hL in
@[reducible] noncomputable def ec47247_6126_1_425 :
    Nat :=
  ec47247_6126_1_280 ec47247_6126_1_27

omit hL in
@[reducible] noncomputable def ec47247_6126_1_426 :
    Nat :=
  ec47247_6126_1_289 ec47247_6126_1_42

omit hL in
@[reducible] noncomputable def ec47247_6126_1_427 :
    Nat :=
  ec47247_6126_1_287 ec47247_6126_1_34

omit hL in
theorem ec47247_6126_1_431 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) ec47247_6126_1_380) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 55670000) ec47247_6126_1_380 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec47247_6126_1_380

omit hL in
@[reducible] noncomputable def ec47247_6126_1_433 :
    Nat :=
  ec47247_6126_1_398 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_436 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_6126_1_333

omit hL in
@[reducible] noncomputable def ec47247_6126_1_439 :
    Nat :=
  ec47247_6126_1_288 ec47247_6126_1_77

omit hL in
@[reducible] noncomputable def ec47247_6126_1_441 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_6126_1_351

omit hL in
@[reducible] noncomputable def ec47247_6126_1_443 :
    Nat :=
  ec47247_6126_1_273 ec47247_6126_1_77

omit hL in
@[reducible] noncomputable def ec47247_6126_1_445 :
    Nat :=
  ec47247_6126_1_263 ec47247_6126_1_20

omit hL in
@[reducible] noncomputable def ec47247_6126_1_446 :
    Nat :=
  ec47247_6126_1_262 ec47247_6126_1_31

omit hL in
@[reducible] noncomputable def ec47247_6126_1_448 :
    Nat :=
  Nat.mul (nat_lit 2110567) ec47247_6126_1_365

omit hL in
@[reducible] noncomputable def ec47247_6126_1_449 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_6126_1_327

omit hL in
@[reducible] noncomputable def ec47247_6126_1_450 :
    Nat :=
  ec47247_6126_1_277 ec47247_6126_1_56

omit hL in
@[reducible] noncomputable def ec47247_6126_1_451 :
    Nat :=
  Nat.mul (nat_lit 263925) ec47247_6126_1_301

omit hL in
theorem ec47247_6126_1_456 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) ec47247_6126_1_380) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_380 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec47247_6126_1_380

omit hL in
@[reducible] noncomputable def ec47247_6126_1_457 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_6126_1_388

omit hL in
@[reducible] noncomputable def ec47247_6126_1_459 :
    Nat :=
  ec47247_6126_1_394 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_460 :
    Nat :=
  ec47247_6126_1_261 ec47247_6126_1_45

omit hL in
@[reducible] noncomputable def ec47247_6126_1_463 :
    Nat :=
  ec47247_6126_1_270 ec47247_6126_1_45

omit hL in
@[reducible] noncomputable def ec47247_6126_1_464 :
    Nat :=
  ec47247_6126_1_290 ec47247_6126_1_27

omit hL in
@[reducible] noncomputable def ec47247_6126_1_465 :
    Nat :=
  ec47247_6126_1_284 ec47247_6126_1_61

omit hL in
@[reducible] noncomputable def ec47247_6126_1_467 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6126_1_367

omit hL in
theorem ec47247_6126_1_468 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) ec47247_6126_1_380) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec47247_6126_1_380

omit hL in
@[reducible] noncomputable def ec47247_6126_1_469 :
    Nat :=
  Nat.mul (nat_lit 263925) ec47247_6126_1_296

omit hL in
@[reducible] noncomputable def ec47247_6126_1_470 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_331

omit hL in
@[reducible] noncomputable def ec47247_6126_1_477 :
    Nat :=
  ec47247_6126_1_275 ec47247_6126_1_61

omit hL in
@[reducible] noncomputable def ec47247_6126_1_478 :
    Nat :=
  ec47247_6126_1_272 ec47247_6126_1_42

omit hL in
@[reducible] noncomputable def ec47247_6126_1_479 :
    Nat :=
  Nat.mul (nat_lit 833) ec47247_6126_1_340

omit hL in
@[reducible] noncomputable def ec47247_6126_1_480 :
    Nat :=
  Nat.mul (nat_lit 269104000) ec47247_6126_1_351

omit hL in
theorem ec47247_6126_1_481 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) ec47247_6126_1_380) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_380 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec47247_6126_1_380

omit hL in
@[reducible] noncomputable def ec47247_6126_1_482 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_382

omit hL in
@[reducible] noncomputable def ec47247_6126_1_483 :
    Nat :=
  ec47247_6126_1_397 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_484 :
    Nat :=
  ec47247_6126_1_396 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_487 :
    Nat :=
  ec47247_6126_1_257 ec47247_6126_1_13

omit hL in
@[reducible] noncomputable def ec47247_6126_1_489 :
    Nat :=
  ec47247_6126_1_403 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_491 :
    Nat :=
  ec47247_6126_1_260 ec47247_6126_1_34

omit hL in
@[reducible] noncomputable def ec47247_6126_1_492 :
    Nat :=
  Nat.mul (nat_lit 20493) ec47247_6126_1_392

omit hL in
@[reducible] noncomputable def ec47247_6126_1_493 :
    Nat :=
  Nat.add ec47247_6126_1_345 (nat_lit 0)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_494 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6126_1_298

omit hL in
@[reducible] noncomputable def ec47247_6126_1_495 :
    Nat :=
  ec47247_6126_1_283 ec47247_6126_1_56

omit hL in
@[reducible] noncomputable def ec47247_6126_1_498 :
    Nat :=
  ec47247_6126_1_278 ec47247_6126_1_13

omit hL in
@[reducible] noncomputable def ec47247_6126_1_499 :
    Nat :=
  ec47247_6126_1_399 (nat_lit 1)

omit hL in
theorem ec47247_6126_1_500 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) ec47247_6126_1_380), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 s ec47247_6126_1_380 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec47247_6126_1_380

omit hL in
@[reducible] noncomputable def ec47247_6126_1_501 :
    Nat :=
  ec47247_6126_1_395 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_504 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 269103999)) ec47247_6126_1_353

omit hL in
@[reducible] noncomputable def ec47247_6126_1_505 :
    Nat → Nat :=
  Nat.add ec47247_6126_1_449

omit hL in
@[reducible] noncomputable def ec47247_6126_1_508 :
    Nat :=
  ec47247_6126_1_74 ec47247_6126_1_330

omit hL in
@[reducible] noncomputable def ec47247_6126_1_512 :
    Nat → Nat :=
  Nat.add ec47247_6126_1_470

omit hL in
@[reducible] noncomputable def ec47247_6126_1_515 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec47247_6126_1_358

omit hL in
@[reducible] noncomputable def ec47247_6126_1_520 :
    Nat :=
  Nat.mul (nat_lit 263925) ec47247_6126_1_489

omit hL in
@[reducible] noncomputable def ec47247_6126_1_522 :
    Nat :=
  ec47247_6126_1_280 ec47247_6126_1_144

omit hL in
@[reducible] noncomputable def ec47247_6126_1_523 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_421

omit hL in
@[reducible] noncomputable def ec47247_6126_1_524 :
    Nat :=
  ec47247_6126_1_290 ec47247_6126_1_144

omit hL in
@[reducible] noncomputable def ec47247_6126_1_525 :
    Nat :=
  ec47247_6126_1_270 ec47247_6126_1_122

omit hL in
@[reducible] noncomputable def ec47247_6126_1_526 :
    Nat :=
  ec47247_6126_1_277 ec47247_6126_1_127

omit hL in
@[reducible] noncomputable def ec47247_6126_1_529 :
    Nat :=
  ec47247_6126_1_399 ec47247_6126_1_50

omit hL in
@[reducible] noncomputable def ec47247_6126_1_531 :
    Nat :=
  Nat.mul (nat_lit 7) ec47247_6126_1_421

omit hL in
@[reducible] noncomputable def ec47247_6126_1_532 :
    Nat :=
  ec47247_6126_1_396 ec47247_6126_1_15

omit hL in
@[reducible] noncomputable def ec47247_6126_1_535 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_464

omit hL in
@[reducible] noncomputable def ec47247_6126_1_536 :
    Nat :=
  ec47247_6126_1_260 ec47247_6126_1_108

omit hL in
@[reducible] noncomputable def ec47247_6126_1_537 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6126_1_425

omit hL in
@[reducible] noncomputable def ec47247_6126_1_538 :
    Nat :=
  ec47247_6126_1_288 ec47247_6126_1_125

omit hL in
@[reducible] noncomputable def ec47247_6126_1_539 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6126_1_491

omit hL in
@[reducible] noncomputable def ec47247_6126_1_540 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_495

omit hL in
@[reducible] noncomputable def ec47247_6126_1_542 :
    Nat :=
  ec47247_6126_1_394 ec47247_6126_1_24

omit hL in
@[reducible] noncomputable def ec47247_6126_1_543 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_6126_1_426

omit hL in
@[reducible] noncomputable def ec47247_6126_1_544 :
    Nat :=
  ec47247_6126_1_395 ec47247_6126_1_15

omit hL in
@[reducible] noncomputable def ec47247_6126_1_545 :
    Nat :=
  ec47247_6126_1_402 ec47247_6126_1_24

omit hL in
@[reducible] noncomputable def ec47247_6126_1_549 :
    Nat :=
  ec47247_6126_1_397 ec47247_6126_1_40

omit hL in
@[reducible] noncomputable def ec47247_6126_1_550 :
    Nat :=
  ec47247_6126_1_257 ec47247_6126_1_140

omit hL in
@[reducible] noncomputable def ec47247_6126_1_551 :
    Nat :=
  ec47247_6126_1_289 ec47247_6126_1_121

omit hL in
@[reducible] noncomputable def ec47247_6126_1_552 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_6126_1_450

omit hL in
@[reducible] noncomputable def ec47247_6126_1_553 :
    Nat :=
  ec47247_6126_1_403 ec47247_6126_1_50

omit hL in
@[reducible] noncomputable def ec47247_6126_1_555 :
    Nat :=
  ec47247_6126_1_274 ec47247_6126_1_116

omit hL in
@[reducible] noncomputable def ec47247_6126_1_556 :
    Nat :=
  ec47247_6126_1_275 ec47247_6126_1_143

omit hL in
@[reducible] noncomputable def ec47247_6126_1_557 :
    Nat :=
  ec47247_6126_1_287 ec47247_6126_1_108

omit hL in
@[reducible] noncomputable def ec47247_6126_1_558 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_6126_1_484

omit hL in
@[reducible] noncomputable def ec47247_6126_1_560 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_483

omit hL in
@[reducible] noncomputable def ec47247_6126_1_561 :
    Nat :=
  ec47247_6126_1_263 ec47247_6126_1_116

omit hL in
@[reducible] noncomputable def ec47247_6126_1_562 :
    Nat :=
  Nat.mul (nat_lit 512) ec47247_6126_1_460

omit hL in
@[reducible] noncomputable def ec47247_6126_1_563 :
    Nat :=
  ec47247_6126_1_273 ec47247_6126_1_125

omit hL in
@[reducible] noncomputable def ec47247_6126_1_564 :
    Nat :=
  Nat.mul (nat_lit 595) ec47247_6126_1_445

omit hL in
@[reducible] noncomputable def ec47247_6126_1_569 :
    Nat :=
  Nat.mul (nat_lit 61479) ec47247_6126_1_501

omit hL in
@[reducible] noncomputable def ec47247_6126_1_570 :
    Nat :=
  ec47247_6126_1_398 ec47247_6126_1_40

omit hL in
@[reducible] noncomputable def ec47247_6126_1_571 :
    Nat :=
  ec47247_6126_1_283 ec47247_6126_1_127

omit hL in
@[reducible] noncomputable def ec47247_6126_1_572 :
    Nat :=
  ec47247_6126_1_278 ec47247_6126_1_140

omit hL in
@[reducible] noncomputable def ec47247_6126_1_573 :
    Nat :=
  ec47247_6126_1_262 ec47247_6126_1_146

omit hL in
@[reducible] noncomputable def ec47247_6126_1_574 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6126_1_501

omit hL in
@[reducible] noncomputable def ec47247_6126_1_575 :
    Nat :=
  Nat.mul (nat_lit 2110567) ec47247_6126_1_433

omit hL in
@[reducible] noncomputable def ec47247_6126_1_576 :
    Nat :=
  Nat.mul (nat_lit 7) ec47247_6126_1_483

omit hL in
@[reducible] noncomputable def ec47247_6126_1_577 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_6126_1_439

omit hL in
@[reducible] noncomputable def ec47247_6126_1_578 :
    Nat :=
  Nat.mul (nat_lit 10) ec47247_6126_1_420

omit hL in
@[reducible] noncomputable def ec47247_6126_1_579 :
    Nat :=
  Nat.mul (nat_lit 263925) ec47247_6126_1_459

omit hL in
@[reducible] noncomputable def ec47247_6126_1_581 :
    Nat :=
  ec47247_6126_1_284 ec47247_6126_1_143

omit hL in
@[reducible] noncomputable def ec47247_6126_1_583 :
    Nat :=
  ec47247_6126_1_272 ec47247_6126_1_121

omit hL in
@[reducible] noncomputable def ec47247_6126_1_586 :
    Nat :=
  ec47247_6126_1_282 ec47247_6126_1_146

omit hL in
@[reducible] noncomputable def ec47247_6126_1_587 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_498

omit hL in
@[reducible] noncomputable def ec47247_6126_1_588 :
    Nat :=
  Nat.mul (nat_lit 833) ec47247_6126_1_499

omit hL in
@[reducible] noncomputable def ec47247_6126_1_590 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_6126_1_463

omit hL in
@[reducible] noncomputable def ec47247_6126_1_591 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6126_1_478

omit hL in
@[reducible] noncomputable def ec47247_6126_1_593 :
    Nat :=
  Nat.mul (nat_lit 3519) ec47247_6126_1_427

omit hL in
theorem ec47247_6126_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_2 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_2 P) ec47247_6126_1_131)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_2 P) ec47247_6126_1_131)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec47247_6126_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_2 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_2 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_2 P) ec47247_6126_1_131) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_6126_1_2 P) ec47247_6126_1_131 (@Eq.refl.{1} Bool Bool.true)).2

omit hL in
@[reducible] noncomputable def ec47247_6126_1_597 :
    Nat → Nat :=
  Nat.add ec47247_6126_1_557

omit hL in
@[reducible] noncomputable def ec47247_6126_1_599 :
    Nat → Nat :=
  Nat.add ec47247_6126_1_574

omit hL in
@[reducible] noncomputable def ec47247_6126_1_600 :
    Nat → Nat :=
  Nat.add ec47247_6126_1_587

omit hL in
theorem ec47247_6126_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_2 P) ec47247_6126_1_131)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec47247_6126_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_2 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_594 P).2.1

omit hL in
@[reducible] noncomputable def ec47247_6126_1_605 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6126_1_573

omit hL in
@[reducible] noncomputable def ec47247_6126_1_607 :
    Nat :=
  ec47247_6126_1_396 ec47247_6126_1_109

omit hL in
@[reducible] noncomputable def ec47247_6126_1_608 :
    Nat :=
  ec47247_6126_1_397 ec47247_6126_1_132

omit hL in
@[reducible] noncomputable def ec47247_6126_1_609 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6126_1_557

omit hL in
@[reducible] noncomputable def ec47247_6126_1_610 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_6126_1_563

omit hL in
@[reducible] noncomputable def ec47247_6126_1_611 :
    Nat :=
  Nat.add ec47247_6126_1_570 (nat_lit 0)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_613 :
    Nat :=
  ec47247_6126_1_403 ec47247_6126_1_137

omit hL in
@[reducible] noncomputable def ec47247_6126_1_614 :
    Nat :=
  ec47247_6126_1_395 ec47247_6126_1_109

omit hL in
@[reducible] noncomputable def ec47247_6126_1_618 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6126_1_555

omit hL in
@[reducible] noncomputable def ec47247_6126_1_619 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6126_1_571

omit hL in
@[reducible] noncomputable def ec47247_6126_1_620 :
    Nat :=
  Nat.mul (nat_lit 12800) ec47247_6126_1_586

omit hL in
@[reducible] noncomputable def ec47247_6126_1_624 :
    Nat :=
  Nat.mul (nat_lit 512) ec47247_6126_1_581

omit hL in
@[reducible] noncomputable def ec47247_6126_1_627 :
    Nat :=
  ec47247_6126_1_399 ec47247_6126_1_137

omit hL in
@[reducible] noncomputable def ec47247_6126_1_629 :
    Nat :=
  ec47247_6126_1_398 ec47247_6126_1_132

omit hL in
@[reducible] noncomputable def ec47247_6126_1_630 :
    Nat :=
  ec47247_6126_1_394 ec47247_6126_1_123

omit hL in
@[reducible] noncomputable def ec47247_6126_1_633 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_572

omit hL in
@[reducible] noncomputable def ec47247_6126_1_634 :
    Nat :=
  Nat.add ec47247_6126_1_542 (nat_lit 0)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_635 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_6126_1_529

omit hL in
@[reducible] noncomputable def ec47247_6126_1_636 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6126_1_544

omit hL in
@[reducible] noncomputable def ec47247_6126_1_639 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_524

omit hL in
@[reducible] noncomputable def ec47247_6126_1_640 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_532

omit hL in
@[reducible] noncomputable def ec47247_6126_1_641 :
    Nat :=
  ec47247_6126_1_402 ec47247_6126_1_123

omit hL in
@[reducible] noncomputable def ec47247_6126_1_642 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6126_1_536

omit hL in
@[reducible] noncomputable def ec47247_6126_1_644 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2610577)) ec47247_6126_1_523

omit hL in
@[reducible] noncomputable def ec47247_6126_1_647 :
    Nat → Nat :=
  Nat.add ec47247_6126_1_633

omit hL in
@[reducible] noncomputable def ec47247_6126_1_648 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20876293)) ec47247_6126_1_560

omit hL in
theorem ec47247_6126_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_155 P) ec47247_6126_1_151)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec47247_6126_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_155 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_6126_1_155 P) ec47247_6126_1_151 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hL in
@[reducible] noncomputable def ec47247_6126_1_656 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_6126_1_608

omit hL in
@[reducible] noncomputable def ec47247_6126_1_658 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_6126_1_641

omit hL in
@[reducible] noncomputable def ec47247_6126_1_664 :
    Nat :=
  ec47247_6126_1_396 ec47247_6126_1_223

omit hL in
@[reducible] noncomputable def ec47247_6126_1_665 :
    Nat :=
  ec47247_6126_1_402 ec47247_6126_1_226

omit hL in
@[reducible] noncomputable def ec47247_6126_1_666 :
    Nat :=
  Nat.mul (nat_lit 10) ec47247_6126_1_629

omit hL in
@[reducible] noncomputable def ec47247_6126_1_670 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6126_1_614

omit hL in
@[reducible] noncomputable def ec47247_6126_1_674 :
    Nat :=
  ec47247_6126_1_403 ec47247_6126_1_200

omit hL in
@[reducible] noncomputable def ec47247_6126_1_675 :
    Nat :=
  ec47247_6126_1_399 ec47247_6126_1_200

omit hL in
@[reducible] noncomputable def ec47247_6126_1_679 :
    Nat :=
  Nat.mul (nat_lit 10) ec47247_6126_1_630

omit hL in
@[reducible] noncomputable def ec47247_6126_1_680 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_607

omit hL in
@[reducible] noncomputable def ec47247_6126_1_681 :
    Nat :=
  ec47247_6126_1_397 ec47247_6126_1_193

omit hL in
@[reducible] noncomputable def ec47247_6126_1_682 :
    Nat :=
  ec47247_6126_1_395 ec47247_6126_1_223

omit hL in
@[reducible] noncomputable def ec47247_6126_1_684 :
    Nat :=
  Nat.add ec47247_6126_1_387 ec47247_6126_1_249

omit hL in
@[reducible] noncomputable def ec47247_6126_1_686 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5119)) ec47247_6126_1_611

omit hL in
@[reducible] noncomputable def ec47247_6126_1_687 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec47247_6126_1_634

omit hL in
@[reducible] noncomputable def ec47247_6126_1_688 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_659

omit hL in
@[reducible] noncomputable def ec47247_6126_1_689 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_659

omit hL in
@[reducible] noncomputable def ec47247_6126_1_696 :
    Nat :=
  Nat.mul (nat_lit 6400) ec47247_6126_1_664

omit hL in
@[reducible] noncomputable def ec47247_6126_1_698 :
    Nat :=
  Nat.mul (nat_lit 64) ec47247_6126_1_665

omit hL in
@[reducible] noncomputable def ec47247_6126_1_700 :
    Nat :=
  Nat.add ec47247_6126_1_322 ec47247_6126_1_302

omit hL in
@[reducible] noncomputable def ec47247_6126_1_701 :
    Nat :=
  ec47247_6126_1_689 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_704 :
    Nat :=
  Nat.add ec47247_6126_1_364 ec47247_6126_1_344

omit hL in
@[reducible] noncomputable def ec47247_6126_1_705 :
    Nat :=
  Nat.add ec47247_6126_1_383 ec47247_6126_1_303

omit hL in
@[reducible] noncomputable def ec47247_6126_1_707 :
    Nat :=
  Nat.mul (nat_lit 512) ec47247_6126_1_675

omit hL in
@[reducible] noncomputable def ec47247_6126_1_711 :
    Nat :=
  Nat.mul (nat_lit 512) ec47247_6126_1_681

omit hL in
@[reducible] noncomputable def ec47247_6126_1_718 :
    Nat :=
  Nat.add ec47247_6126_1_354 ec47247_6126_1_334

omit hL in
@[reducible] noncomputable def ec47247_6126_1_726 :
    Nat :=
  ec47247_6126_1_688 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_741 :
    Nat :=
  ec47247_6126_1_400 ec47247_6126_1_487

omit hL in
@[reducible] noncomputable def ec47247_6126_1_744 :
    Nat :=
  ec47247_6126_1_688 ec47247_6126_1_79

omit hL in
@[reducible] noncomputable def ec47247_6126_1_748 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_726

omit hL in
@[reducible] noncomputable def ec47247_6126_1_751 :
    Nat :=
  Nat.mul (nat_lit 70) ec47247_6126_1_726

omit hL in
@[reducible] noncomputable def ec47247_6126_1_753 :
    Nat :=
  ec47247_6126_1_689 ec47247_6126_1_79

omit hL in
@[reducible] noncomputable def ec47247_6126_1_763 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_701

omit hL in
@[reducible] noncomputable def ec47247_6126_1_772 :
    Nat :=
  ec47247_6126_1_688 ec47247_6126_1_115

omit hL in
@[reducible] noncomputable def ec47247_6126_1_773 :
    Nat :=
  ec47247_6126_1_597 ec47247_6126_1_388

omit hL in
@[reducible] noncomputable def ec47247_6126_1_776 :
    Nat :=
  ec47247_6126_1_689 ec47247_6126_1_115

omit hL in
@[reducible] noncomputable def ec47247_6126_1_791 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_753

omit hL in
@[reducible] noncomputable def ec47247_6126_1_797 :
    Nat :=
  ec47247_6126_1_400 ec47247_6126_1_550

omit hL in
@[reducible] noncomputable def ec47247_6126_1_804 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_744

omit hL in
theorem ec47247_6126_1_805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_6126_1_768 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_768 P))) (ec47247_6126_1_768 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_6126_1_768 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_808 :
    Nat :=
  Nat.add ec47247_6126_1_522 ec47247_6126_1_329

omit hL in
theorem ec47247_6126_1_809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_768 P))) (ec47247_6126_1_768 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_805 P).2

omit hL in
theorem ec47247_6126_1_810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_766 P))) (ec47247_6126_1_766 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_6126_1_766 P)).2

omit hL in
theorem ec47247_6126_1_811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_6126_1_768 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_805 P).1

omit hL in
theorem ec47247_6126_1_814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_119 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P)

omit hL in
theorem ec47247_6126_1_817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_119 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P)

omit hL in
theorem ec47247_6126_1_819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P) ec47247_6126_1_119 (ec47247_6126_1_678 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_820 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1383505805528216371129)) ec47247_6126_1_748

omit hL in
@[reducible] noncomputable def ec47247_6126_1_826 :
    Nat :=
  Nat.add ec47247_6126_1_578 ec47247_6126_1_418

omit hL in
@[reducible] noncomputable def ec47247_6126_1_827 :
    Nat :=
  Nat.add ec47247_6126_1_538 ec47247_6126_1_443

omit hL in
theorem ec47247_6126_1_828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_822 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_822 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_831 :
    Nat :=
  Nat.add ec47247_6126_1_448 ec47247_6126_1_562

omit hL in
@[reducible] noncomputable def ec47247_6126_1_832 :
    Nat :=
  Nat.add ec47247_6126_1_494 ec47247_6126_1_540

omit hL in
@[reducible] noncomputable def ec47247_6126_1_834 :
    Nat :=
  Nat.add ec47247_6126_1_427 ec47247_6126_1_536

omit hL in
@[reducible] noncomputable def ec47247_6126_1_838 :
    Nat :=
  Nat.add ec47247_6126_1_425 ec47247_6126_1_524

omit hL in
@[reducible] noncomputable def ec47247_6126_1_839 :
    Nat :=
  ec47247_6126_1_597 ec47247_6126_1_491

omit hL in
@[reducible] noncomputable def ec47247_6126_1_840 :
    Nat :=
  Nat.add ec47247_6126_1_556 ec47247_6126_1_477

omit hL in
@[reducible] noncomputable def ec47247_6126_1_842 :
    Nat :=
  ec47247_6126_1_505 ec47247_6126_1_539

omit hL in
@[reducible] noncomputable def ec47247_6126_1_845 :
    Nat :=
  ec47247_6126_1_688 ec47247_6126_1_244

omit hL in
@[reducible] noncomputable def ec47247_6126_1_846 :
    Nat :=
  Nat.add ec47247_6126_1_467 ec47247_6126_1_535

omit hL in
@[reducible] noncomputable def ec47247_6126_1_848 :
    Nat :=
  Nat.add ec47247_6126_1_525 ec47247_6126_1_441

omit hL in
@[reducible] noncomputable def ec47247_6126_1_849 :
    Nat :=
  Nat.add ec47247_6126_1_436 ec47247_6126_1_591

omit hL in
@[reducible] noncomputable def ec47247_6126_1_856 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_853

omit hL in
@[reducible] noncomputable def ec47247_6126_1_857 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_853

omit hL in
@[reducible] noncomputable def ec47247_6126_1_858 :
    Nat :=
  ec47247_6126_1_58 ec47247_6126_1_773

omit hL in
@[reducible] noncomputable def ec47247_6126_1_859 :
    Nat :=
  ec47247_6126_1_6 ec47247_6126_1_808

omit hL in
@[reducible] noncomputable def ec47247_6126_1_863 :
    Nat :=
  ec47247_6126_1_505 ec47247_6126_1_642

omit hL in
@[reducible] noncomputable def ec47247_6126_1_864 :
    Nat :=
  ec47247_6126_1_856 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_865 :
    Nat :=
  Nat.add ec47247_6126_1_624 ec47247_6126_1_479

omit hL in
@[reducible] noncomputable def ec47247_6126_1_866 :
    Nat :=
  ec47247_6126_1_857 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_870 :
    Nat :=
  Nat.add ec47247_6126_1_543 ec47247_6126_1_583

omit hL in
@[reducible] noncomputable def ec47247_6126_1_875 :
    Nat :=
  Nat.add ec47247_6126_1_451 ec47247_6126_1_610

omit hL in
@[reducible] noncomputable def ec47247_6126_1_879 :
    Nat :=
  ec47247_6126_1_688 ec47247_6126_1_299

omit hL in
@[reducible] noncomputable def ec47247_6126_1_880 :
    Nat :=
  Nat.add ec47247_6126_1_605 ec47247_6126_1_422

omit hL in
@[reducible] noncomputable def ec47247_6126_1_881 :
    Nat :=
  Nat.add ec47247_6126_1_492 ec47247_6126_1_620

omit hL in
@[reducible] noncomputable def ec47247_6126_1_886 :
    Nat :=
  ec47247_6126_1_689 ec47247_6126_1_299

omit hL in
theorem ec47247_6126_1_888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec47247_6126_1_769) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec47247_6126_1_769 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hL in
@[reducible] noncomputable def ec47247_6126_1_889 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec47247_6126_1_832

omit hL in
@[reducible] noncomputable def ec47247_6126_1_890 :
    Nat :=
  ec47247_6126_1_63 ec47247_6126_1_831

omit hL in
@[reducible] noncomputable def ec47247_6126_1_891 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec47247_6126_1_826

omit hL in
@[reducible] noncomputable def ec47247_6126_1_892 :
    Nat :=
  ec47247_6126_1_58 ec47247_6126_1_834

omit hL in
@[reducible] noncomputable def ec47247_6126_1_894 :
    Nat :=
  ec47247_6126_1_85 ec47247_6126_1_827

omit hL in
@[reducible] noncomputable def ec47247_6126_1_897 :
    Nat :=
  ec47247_6126_1_6 ec47247_6126_1_838

omit hL in
@[reducible] noncomputable def ec47247_6126_1_898 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec47247_6126_1_849

omit hL in
@[reducible] noncomputable def ec47247_6126_1_899 :
    Nat :=
  ec47247_6126_1_58 ec47247_6126_1_839

omit hL in
@[reducible] noncomputable def ec47247_6126_1_900 :
    Nat :=
  ec47247_6126_1_30 ec47247_6126_1_840

omit hL in
@[reducible] noncomputable def ec47247_6126_1_906 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6126_1_864

omit hL in
@[reducible] noncomputable def ec47247_6126_1_909 :
    Nat :=
  Nat.add ec47247_6126_1_520 ec47247_6126_1_635

omit hL in
@[reducible] noncomputable def ec47247_6126_1_910 :
    Nat :=
  Nat.add ec47247_6126_1_618 ec47247_6126_1_564

omit hL in
@[reducible] noncomputable def ec47247_6126_1_911 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_12

omit hL in
@[reducible] noncomputable def ec47247_6126_1_915 :
    Nat :=
  ec47247_6126_1_689 ec47247_6126_1_407

omit hL in
@[reducible] noncomputable def ec47247_6126_1_916 :
    Nat :=
  ec47247_6126_1_599 ec47247_6126_1_640

omit hL in
@[reducible] noncomputable def ec47247_6126_1_918 :
    Nat :=
  ec47247_6126_1_688 ec47247_6126_1_407

omit hL in
@[reducible] noncomputable def ec47247_6126_1_919 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_12

omit hL in
@[reducible] noncomputable def ec47247_6126_1_924 :
    Nat :=
  Nat.add ec47247_6126_1_552 ec47247_6126_1_619

omit hL in
@[reducible] noncomputable def ec47247_6126_1_926 :
    Nat :=
  Nat.add ec47247_6126_1_537 ec47247_6126_1_639

omit hL in
theorem ec47247_6126_1_929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_6126_1_893 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_893 P))) (ec47247_6126_1_893 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_6126_1_893 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_930 :
    Nat :=
  Nat.add ec47247_6126_1_593 ec47247_6126_1_642

omit hL in
@[reducible] noncomputable def ec47247_6126_1_933 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6126_1_879

omit hL in
theorem ec47247_6126_1_938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_6126_1_893 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_929 P).1

omit hL in
theorem ec47247_6126_1_939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_893 P))) (ec47247_6126_1_893 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_929 P).2

omit hL in
@[reducible] noncomputable def ec47247_6126_1_940 :
    Nat :=
  ec47247_6126_1_58 ec47247_6126_1_870

omit hL in
@[reducible] noncomputable def ec47247_6126_1_941 :
    Nat :=
  ec47247_6126_1_73 ec47247_6126_1_880

omit hL in
@[reducible] noncomputable def ec47247_6126_1_942 :
    Nat :=
  ec47247_6126_1_76 ec47247_6126_1_881

omit hL in
@[reducible] noncomputable def ec47247_6126_1_943 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_152

omit hL in
@[reducible] noncomputable def ec47247_6126_1_946 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_6126_1_911

omit hL in
@[reducible] noncomputable def ec47247_6126_1_949 :
    Nat :=
  Nat.add ec47247_6126_1_666 ec47247_6126_1_576

omit hL in
@[reducible] noncomputable def ec47247_6126_1_953 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_152

omit hL in
@[reducible] noncomputable def ec47247_6126_1_958 :
    Nat :=
  ec47247_6126_1_688 ec47247_6126_1_584

omit hL in
@[reducible] noncomputable def ec47247_6126_1_961 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_918

omit hL in
@[reducible] noncomputable def ec47247_6126_1_965 :
    Nat :=
  ec47247_6126_1_599 ec47247_6126_1_680

omit hL in
@[reducible] noncomputable def ec47247_6126_1_966 :
    Nat :=
  Nat.add ec47247_6126_1_553 ec47247_6126_1_674

omit hL in
@[reducible] noncomputable def ec47247_6126_1_967 :
    Nat :=
  ec47247_6126_1_689 ec47247_6126_1_584

omit hL in
@[reducible] noncomputable def ec47247_6126_1_973 :
    Nat :=
  Nat.add ec47247_6126_1_679 ec47247_6126_1_531

omit hL in
@[reducible] noncomputable def ec47247_6126_1_979 :
    Nat :=
  ec47247_6126_1_6 ec47247_6126_1_924

omit hL in
@[reducible] noncomputable def ec47247_6126_1_980 :
    Nat :=
  Nat.add ec47247_6126_1_508 ec47247_6126_1_718

omit hL in
theorem ec47247_6126_1_981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_6126_1_964 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_964 P))) (ec47247_6126_1_964 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_6126_1_964 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_983 :
    Nat :=
  ec47247_6126_1_48 ec47247_6126_1_910

omit hL in
theorem ec47247_6126_1_985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_6126_1_947 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_947 P))) (ec47247_6126_1_947 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_6126_1_947 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_989 :
    Nat :=
  ec47247_6126_1_41 ec47247_6126_1_916

omit hL in
@[reducible] noncomputable def ec47247_6126_1_990 :
    Nat :=
  ec47247_6126_1_30 ec47247_6126_1_909

omit hL in
theorem ec47247_6126_1_996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_964 P))) (ec47247_6126_1_964 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_981 P).2

omit hL in
theorem ec47247_6126_1_997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_947 P))) (ec47247_6126_1_947 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_985 P).2

omit hL in
@[reducible] noncomputable def ec47247_6126_1_998 :
    Nat :=
  Nat.add ec47247_6126_1_575 ec47247_6126_1_711

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1000 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_228

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1006 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_228

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1007 :
    Nat :=
  Nat.add ec47247_6126_1_636 ec47247_6126_1_682

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1008 :
    Nat :=
  Nat.add ec47247_6126_1_588 ec47247_6126_1_707

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1009 :
    Nat :=
  ec47247_6126_1_688 ec47247_6126_1_604

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1014 :
    Nat :=
  Nat.add ec47247_6126_1_579 ec47247_6126_1_698

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1015 :
    Nat :=
  Nat.mul (nat_lit 5) ec47247_6126_1_967

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1022 :
    Nat :=
  ec47247_6126_1_689 ec47247_6126_1_604

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1024 :
    Nat :=
  Nat.add ec47247_6126_1_569 ec47247_6126_1_696

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1027 :
    Nat :=
  Nat.mul (nat_lit 69) ec47247_6126_1_943

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1029 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_953

omit hL in
theorem ec47247_6126_1_1031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec47247_6126_1_999 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_999 P))) (ec47247_6126_1_999 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec47247_6126_1_999 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1033 :
    Nat :=
  ec47247_6126_1_29 ec47247_6126_1_949

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1034 :
    Nat :=
  ec47247_6126_1_41 ec47247_6126_1_965

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1036 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec47247_6126_1_973

omit hL in
theorem ec47247_6126_1_1044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec47247_6126_1_999 P))) (ec47247_6126_1_999 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_1031 P).2

omit hL in
theorem ec47247_6126_1_1045 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_732 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_6126_1_732 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec47247_6126_1_2 P) ec47247_6126_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1054 :
    Nat :=
  Nat.add ec47247_6126_1_670 ec47247_6126_1_682

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1057 :
    Nat :=
  Nat.add ec47247_6126_1_741 ec47247_6126_1_572

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1067 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_332

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1070 :
    Nat :=
  Nat.add ec47247_6126_1_797 ec47247_6126_1_498

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1078 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_332

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1081 :
    Nat :=
  ec47247_6126_1_48 ec47247_6126_1_1014

omit hL in
theorem ec47247_6126_1_1082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_987 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_987 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_6126_1_987 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_6126_1_987 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_987 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_987 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_987 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_987 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_987 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_987 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_987 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_987 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1083 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13101650)) ec47247_6126_1_1029

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1085 :
    Nat :=
  ec47247_6126_1_85 ec47247_6126_1_1008

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1087 :
    Nat :=
  ec47247_6126_1_48 ec47247_6126_1_998

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1092 :
    Nat :=
  ec47247_6126_1_6 ec47247_6126_1_1024

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1095 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_461

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1120 :
    Nat → Nat :=
  Nat.add ec47247_6126_1_1092

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1128 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_461

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1140 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_568

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1150 :
    Nat :=
  Nat.add ec47247_6126_1_590 ec47247_6126_1_848

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1151 :
    Nat :=
  Nat.mul (nat_lit 594) ec47247_6126_1_1128

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1152 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_568

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1157 :
    Nat :=
  Nat.mul (nat_lit 3) ec47247_6126_1_1095

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1165 :
    Nat :=
  Nat.mul (nat_lit 100) ec47247_6126_1_1095

omit hL in
theorem ec47247_6126_1_1167 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948 ec47247_6126_1_203 ec47247_6126_1_948 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948

omit hL in
theorem ec47247_6126_1_1169 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948

omit hL in
theorem ec47247_6126_1_1171 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959

omit hL in
theorem ec47247_6126_1_1177 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_203 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948

omit hL in
theorem ec47247_6126_1_1178 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959

omit hL in
theorem ec47247_6126_1_1180 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_203 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948

omit hL in
theorem ec47247_6126_1_1181 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959

omit hL in
theorem ec47247_6126_1_1183 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959 ec47247_6126_1_232 ec47247_6126_1_959 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959

omit hL in
theorem ec47247_6126_1_1187 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1170 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1170 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1170

omit hL in
theorem ec47247_6126_1_1190 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1170 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1170 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1170

omit hL in
theorem ec47247_6126_1_1191 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1174 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1174 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1174

omit hL in
theorem ec47247_6126_1_1198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) {a₁ a₂ : @ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)} (f : @ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j) → Prop), @Eq.{1} (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @congrArg.{1, 1} (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) Prop

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1214 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_628

omit hL in
theorem ec47247_6126_1_1216 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1170 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1170 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1170

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1223 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_628

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1230 :
    Nat :=
  ec47247_6126_1_30 ec47247_6126_1_1150

omit hL in
theorem ec47247_6126_1_1231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_1041 P) ec47247_6126_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec47247_6126_1_1041 P) ec47247_6126_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1239 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_663

omit hL in
theorem ec47247_6126_1_1247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1040 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1040 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_252 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_293 (ec47247_6126_1_1040 P)

omit hL in
theorem ec47247_6126_1_1250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1040 P) ec47247_6126_1_252 (ec47247_6126_1_1040 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_311 (ec47247_6126_1_1040 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1254 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_663

omit hL in
theorem ec47247_6126_1_1259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1040 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1040 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_369 (ec47247_6126_1_1040 P)

omit hL in
theorem ec47247_6126_1_1260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1040 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1040 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_252 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_376 (ec47247_6126_1_1040 P)

omit hL in
theorem ec47247_6126_1_1263 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094 ec47247_6126_1_141 ec47247_6126_1_1094 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094

omit hL in
theorem ec47247_6126_1_1265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1056 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1056 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_237 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_374 (ec47247_6126_1_1056 P)

omit hL in
theorem ec47247_6126_1_1266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1255 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1255 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1255 P)

omit hL in
theorem ec47247_6126_1_1270 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_141 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094

omit hL in
theorem ec47247_6126_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1056 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1056 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_320 (ec47247_6126_1_1056 P)

omit hL in
theorem ec47247_6126_1_1275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1056 P) ec47247_6126_1_237 (ec47247_6126_1_1056 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_328 (ec47247_6126_1_1056 P)

omit hL in
theorem ec47247_6126_1_1277 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_141 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094

omit hL in
theorem ec47247_6126_1_1278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1255 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1255 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_1255 P)

omit hL in
theorem ec47247_6126_1_1281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1056 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1056 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_237 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_312 (ec47247_6126_1_1056 P)

omit hL in
theorem ec47247_6126_1_1282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_1041 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_1041 P) ec47247_6126_1_105)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_1041 P) ec47247_6126_1_105)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec47247_6126_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_1041 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_1041 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_1041 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_1041 P) ec47247_6126_1_105) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec47247_6126_1_1041 P) ec47247_6126_1_105 (@Eq.refl.{1} Bool Bool.true)).2

omit hL in
theorem ec47247_6126_1_1286 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1268 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1268 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1268

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1287 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_1254

omit hL in
theorem ec47247_6126_1_1288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1274 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1274 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1274 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1289 :
    Nat :=
  Nat.add ec47247_6126_1_791 ec47247_6126_1_751

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1290 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_703

omit hL in
theorem ec47247_6126_1_1302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1274 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1274 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_1274 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1304 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_703

omit hL in
theorem ec47247_6126_1_1305 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1268 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1268 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1268

omit hL in
theorem ec47247_6126_1_1321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_1041 P) ec47247_6126_1_105)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec47247_6126_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_1041 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_1282 P).2.1

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1328 :
    Nat :=
  Nat.add ec47247_6126_1_966 ec47247_6126_1_627

omit hL in
theorem ec47247_6126_1_1333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec47247_6126_1_1193 P)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec47247_6126_1_1193 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec47247_6126_1_1193 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_164 (ec47247_6126_1_1193 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1342 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_752

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1348 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_752

omit hL in
theorem ec47247_6126_1_1354 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218

omit hL in
theorem ec47247_6126_1_1360 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218

omit hL in
theorem ec47247_6126_1_1362 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218 ec47247_6126_1_138 ec47247_6126_1_1218 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1364 :
    Nat :=
  Nat.mul (nat_lit 6) ec47247_6126_1_1342

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1366 :
    Nat :=
  ec47247_6126_1_600 ec47247_6126_1_1057

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1367 :
    Nat :=
  Nat.add ec47247_6126_1_1054 ec47247_6126_1_532

omit hL in
theorem ec47247_6126_1_1368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_1197 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1197 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_1197 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1197 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_1197 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_1197 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_1197 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_1197 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_1197 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_1197 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_169 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_1197 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_169 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_1197 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_259 P (ec47247_6126_1_1197 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1373 :
    Nat :=
  Nat.add ec47247_6126_1_1007 ec47247_6126_1_607

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1375 :
    Nat :=
  ec47247_6126_1_856 ec47247_6126_1_799

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1382 :
    Nat :=
  ec47247_6126_1_857 ec47247_6126_1_799

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1394 :
    Nat :=
  Nat.mul (nat_lit 256) ec47247_6126_1_1348

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1397 :
    Nat :=
  ec47247_6126_1_29 ec47247_6126_1_1328

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1417 :
    Nat :=
  ec47247_6126_1_647 ec47247_6126_1_1070

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1419 :
    Nat :=
  ec47247_6126_1_43 ec47247_6126_1_1373

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1423 :
    Nat :=
  ec47247_6126_1_43 ec47247_6126_1_1367

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1427 :
    Nat :=
  Nat.add ec47247_6126_1_686 ec47247_6126_1_1033

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1444 :
    Nat :=
  Nat.add ec47247_6126_1_763 ec47247_6126_1_967

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1447 :
    Nat :=
  Nat.add ec47247_6126_1_1081 ec47247_6126_1_644

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1448 :
    Nat :=
  Nat.add ec47247_6126_1_1087 ec47247_6126_1_648

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1450 :
    Nat :=
  Nat.add ec47247_6126_1_687 ec47247_6126_1_1036

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1453 :
    Nat :=
  Nat.add ec47247_6126_1_776 ec47247_6126_1_933

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1454 :
    Nat :=
  Nat.add ec47247_6126_1_842 ec47247_6126_1_892

omit hL in
theorem ec47247_6126_1_1460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_1197 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_169 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_1197 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_1368 P).2.2.2.2.2.2.2.2.2.2.1

omit hL in
theorem ec47247_6126_1_1461 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271 d t :=
  ec47247_6126_1_468 ec47247_6126_1_1271

omit hL in
theorem ec47247_6126_1_1463 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271 ec47247_6126_1_380 ec47247_6126_1_1271 :=
  ec47247_6126_1_500 ec47247_6126_1_1271

omit hL in
theorem ec47247_6126_1_1468 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_380 d) :=
  ec47247_6126_1_456 ec47247_6126_1_1273

omit hL in
theorem ec47247_6126_1_1469 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_380 d) :=
  ec47247_6126_1_481 ec47247_6126_1_1271

omit hL in
theorem ec47247_6126_1_1475 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_380 d) :=
  ec47247_6126_1_456 ec47247_6126_1_1271

omit hL in
theorem ec47247_6126_1_1477 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273 ec47247_6126_1_380 ec47247_6126_1_1273 :=
  ec47247_6126_1_500 ec47247_6126_1_1273

omit hL in
theorem ec47247_6126_1_1479 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_380 d) :=
  ec47247_6126_1_481 ec47247_6126_1_1273

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1487 :
    Nat :=
  Nat.add ec47247_6126_1_915 ec47247_6126_1_845

omit hL in
theorem ec47247_6126_1_1489 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273 d t :=
  ec47247_6126_1_468 ec47247_6126_1_1273

omit hL in
theorem ec47247_6126_1_1490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P)

omit hL in
theorem ec47247_6126_1_1491 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1482 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1482 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1482

omit hL in
theorem ec47247_6126_1_1492 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1470

omit hL in
theorem ec47247_6126_1_1493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P) ec47247_6126_1_145 (ec47247_6126_1_1376 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1495 :
    Nat :=
  Nat.add ec47247_6126_1_875 ec47247_6126_1_894

omit hL in
theorem ec47247_6126_1_1496 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1482

omit hL in
theorem ec47247_6126_1_1498 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1470 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1470 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1470 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1470

omit hL in
theorem ec47247_6126_1_1499 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1470 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1470 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1470

omit hL in
theorem ec47247_6126_1_1501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_111 P) ec47247_6126_1_764) (ec47247_6126_1_111 P) Bool.false (nat_lit 1) (nat_lit 5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_183 P ec47247_6126_1_764 Bool.false (nat_lit 1) (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec47247_6126_1_695 Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))

omit hL in
theorem ec47247_6126_1_1504 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1470 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1470 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1470

omit hL in
theorem ec47247_6126_1_1505 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1482 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1482 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1482 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec47247_6126_1_1482

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1506 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74)) ec47247_6126_1_1444

omit hL in
theorem ec47247_6126_1_1507 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1482 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1482 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec47247_6126_1_1482

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1508 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1453

omit hL in
theorem ec47247_6126_1_1509 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1470 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1470

omit hL in
theorem ec47247_6126_1_1510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_145 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P)

omit hL in
theorem ec47247_6126_1_1512 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1482 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1482

omit hL in
theorem ec47247_6126_1_1514 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_248 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353

omit hL in
theorem ec47247_6126_1_1518 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1363) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_207 d) :=
  ec47247_6126_1_350 ec47247_6126_1_1363

omit hL in
theorem ec47247_6126_1_1519 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361 ec47247_6126_1_209 ec47247_6126_1_1361 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361

omit hL in
theorem ec47247_6126_1_1520 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1352) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_207 d) :=
  ec47247_6126_1_350 ec47247_6126_1_1352

omit hL in
theorem ec47247_6126_1_1525 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1363) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_207 d) :=
  ec47247_6126_1_389 ec47247_6126_1_1363

omit hL in
theorem ec47247_6126_1_1528 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353 ec47247_6126_1_248 ec47247_6126_1_1353 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353

omit hL in
theorem ec47247_6126_1_1532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361

omit hL in
theorem ec47247_6126_1_1534 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_209 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361

omit hL in
theorem ec47247_6126_1_1538 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1363 d t :=
  ec47247_6126_1_309 ec47247_6126_1_1363

omit hL in
theorem ec47247_6126_1_1539 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1352 d t :=
  ec47247_6126_1_309 ec47247_6126_1_1352

omit hL in
theorem ec47247_6126_1_1540 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353

omit hL in
theorem ec47247_6126_1_1541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P) ec47247_6126_1_128 (ec47247_6126_1_1399 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P)

omit hL in
theorem ec47247_6126_1_1542 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1352) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_207 d) :=
  ec47247_6126_1_389 ec47247_6126_1_1352

omit hL in
theorem ec47247_6126_1_1544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076416004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076416004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_128 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P)

omit hL in
theorem ec47247_6126_1_1546 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_209 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361

omit hL in
theorem ec47247_6126_1_1548 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_248 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353

omit hL in
theorem ec47247_6126_1_1549 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1363 ec47247_6126_1_207 ec47247_6126_1_1363 :=
  ec47247_6126_1_316 ec47247_6126_1_1363

omit hL in
theorem ec47247_6126_1_1552 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1352 ec47247_6126_1_207 ec47247_6126_1_1352 :=
  ec47247_6126_1_316 ec47247_6126_1_1352

omit hL in
theorem ec47247_6126_1_1553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076416004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076416004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_128 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P)

omit hL in
theorem ec47247_6126_1_1554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1521 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1521 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1521 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1521 P)

omit hL in
theorem ec47247_6126_1_1555 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1543 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1543 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1543

omit hL in
theorem ec47247_6126_1_1556 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1543 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1543 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1543

omit hL in
theorem ec47247_6126_1_1557 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1515 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1515

omit hL in
theorem ec47247_6126_1_1558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1379 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1379 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_252 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_376 (ec47247_6126_1_1379 P)

omit hL in
theorem ec47247_6126_1_1559 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1524 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1524 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1524

omit hL in
theorem ec47247_6126_1_1560 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1536

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1561 :
    Nat :=
  ec47247_6126_1_68 ec47247_6126_1_1487

omit hL in
theorem ec47247_6126_1_1562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1379 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1379 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_369 (ec47247_6126_1_1379 P)

omit hL in
theorem ec47247_6126_1_1563 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1543 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1543 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1543

omit hL in
theorem ec47247_6126_1_1566 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1524 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1524 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1524

omit hL in
theorem ec47247_6126_1_1567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1379 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1379 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_252 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_293 (ec47247_6126_1_1379 P)

omit hL in
theorem ec47247_6126_1_1568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1379 P) ec47247_6126_1_252 (ec47247_6126_1_1379 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_311 (ec47247_6126_1_1379 P)

omit hL in
theorem ec47247_6126_1_1569 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1515

omit hL in
theorem ec47247_6126_1_1570 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1536 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1536

omit hL in
theorem ec47247_6126_1_1571 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1515 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec47247_6126_1_1515 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec47247_6126_1_1515

omit hL in
theorem ec47247_6126_1_1574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P)

omit hL in
theorem ec47247_6126_1_1583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1564 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1564 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_1564 P)

omit hL in
theorem ec47247_6126_1_1584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_224 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1585 :
    Nat :=
  Nat.add ec47247_6126_1_886 ec47247_6126_1_958

omit hL in
theorem ec47247_6126_1_1589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P) ec47247_6126_1_224 (ec47247_6126_1_1396 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P)

omit hL in
theorem ec47247_6126_1_1593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_224 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P)

omit hL in
theorem ec47247_6126_1_1595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1564 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1564 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1564 P)

omit hL in
theorem ec47247_6126_1_1600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1597 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1597 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1597 P)

omit hL in
theorem ec47247_6126_1_1601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1597 P)

omit hL in
theorem ec47247_6126_1_1602 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1597 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1597 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_1597 P)

omit hL in
theorem ec47247_6126_1_1606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec47247_6126_1_893 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_6126_1_893 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_6126_1_710 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000)))

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1618 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec47247_6126_1_1585

omit hL in
theorem ec47247_6126_1_1620 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1458 ec47247_6126_1_237 ec47247_6126_1_1458 :=
  ec47247_6126_1_328 ec47247_6126_1_1458

omit hL in
theorem ec47247_6126_1_1621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P) ec47247_6126_1_0 (ec47247_6126_1_206 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec47247_6126_1_119 (ec47247_6126_1_678 P) ec47247_6126_1_0 (ec47247_6126_1_111 P) (ec47247_6126_1_206 P) (ec47247_6126_1_819 P)

omit hL in
theorem ec47247_6126_1_1622 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1458 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1458) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_237 d) :=
  ec47247_6126_1_374 ec47247_6126_1_1458

omit hL in
theorem ec47247_6126_1_1623 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1458 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1458) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_237 d) :=
  ec47247_6126_1_312 ec47247_6126_1_1458

omit hL in
theorem ec47247_6126_1_1624 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1457 ec47247_6126_1_237 ec47247_6126_1_1457 :=
  ec47247_6126_1_328 ec47247_6126_1_1457

omit hL in
theorem ec47247_6126_1_1628 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1457) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_237 d) :=
  ec47247_6126_1_312 ec47247_6126_1_1457

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1630 :
    Nat :=
  ec47247_6126_1_512 ec47247_6126_1_1417

omit hL in
theorem ec47247_6126_1_1632 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1457 d t :=
  ec47247_6126_1_320 ec47247_6126_1_1457

omit hL in
theorem ec47247_6126_1_1636 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1457) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_237 d) :=
  ec47247_6126_1_374 ec47247_6126_1_1457

omit hL in
theorem ec47247_6126_1_1640 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1458 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1458 d t :=
  ec47247_6126_1_320 ec47247_6126_1_1458

omit hL in
theorem ec47247_6126_1_1642 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1638

omit hL in
theorem ec47247_6126_1_1643 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1638 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1638

omit hL in
theorem ec47247_6126_1_1644 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1634 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1634 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec47247_6126_1_1634

omit hL in
theorem ec47247_6126_1_1645 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1634 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1634 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec47247_6126_1_1634

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1648 :
    Nat :=
  Nat.add ec47247_6126_1_1128 ec47247_6126_1_866

omit hL in
theorem ec47247_6126_1_1651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1641 P) (ec47247_6126_1_1641 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec47247_6126_1_1641 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1652 :
    Nat :=
  Nat.add ec47247_6126_1_1022 ec47247_6126_1_961

omit hL in
theorem ec47247_6126_1_1662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_908 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec47247_6126_1_908 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec47247_6126_1_88 P) (ec47247_6126_1_938 P)

omit hL in
theorem ec47247_6126_1_1663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1551 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1551 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_237 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_374 (ec47247_6126_1_1551 P)

omit hL in
theorem ec47247_6126_1_1664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1551 P) ec47247_6126_1_237 (ec47247_6126_1_1551 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_328 (ec47247_6126_1_1551 P)

omit hL in
theorem ec47247_6126_1_1665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 1) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec47247_6126_1_806 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec47247_6126_1_111 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_6126_1_806 P) (ec47247_6126_1_111 P) Bool.false (nat_lit 1) (nat_lit 1) (ec47247_6126_1_183 P ec47247_6126_1_471 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec47247_6126_1_281 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))

omit hL in
theorem ec47247_6126_1_1667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1551 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1551 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_320 (ec47247_6126_1_1551 P)

omit hL in
theorem ec47247_6126_1_1671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1551 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1551 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_237 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_312 (ec47247_6126_1_1551 P)

omit hL in
theorem ec47247_6126_1_1672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_908 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec47247_6126_1_938 P) (ec47247_6126_1_88 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1675 :
    Nat :=
  Nat.add ec47247_6126_1_1015 ec47247_6126_1_1009

omit hL in
theorem ec47247_6126_1_1682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1666 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1666 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1666 P)

omit hL in
theorem ec47247_6126_1_1684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1666 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1666 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_1666 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1688 :
    Nat :=
  ec47247_6126_1_78 ec47247_6126_1_1652

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1689 :
    Nat :=
  ec47247_6126_1_22 ec47247_6126_1_1648

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1701 :
    Nat :=
  Nat.add ec47247_6126_1_1289 ec47247_6126_1_820

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1704 :
    Nat :=
  ec47247_6126_1_78 ec47247_6126_1_1675

omit hL in
theorem ec47247_6126_1_1709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec47247_6126_1_155 P) (ec47247_6126_1_1668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_155 P) (ec47247_6126_1_1668 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_190 P (ec47247_6126_1_1668 P)

omit hL in
theorem ec47247_6126_1_1715 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) ec47247_6126_1_501 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6126_1_177)) (Nat.mul n ec47247_6126_1_501) :=
  ec47247_6126_1_1496 ec47247_6126_1_177 ec47247_6126_1_501

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1718 :
    Nat :=
  Nat.add ec47247_6126_1_1152 ec47247_6126_1_1000

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1720 :
    Nat :=
  Nat.add ec47247_6126_1_1239 ec47247_6126_1_919

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1722 :
    Nat :=
  Nat.add ec47247_6126_1_1027 ec47247_6126_1_1165

omit hL in
theorem ec47247_6126_1_1724 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) ec47247_6126_1_501 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec47247_6126_1_1470 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6126_1_177)) (Nat.mul n ec47247_6126_1_501) :=
  ec47247_6126_1_1492 ec47247_6126_1_177 ec47247_6126_1_501

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1734 :
    Nat :=
  Nat.add ec47247_6126_1_906 ec47247_6126_1_1290

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1744 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 189878)) ec47247_6126_1_1722

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1749 :
    Nat :=
  ec47247_6126_1_3 ec47247_6126_1_1718

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1750 :
    Nat :=
  ec47247_6126_1_28 ec47247_6126_1_1720

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1757 :
    Nat :=
  Nat.add ec47247_6126_1_1006 ec47247_6126_1_1254

omit hL in
theorem ec47247_6126_1_1764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y a b c : Real), @Eq.{1} Real (ec47247_6126_1_1756 P) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_1756 P) y) c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec47247_6126_1_1756 P)

omit hL in
theorem ec47247_6126_1_1766 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1756 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_1756 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec47247_6126_1_1756 P)

omit hL in
theorem ec47247_6126_1_1776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec47247_6126_1_1041 P) ec47247_6126_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_1282 P).1 (ec47247_6126_1_1031 P).1

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1781 :
    Nat :=
  ec47247_6126_1_3 ec47247_6126_1_1757

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1791 :
    Nat :=
  Nat.add ec47247_6126_1_1223 ec47247_6126_1_1157

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1793 :
    Nat :=
  Nat.add ec47247_6126_1_946 ec47247_6126_1_1382

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1811 :
    Nat :=
  ec47247_6126_1_47 ec47247_6126_1_1793

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1813 :
    Nat :=
  Nat.add ec47247_6126_1_1375 ec47247_6126_1_1078

omit hL in
theorem ec47247_6126_1_1821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) ec47247_6126_1_849 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.mul (Nat.succ (nat_lit 299)) ec47247_6126_1_849) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1601 P ec47247_6126_1_849 Bool.true (nat_lit 299)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1822 :
    Nat :=
  Nat.add ec47247_6126_1_1214 ec47247_6126_1_1287

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1825 :
    Nat :=
  Nat.add ec47247_6126_1_1085 ec47247_6126_1_1397

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1826 :
    Nat :=
  ec47247_6126_1_47 ec47247_6126_1_1813

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1830 :
    Nat :=
  ec47247_6126_1_1120 ec47247_6126_1_1419

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1831 :
    Nat :=
  Nat.add ec47247_6126_1_1151 ec47247_6126_1_1394

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1834 :
    Nat :=
  ec47247_6126_1_1120 ec47247_6126_1_1423

omit hL in
theorem ec47247_6126_1_1837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec47247_6126_1_947 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_6126_1_947 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 380) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_6126_1_767 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 380) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec47247_6126_1_694 Bool.false (nat_lit 380) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 380))))

omit hL in
theorem ec47247_6126_1_1838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P) ec47247_6126_1_385 (ec47247_6126_1_1771 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P)

omit hL in
theorem ec47247_6126_1_1839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P)

omit hL in
theorem ec47247_6126_1_1842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_385 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1843 :
    Nat :=
  ec47247_6126_1_47 ec47247_6126_1_1822

omit hL in
theorem ec47247_6126_1_1845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 540911616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 540911616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 540911616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_385 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P)

omit hL in
theorem ec47247_6126_1_1847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1844 P) (ec47247_6126_1_1844 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec47247_6126_1_1844 P)

omit hL in
theorem ec47247_6126_1_1856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1836 P)

omit hL in
theorem ec47247_6126_1_1857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1836 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1836 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1836 P)

omit hL in
theorem ec47247_6126_1_1858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1836 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1836 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_1836 P)

omit hL in
theorem ec47247_6126_1_1860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1836 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1836 P)

omit hL in
theorem ec47247_6126_1_1861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_1846 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec47247_6126_1_1846 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec47247_6126_1_1846 P)

omit hL in
theorem ec47247_6126_1_1862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1836 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1836 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1836 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1866 :
    Nat :=
  ec47247_6126_1_21 ec47247_6126_1_1831

omit hL in
theorem ec47247_6126_1_1875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P) ec47247_6126_1_360 (ec47247_6126_1_1804 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P)

omit hL in
theorem ec47247_6126_1_1878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P)

omit hL in
theorem ec47247_6126_1_1883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_360 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P)

omit hL in
theorem ec47247_6126_1_1884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_360 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P)

omit hL in
theorem ec47247_6126_1_1885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1881 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1881 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_1881 P)

omit hL in
theorem ec47247_6126_1_1888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1881 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1889 :
    Nat :=
  Nat.add ec47247_6126_1_1364 ec47247_6126_1_1304

omit hL in
theorem ec47247_6126_1_1891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1881 P)

omit hL in
theorem ec47247_6126_1_1892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1881 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1881 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1881 P)

omit hL in
theorem ec47247_6126_1_1893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1881 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1881 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1881 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1881 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1911 :
    Nat :=
  ec47247_6126_1_3 ec47247_6126_1_1889

omit hL in
theorem ec47247_6126_1_1917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 4) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec47247_6126_1_1043 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec47247_6126_1_111 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_6126_1_1043 P) (ec47247_6126_1_111 P) Bool.false (nat_lit 1) (nat_lit 4) (ec47247_6126_1_1501 P)

omit hL in
theorem ec47247_6126_1_1933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) ec47247_6126_1_930 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) ec47247_6126_1_858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1274 P) (Nat.add ec47247_6126_1_930 ec47247_6126_1_858) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1274 P) ec47247_6126_1_930 ec47247_6126_1_858 Bool.true Bool.false

omit hL in
theorem ec47247_6126_1_1934 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P)

omit hL in
theorem ec47247_6126_1_1935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P) ec47247_6126_1_234 (ec47247_6126_1_1868 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P)

omit hL in
theorem ec47247_6126_1_1937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_234 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P)

omit hL in
theorem ec47247_6126_1_1938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 553406695424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 553406695424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 553406695424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_234 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P)

omit hL in
theorem ec47247_6126_1_1941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1936 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1936 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1936 P)

omit hL in
theorem ec47247_6126_1_1945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1936 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1936 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_1936 P)

omit hL in
theorem ec47247_6126_1_1946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1936 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1936 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1936 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1936 P)

omit hL in
theorem ec47247_6126_1_1947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1936 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1936 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1936 P)

omit hL in
theorem ec47247_6126_1_1972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P) ec47247_6126_1_348 (ec47247_6126_1_1909 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P)

omit hL in
theorem ec47247_6126_1_1973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_348 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P)

omit hL in
theorem ec47247_6126_1_1974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1836 P) ec47247_6126_1_177 ec47247_6126_1_499 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1836 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6126_1_177) (Nat.mul n ec47247_6126_1_499) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1858 P ec47247_6126_1_177 ec47247_6126_1_499

omit hL in
theorem ec47247_6126_1_1975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P)

omit hL in
theorem ec47247_6126_1_1978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_348 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P)

omit hL in
theorem ec47247_6126_1_1982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1977 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1977 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_1977 P)

omit hL in
theorem ec47247_6126_1_1984 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948 ec47247_6126_1_143 ec47247_6126_1_733 :=
  ec47247_6126_1_1169 ec47247_6126_1_143 ec47247_6126_1_103 ec47247_6126_1_733 ec47247_6126_1_1167

omit hL in
theorem ec47247_6126_1_1985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1977 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1977 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_1977 P)

omit hL in
theorem ec47247_6126_1_1986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1977 P)

omit hL in
theorem ec47247_6126_1_1987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1977 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_1977 P)

omit hL in
theorem ec47247_6126_1_1988 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959 ec47247_6126_1_146 ec47247_6126_1_729 :=
  ec47247_6126_1_1178 ec47247_6126_1_146 ec47247_6126_1_103 ec47247_6126_1_729 ec47247_6126_1_1183

omit hL in
theorem ec47247_6126_1_1989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1977 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1977 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_1977 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2014 :
    Nat :=
  Nat.add ec47247_6126_1_1734 ec47247_6126_1_1140

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2024 :
    Nat :=
  Nat.add ec47247_6126_1_1067 ec47247_6126_1_1791

omit hL in
theorem ec47247_6126_1_2027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1936 P) ec47247_6126_1_177 ec47247_6126_1_351 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_1936 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6126_1_177) (Nat.mul n ec47247_6126_1_351) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1945 P ec47247_6126_1_177 ec47247_6126_1_351

omit hL in
theorem ec47247_6126_1_2030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1040 P) ec47247_6126_1_125 (ec47247_6126_1_787 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1259 P ec47247_6126_1_125 (ec47247_6126_1_92 P) (ec47247_6126_1_787 P) (ec47247_6126_1_1250 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2032 :
    Nat :=
  ec47247_6126_1_3 ec47247_6126_1_2014

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2033 :
    Nat :=
  Nat.add ec47247_6126_1_1508 ec47247_6126_1_1618

omit hL in
theorem ec47247_6126_1_2037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec47247_6126_1_1768 P) (ec47247_6126_1_1197 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1768 P) (ec47247_6126_1_1197 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec47247_6126_1_1768 P) (ec47247_6126_1_1197 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2042 :
    Nat :=
  ec47247_6126_1_47 ec47247_6126_1_2024

omit hL in
theorem ec47247_6126_1_2043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) ec47247_6126_1_898 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) ec47247_6126_1_940 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1597 P) (Nat.add ec47247_6126_1_898 ec47247_6126_1_940) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1597 P) ec47247_6126_1_898 ec47247_6126_1_940 Bool.true Bool.false

omit hL in
theorem ec47247_6126_1_2046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1056 P) ec47247_6126_1_108 (ec47247_6126_1_750 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1272 P ec47247_6126_1_108 (ec47247_6126_1_235 P) (ec47247_6126_1_750 P) (ec47247_6126_1_1275 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2048 :
    Nat :=
  Nat.add ec47247_6126_1_1083 ec47247_6126_1_1811

omit hL in
theorem ec47247_6126_1_2053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) ec47247_6126_1_842 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) ec47247_6126_1_892 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_1666 P) (Nat.add ec47247_6126_1_842 ec47247_6126_1_892) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_1666 P) ec47247_6126_1_842 ec47247_6126_1_892 Bool.true Bool.false

omit hL in
theorem ec47247_6126_1_2057 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094 ec47247_6126_1_84 ec47247_6126_1_410 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec47247_6126_1_141 ec47247_6126_1_1094 ec47247_6126_1_84 ec47247_6126_1_739 ec47247_6126_1_410 ec47247_6126_1_1263

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2078 :
    Nat :=
  Nat.add ec47247_6126_1_1704 ec47247_6126_1_1506

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2082 :
    Nat :=
  Nat.add ec47247_6126_1_1561 ec47247_6126_1_1688

omit hL in
theorem ec47247_6126_1_2092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec47247_6126_1_1413 P) (ec47247_6126_1_1756 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1413 P) (ec47247_6126_1_1756 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec47247_6126_1_1413 P) (ec47247_6126_1_1756 P)

omit hL in
theorem ec47247_6126_1_2108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_987 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_1082 P).1 (ec47247_6126_1_981 P).1 (ec47247_6126_1_1672 P)

omit hL in
theorem ec47247_6126_1_2109 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218 ec47247_6126_1_65 ec47247_6126_1_419 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec47247_6126_1_138 ec47247_6126_1_1218 ec47247_6126_1_65 ec47247_6126_1_824 ec47247_6126_1_419 ec47247_6126_1_1362

omit hL in
theorem ec47247_6126_1_2129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P) ec47247_6126_1_140 (ec47247_6126_1_2117 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P)

omit hL in
theorem ec47247_6126_1_2131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_140 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P)

omit hL in
theorem ec47247_6126_1_2133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_140 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2134 :
    Nat :=
  Nat.add ec47247_6126_1_1689 ec47247_6126_1_1749

omit hL in
theorem ec47247_6126_1_2135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2132 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec47247_6126_1_2132 P)

omit hL in
theorem ec47247_6126_1_2136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2132 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2132 P)

omit hL in
theorem ec47247_6126_1_2143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_2140 P) (ec47247_6126_1_2140 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec47247_6126_1_2140 P)

omit hL in
theorem ec47247_6126_1_2151 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273 ec47247_6126_1_223 ec47247_6126_1_968 :=
  ec47247_6126_1_1489 ec47247_6126_1_223 ec47247_6126_1_91 ec47247_6126_1_968 ec47247_6126_1_1477

omit hL in
theorem ec47247_6126_1_2153 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271 ec47247_6126_1_223 ec47247_6126_1_970 :=
  ec47247_6126_1_1461 ec47247_6126_1_223 ec47247_6126_1_91 ec47247_6126_1_970 ec47247_6126_1_1463

omit hL in
theorem ec47247_6126_1_2158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2132 P) ec47247_6126_1_330 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2132 P) (Nat.mul (Nat.succ n) ec47247_6126_1_330) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2132 P) ec47247_6126_1_330

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2161 :
    Nat :=
  Nat.add ec47247_6126_1_1781 ec47247_6126_1_1750

omit hL in
theorem ec47247_6126_1_2164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P) ec47247_6126_1_49 (ec47247_6126_1_1146 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec47247_6126_1_145 (ec47247_6126_1_1376 P) ec47247_6126_1_49 (ec47247_6126_1_111 P) (ec47247_6126_1_1146 P) (ec47247_6126_1_1493 P)

omit hL in
theorem ec47247_6126_1_2165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353 ec47247_6126_1_116 ec47247_6126_1_1113 :=
  ec47247_6126_1_1540 ec47247_6126_1_116 ec47247_6126_1_103 ec47247_6126_1_1113 ec47247_6126_1_1528

omit hL in
theorem ec47247_6126_1_2166 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1363 ec47247_6126_1_144 ec47247_6126_1_731 :=
  ec47247_6126_1_1538 ec47247_6126_1_144 ec47247_6126_1_739 ec47247_6126_1_731 ec47247_6126_1_1549

omit hL in
theorem ec47247_6126_1_2167 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1352 ec47247_6126_1_144 ec47247_6126_1_1112 :=
  ec47247_6126_1_1539 ec47247_6126_1_144 ec47247_6126_1_100 ec47247_6126_1_1112 ec47247_6126_1_1552

omit hL in
theorem ec47247_6126_1_2168 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361 ec47247_6126_1_127 ec47247_6126_1_1116 :=
  ec47247_6126_1_1532 ec47247_6126_1_127 ec47247_6126_1_103 ec47247_6126_1_1116 ec47247_6126_1_1519

omit hL in
theorem ec47247_6126_1_2169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P) ec47247_6126_1_57 ec47247_6126_1_429 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076416004) ec47247_6126_1_128 (ec47247_6126_1_1399 P) ec47247_6126_1_57 (ec47247_6126_1_1043 P) ec47247_6126_1_429 (ec47247_6126_1_1541 P)

omit hL in
theorem ec47247_6126_1_2170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1379 P) ec47247_6126_1_125 (ec47247_6126_1_728 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1562 P ec47247_6126_1_125 (ec47247_6126_1_770 P) (ec47247_6126_1_728 P) (ec47247_6126_1_1568 P)

omit hL in
theorem ec47247_6126_1_2174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P) ec47247_6126_1_121 (ec47247_6126_1_756 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1574 P ec47247_6126_1_121 (ec47247_6126_1_770 P) (ec47247_6126_1_756 P) (ec47247_6126_1_1589 P)

omit hL in
theorem ec47247_6126_1_2177 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec47247_6126_1_232 ec47247_6126_1_959 ec47247_6126_1_31 ec47247_6126_1_476 :=
  ec47247_6126_1_1178 ec47247_6126_1_31 ec47247_6126_1_91 ec47247_6126_1_476 ec47247_6126_1_1988

omit hL in
theorem ec47247_6126_1_2178 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7428) ec47247_6126_1_203 ec47247_6126_1_948 ec47247_6126_1_61 ec47247_6126_1_496 :=
  ec47247_6126_1_1169 ec47247_6126_1_61 ec47247_6126_1_97 ec47247_6126_1_496 ec47247_6126_1_1984

omit hL in
theorem ec47247_6126_1_2191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_169 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_784 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec47247_6126_1_169 P) (ec47247_6126_1_784 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.length_bound P) (ec47247_6126_1_104 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_766 P) (ec47247_6126_1_830 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec47247_6126_1_155 P) ec47247_6126_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec47247_6126_1_830 P) (ec47247_6126_1_766 P) (ec47247_6126_1_810 P)))

omit hL in
theorem ec47247_6126_1_2213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2132 P) ec47247_6126_1_508 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2132 P) ec47247_6126_1_718 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2132 P) (Nat.add ec47247_6126_1_508 ec47247_6126_1_718) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2132 P) ec47247_6126_1_508 ec47247_6126_1_718

omit hL in
theorem ec47247_6126_1_2216 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1457 ec47247_6126_1_108 ec47247_6126_1_1253 :=
  ec47247_6126_1_1632 ec47247_6126_1_108 ec47247_6126_1_101 ec47247_6126_1_1253 ec47247_6126_1_1624

omit hL in
theorem ec47247_6126_1_2217 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1458 ec47247_6126_1_108 ec47247_6126_1_730 :=
  ec47247_6126_1_1640 ec47247_6126_1_108 ec47247_6126_1_869 ec47247_6126_1_730 ec47247_6126_1_1620

omit hL in
theorem ec47247_6126_1_2223 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1040 P) ec47247_6126_1_77 ec47247_6126_1_408 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1259 P ec47247_6126_1_77 (ec47247_6126_1_220 P) ec47247_6126_1_408 (ec47247_6126_1_2030 P)

omit hL in
theorem ec47247_6126_1_2224 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1056 P) ec47247_6126_1_34 (ec47247_6126_1_405 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1272 P ec47247_6126_1_34 ec47247_6126_1_177 (ec47247_6126_1_405 P) (ec47247_6126_1_2046 P)

omit hL in
theorem ec47247_6126_1_2230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1551 P) ec47247_6126_1_108 ec47247_6126_1_1253 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1667 P ec47247_6126_1_108 (ec47247_6126_1_235 P) ec47247_6126_1_1253 (ec47247_6126_1_1664 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2237 :
    Nat :=
  Nat.add ec47247_6126_1_1911 ec47247_6126_1_1866

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2251 :
    Nat :=
  Nat.add ec47247_6126_1_1744 ec47247_6126_1_2048

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2252 :
    Nat :=
  Nat.add ec47247_6126_1_1701 ec47247_6126_1_2082

omit hL in
theorem ec47247_6126_1_2260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @MonoidHomClass.{0, 0, 0} (@MonoidHom.{0, 0} (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_928 P) (ec47247_6126_1_2099 P j)) (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_928 P) (ec47247_6126_1_2099 P j) (@MonoidHom.instFunLike.{0, 0} (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_928 P) (ec47247_6126_1_2099 P j)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @MonoidHom.instMonoidHomClass.{0, 0} (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_928 P) (ec47247_6126_1_2099 P j)

omit hL in
theorem ec47247_6126_1_2264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec47247_6126_1_1756 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec47247_6126_1_1413 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec47247_6126_1_1756 P) (ec47247_6126_1_1413 P) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec47247_6126_1_715 (ec47247_6126_1_1413 P) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2266 :
    Nat :=
  Nat.add ec47247_6126_1_1826 ec47247_6126_1_2042

omit hL in
theorem ec47247_6126_1_2271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec47247_6126_1_2110 P) (ec47247_6126_1_1756 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2110 P) (ec47247_6126_1_1756 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec47247_6126_1_2110 P) (ec47247_6126_1_1756 P)

omit hL in
theorem ec47247_6126_1_2301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_2286 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_2286 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2286 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_2286 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_169 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_169 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_2286 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec47247_6126_1_2286 P) → @LE.le.{0} Real Real.instLE (ec47247_6126_1_2286 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_2286 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_2286 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_2286 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_169 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_2286 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_2286 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_169 P) (ec47247_6126_1_2286 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_169 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_2286 P)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_259 P (ec47247_6126_1_2286 P)).2.2.2.2.2.2

omit hL in
theorem ec47247_6126_1_2307 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1363 ec47247_6126_1_27 ec47247_6126_1_371 :=
  ec47247_6126_1_1538 ec47247_6126_1_27 ec47247_6126_1_177 ec47247_6126_1_371 ec47247_6126_1_2166

omit hL in
theorem ec47247_6126_1_2308 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273 ec47247_6126_1_109 ec47247_6126_1_735 :=
  ec47247_6126_1_1489 ec47247_6126_1_109 ec47247_6126_1_100 ec47247_6126_1_735 ec47247_6126_1_2151

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2309 :
    Nat :=
  Nat.add ec47247_6126_1_1843 ec47247_6126_1_2134

omit hL in
theorem ec47247_6126_1_2310 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271 ec47247_6126_1_109 ec47247_6126_1_734 :=
  ec47247_6126_1_1461 ec47247_6126_1_109 ec47247_6126_1_101 ec47247_6126_1_734 ec47247_6126_1_2153

omit hL in
theorem ec47247_6126_1_2312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec47247_6126_1_252 (ec47247_6126_1_1379 P) ec47247_6126_1_77 ec47247_6126_1_408 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1562 P ec47247_6126_1_77 (ec47247_6126_1_92 P) ec47247_6126_1_408 (ec47247_6126_1_2170 P)

omit hL in
theorem ec47247_6126_1_2316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec47247_6126_1_224 (ec47247_6126_1_1396 P) ec47247_6126_1_42 ec47247_6126_1_454 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1574 P ec47247_6126_1_42 (ec47247_6126_1_126 P) ec47247_6126_1_454 (ec47247_6126_1_2174 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2319 :
    Nat :=
  Nat.add ec47247_6126_1_2033 ec47247_6126_1_2078

omit hL in
theorem ec47247_6126_1_2323 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec47247_6126_1_248 ec47247_6126_1_1353 ec47247_6126_1_20 ec47247_6126_1_475 :=
  ec47247_6126_1_1540 ec47247_6126_1_20 ec47247_6126_1_739 ec47247_6126_1_475 ec47247_6126_1_2165

omit hL in
theorem ec47247_6126_1_2324 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec47247_6126_1_209 ec47247_6126_1_1361 ec47247_6126_1_56 ec47247_6126_1_473 :=
  ec47247_6126_1_1532 ec47247_6126_1_56 ec47247_6126_1_739 ec47247_6126_1_473 ec47247_6126_1_2168

omit hL in
theorem ec47247_6126_1_2325 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec47247_6126_1_207 ec47247_6126_1_1352 ec47247_6126_1_27 ec47247_6126_1_432 :=
  ec47247_6126_1_1539 ec47247_6126_1_27 ec47247_6126_1_739 ec47247_6126_1_432 ec47247_6126_1_2167

omit hL in
theorem ec47247_6126_1_2330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P) ec47247_6126_1_200 (ec47247_6126_1_1669 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1839 P ec47247_6126_1_200 ec47247_6126_1_97 (ec47247_6126_1_1669 P) (ec47247_6126_1_1838 P)

omit hL in
theorem ec47247_6126_1_2331 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1458 ec47247_6126_1_34 ec47247_6126_1_442 :=
  ec47247_6126_1_1640 ec47247_6126_1_34 ec47247_6126_1_101 ec47247_6126_1_442 ec47247_6126_1_2217

omit hL in
theorem ec47247_6126_1_2337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P) ec47247_6126_1_226 ec47247_6126_1_1424 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1878 P ec47247_6126_1_226 (ec47247_6126_1_770 P) ec47247_6126_1_1424 (ec47247_6126_1_1875 P)

omit hL in
theorem ec47247_6126_1_2344 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 ec47247_6126_1_1457 ec47247_6126_1_34 ec47247_6126_1_442 :=
  ec47247_6126_1_1632 ec47247_6126_1_34 ec47247_6126_1_869 ec47247_6126_1_442 ec47247_6126_1_2216

omit hL in
theorem ec47247_6126_1_2350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2341 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2341 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_236 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_294 (ec47247_6126_1_2341 P)

omit hL in
theorem ec47247_6126_1_2352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2341 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2341 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_373 (ec47247_6126_1_2341 P)

omit hL in
theorem ec47247_6126_1_2353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2341 P) ec47247_6126_1_236 (ec47247_6126_1_2341 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_355 (ec47247_6126_1_2341 P)

omit hL in
theorem ec47247_6126_1_2354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2341 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_236 (ec47247_6126_1_2341 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_236 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_352 (ec47247_6126_1_2341 P)

omit hL in
theorem ec47247_6126_1_2355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2351 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2351 P)

omit hL in
theorem ec47247_6126_1_2356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2351 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2351 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2351 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2351 P)

omit hL in
theorem ec47247_6126_1_2359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2351 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2351 P) y l → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2351 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2351 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit hL in
theorem ec47247_6126_1_2363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec47247_6126_1_237 (ec47247_6126_1_1551 P) ec47247_6126_1_34 ec47247_6126_1_442 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1667 P ec47247_6126_1_34 ec47247_6126_1_869 ec47247_6126_1_442 (ec47247_6126_1_2230 P)

omit hL in
theorem ec47247_6126_1_2364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 553406695424) ec47247_6126_1_234 (ec47247_6126_1_1868 P) ec47247_6126_1_122 (ec47247_6126_1_1425 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1934 P ec47247_6126_1_122 (ec47247_6126_1_1043 P) (ec47247_6126_1_1425 P) (ec47247_6126_1_1935 P)

omit hL in
theorem ec47247_6126_1_2371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5534023222112865487500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5534023222112865487500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5534023222112865487500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_659 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)

omit hL in
theorem ec47247_6126_1_2372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) ec47247_6126_1_659 (ec47247_6126_1_2347 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)

omit hL in
theorem ec47247_6126_1_2373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5534023222112865487500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5534023222112865487500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5534023222112865487500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)

omit hL in
theorem ec47247_6126_1_2374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5534023222112865487500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5534023222112865487500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5534023222112865487500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_659 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)

omit hL in
theorem ec47247_6126_1_2375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2370 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2370 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2370 P)

omit hL in
theorem ec47247_6126_1_2376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2370 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2370 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2370 P)

omit hL in
theorem ec47247_6126_1_2377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2370 P)

omit hL in
theorem ec47247_6126_1_2378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2370 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2370 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2370 P)

omit hL in
theorem ec47247_6126_1_2379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2370 P)

omit hL in
theorem ec47247_6126_1_2380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2370 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2370 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2370 P)

omit hL in
theorem ec47247_6126_1_2381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2370 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2370 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2370 P)

omit hL in
theorem ec47247_6126_1_2383 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271 ec47247_6126_1_15 ec47247_6126_1_486 :=
  ec47247_6126_1_1461 ec47247_6126_1_15 ec47247_6126_1_100 ec47247_6126_1_486 ec47247_6126_1_2310

omit hL in
theorem ec47247_6126_1_2384 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273 ec47247_6126_1_15 ec47247_6126_1_486 :=
  ec47247_6126_1_1489 ec47247_6126_1_15 ec47247_6126_1_101 ec47247_6126_1_486 ec47247_6126_1_2308

omit hL in
theorem ec47247_6126_1_2386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec47247_6126_1_2303 P) (ec47247_6126_1_1756 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2303 P) (ec47247_6126_1_1756 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec47247_6126_1_2303 P) (ec47247_6126_1_1756 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2387 :
    Nat :=
  Nat.add ec47247_6126_1_2032 ec47247_6126_1_2237

omit hL in
theorem ec47247_6126_1_2388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec47247_6126_1_348 (ec47247_6126_1_1909 P) ec47247_6126_1_193 ec47247_6126_1_1420 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1975 P ec47247_6126_1_193 (ec47247_6126_1_1086 P) ec47247_6126_1_1420 (ec47247_6126_1_1972 P)

omit hL in
theorem ec47247_6126_1_2401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) ec47247_6126_1_853 (ec47247_6126_1_2368 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P)

omit hL in
theorem ec47247_6126_1_2407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193331004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193331004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193331004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_853 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P)

omit hL in
theorem ec47247_6126_1_2408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193331004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193331004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193331004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_853 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P)

omit hL in
theorem ec47247_6126_1_2409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193331004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193331004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193331004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 193331004) ec47247_6126_1_853 (ec47247_6126_1_2368 P)

omit hL in
theorem ec47247_6126_1_2411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2400 P)

omit hL in
theorem ec47247_6126_1_2412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2400 P)

omit hL in
theorem ec47247_6126_1_2418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2400 P)

omit hL in
theorem ec47247_6126_1_2419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2400 P)

omit hL in
theorem ec47247_6126_1_2420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2400 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2400 P)

omit hL in
theorem ec47247_6126_1_2421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2400 P)

omit hL in
theorem ec47247_6126_1_2422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2400 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2442 :
    Nat :=
  Nat.add ec47247_6126_1_2161 ec47247_6126_1_2266

omit hL in
theorem ec47247_6126_1_2444 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1273) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_380 (nat_lit 1)) :=
  ec47247_6126_1_1468 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec47247_6126_1_2384

omit hL in
theorem ec47247_6126_1_2445 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec47247_6126_1_380 ec47247_6126_1_1271) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_380 (nat_lit 1)) :=
  ec47247_6126_1_1475 (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec47247_6126_1_2383

omit hL in
theorem ec47247_6126_1_2451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) ec47247_6126_1_739 ec47247_6126_1_1095 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec47247_6126_1_739) (Nat.mul n ec47247_6126_1_1095) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2421 P ec47247_6126_1_739 ec47247_6126_1_1095

omit hL in
theorem ec47247_6126_1_2460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 540911616) ec47247_6126_1_385 (ec47247_6126_1_1771 P) ec47247_6126_1_137 (ec47247_6126_1_795 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1839 P ec47247_6126_1_137 (ec47247_6126_1_1086 P) (ec47247_6126_1_795 P) (ec47247_6126_1_2330 P)

omit hL in
theorem ec47247_6126_1_2463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P) ec47247_6126_1_123 ec47247_6126_1_813 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1878 P ec47247_6126_1_123 ec47247_6126_1_739 ec47247_6126_1_813 (ec47247_6126_1_2337 P)

omit hL in
theorem ec47247_6126_1_2468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1756 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_140 ec47247_6126_1_13) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2133 P ec47247_6126_1_13 (ec47247_6126_1_1756 P) (ec47247_6126_1_1513 P) (ec47247_6126_1_2129 P)

omit hL in
theorem ec47247_6126_1_2469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P) ec47247_6126_1_13 (ec47247_6126_1_1513 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec47247_6126_1_140 (ec47247_6126_1_2117 P) ec47247_6126_1_13 (ec47247_6126_1_1756 P) (ec47247_6126_1_1513 P) (ec47247_6126_1_2129 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2472 :
    Nat :=
  Nat.add ec47247_6126_1_2251 ec47247_6126_1_2309

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2586 :
    Nat :=
  Nat.add ec47247_6126_1_2387 ec47247_6126_1_2442

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


