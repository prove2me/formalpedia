-- Prove2me | Definitions.hex_03.hex_27.Def_OAIQ844VE118
-- name    : OAIQ844VE118
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:30:48.926997+00:00
-- url     : https://prove2.me/theorems/0327ce81-8800-526b-9800-20db951cc74c
-- title:
--   Definitions bundle OAIQ844VE118 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 146 declarations of OpenAI's Lean: 111 definitions and 35 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1008`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1017`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1020`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1024`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1026`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1039`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1044`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1062`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1063`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1089`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1090`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1096`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1193`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1213`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1225`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1232`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1242`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1250`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1255`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1263`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1269`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1289`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1298`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1301`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1303` and 71 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE086`, `OAIQ844VE090`, `OAIQ844VE091`, `OAIQ844VE092` and `OAIQ844VE093` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE130`, `OAIQ844VE132`, `OAIQ844VE135`, `OAIQ844VE136`, `OAIQ844VE137` and `OAIQ844VE138`.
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
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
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
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_87.hex_e1.Def_OAIQ844VE090
import Definitions.hex_07.hex_40.Def_OAIQ844VE091
import Definitions.hex_f4.hex_cc.Def_OAIQ844VE092
import Definitions.hex_98.hex_fd.Def_OAIQ844VE093

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
@[reducible] noncomputable def ec27162_4222_1_392 :
    Nat :=
  ec27162_4222_1_263 ec27162_4222_1_92

omit g in
@[reducible] noncomputable def ec27162_4222_1_407 :
    Nat :=
  Nat.add ec27162_4222_1_357 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_4222_1_765 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Nat :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Fintype.card.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (ec27162_4222_1_653 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_766 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_338 (ec27162_4222_1_409 A) (ec27162_4222_1_404 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_773 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_157 (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_435 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_799 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_766 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_800 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_773 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_808 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_800 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_809 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_15 (ec27162_4222_1_765 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_821 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) (nat_lit 1)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328800) (nat_lit 1) (ec27162_4222_1_773 A D κ H c S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910328800))

omit g in
@[reducible] noncomputable def ec27162_4222_1_825 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) ec27162_4222_1_87) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) ec27162_4222_1_87 ec27162_4222_1_475 (ec27162_4222_1_454 B)

omit g in
@[reducible] noncomputable def ec27162_4222_1_827 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) (nat_lit 1)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163200) (nat_lit 1) (ec27162_4222_1_773 A D κ H c S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1844674407370955163200))

omit g in
@[reducible] noncomputable def ec27162_4222_1_828 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_82) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) ec27162_4222_1_82 ec27162_4222_1_475 (ec27162_4222_1_448 B)

omit g in
@[reducible] noncomputable def ec27162_4222_1_835 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec27162_4222_1_809 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_836 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_809 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_837 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_836 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_838 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27162_4222_1_81) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec27162_4222_1_81 ec27162_4222_1_59 ec27162_4222_1_695

omit g in
@[reducible] noncomputable def ec27162_4222_1_839 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27162_4222_1_64) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec27162_4222_1_64 ec27162_4222_1_57 ec27162_4222_1_685

omit g in
@[reducible] noncomputable def ec27162_4222_1_848 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Nat → Nat :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_154 (ec27162_4222_1_765 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_876 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec27162_4222_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec27162_4222_1_24 ec27162_4222_1_672 ec27162_4222_1_304

omit g in
@[reducible] noncomputable def ec27162_4222_1_879 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec27162_4222_1_92) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec27162_4222_1_92 ec27162_4222_1_475 ec27162_4222_1_516

omit g in
@[reducible] noncomputable def ec27162_4222_1_891 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_8) :=
  ec27162_4222_1_65 ec27162_4222_1_102 ec27162_4222_1_787

omit g in
@[reducible] noncomputable def ec27162_4222_1_897 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_8) :=
  ec27162_4222_1_65 ec27162_4222_1_703 ec27162_4222_1_284

omit g in
@[reducible] noncomputable def ec27162_4222_1_924 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec27162_4222_1_158 ec27162_4222_1_838

omit g in
@[reducible] noncomputable def ec27162_4222_1_927 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec27162_4222_1_144 ec27162_4222_1_839

omit g in
@[reducible] noncomputable def ec27162_4222_1_932 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_43) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328800) ec27162_4222_1_43 ec27162_4222_1_102 (ec27162_4222_1_821 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_933 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629173657604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629173657604) ec27162_4222_1_47) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629173657604) ec27162_4222_1_47 (ec27162_4222_1_766 A D κ H c S) ec27162_4222_1_275

omit g in
@[reducible] noncomputable def ec27162_4222_1_940 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_33) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163200) ec27162_4222_1_33 ec27162_4222_1_102 (ec27162_4222_1_827 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_942 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_4222_1_91 ec27162_4222_1_876

omit g in
@[reducible] noncomputable def ec27162_4222_1_957 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762435980390300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_83) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762435980390300) ec27162_4222_1_83 (ec27162_4222_1_435 A) ec27162_4222_1_692

omit g in
@[reducible] noncomputable def ec27162_4222_1_961 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) ec27162_4222_1_3) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630420) ec27162_4222_1_3 (ec27162_4222_1_809 A D κ H c S) ec27162_4222_1_296

omit g in
@[reducible] noncomputable def ec27162_4222_1_965 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_90) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) ec27162_4222_1_90 (ec27162_4222_1_435 A) ec27162_4222_1_677

omit g in
@[reducible] noncomputable def ec27162_4222_1_973 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec27162_4222_1_89) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec27162_4222_1_89 (ec27162_4222_1_435 A) ec27162_4222_1_705

omit g in
@[reducible] noncomputable def ec27162_4222_1_980 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_68) :=
  fun (A : Real) ↦ ec27162_4222_1_258 A ec27162_4222_1_897

omit g in
@[reducible] noncomputable def ec27162_4222_1_983 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_68) :=
  ec27162_4222_1_125 ec27162_4222_1_58 ec27162_4222_1_891

omit g in
@[reducible] noncomputable def ec27162_4222_1_995 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629173657604) ec27162_4222_1_78 (ec27162_4222_1_933 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_997 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec27162_4222_1_137) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec27162_4222_1_137 (ec27162_4222_1_77 A) ec27162_4222_1_879

omit g in
@[reducible] noncomputable def ec27162_4222_1_1008 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) ec27162_4222_1_70) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630420) ec27162_4222_1_70 B (ec27162_4222_1_961 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1017 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_84) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328800) ec27162_4222_1_84 (ec27162_4222_1_111 A) (ec27162_4222_1_932 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1020 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_67) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163200) ec27162_4222_1_67 (ec27162_4222_1_111 A) (ec27162_4222_1_940 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1024 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1026 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ ec27162_4222_1_198 (ec27162_4222_1_980 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1039 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_123) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) ec27162_4222_1_123 (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_828 B)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1044 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec27162_4222_1_198 ec27162_4222_1_983

omit g in
@[reducible] noncomputable def ec27162_4222_1_1062 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec27162_4222_1_215 (ec27162_4222_1_997 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1063 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694630420) ec27162_4222_1_121 (ec27162_4222_1_1008 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1089 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_162) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328800) ec27162_4222_1_162 (ec27162_4222_1_30 B) (ec27162_4222_1_1017 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1090 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_146) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163200) ec27162_4222_1_146 (ec27162_4222_1_30 B) (ec27162_4222_1_1020 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1096 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Fintype.{0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @instFintypeProd.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (ec27162_4222_1_653 A D κ H c S) (ec27162_4222_1_653 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1107 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_249) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) ec27162_4222_1_249 A (ec27162_4222_1_1039 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1116 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Nat :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (ec27162_4222_1_765 A D κ H c S) (ec27162_4222_1_765 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1120 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_15 (ec27162_4222_1_1116 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1126 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_157 (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_809 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1127 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_222) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328800) ec27162_4222_1_222 (ec27162_4222_1_11 A) (ec27162_4222_1_1089 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1132 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_253) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163200) ec27162_4222_1_253 (ec27162_4222_1_11 A) (ec27162_4222_1_1090 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1135 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec27162_4222_1_1126 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1136 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_1126 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1137 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Nat :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Fintype.card.{0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (ec27162_4222_1_1096 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1141 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec27162_4222_1_1136 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1191 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762435980390300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_152) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762435980390300) ec27162_4222_1_152 (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_957 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1193 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_160) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) ec27162_4222_1_160 (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_965 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1194 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064596) ec27162_4222_1_23) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064596) ec27162_4222_1_23 (ec27162_4222_1_1136 A D κ H c S) ec27162_4222_1_294

omit g in
@[reducible] noncomputable def ec27162_4222_1_1208 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064596) ec27162_4222_1_72 (ec27162_4222_1_1194 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1213 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1136 A D κ H c S) ec27162_4222_1_510

omit g in
@[reducible] noncomputable def ec27162_4222_1_1223 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762435980390300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_238) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762435980390300) ec27162_4222_1_238 A (ec27162_4222_1_1191 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1225 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_245) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) ec27162_4222_1_245 A (ec27162_4222_1_1193 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1232 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_330) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163200) ec27162_4222_1_330 ec27162_4222_1_475 (ec27162_4222_1_1132 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1242 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_270) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) ec27162_4222_1_270 (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1107 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1250 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) ec27162_4222_1_138) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) ec27162_4222_1_138 (ec27162_4222_1_1136 A D κ H c S) (ec27162_4222_1_825 B)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1254 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762435980390300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_320) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762435980390300) ec27162_4222_1_320 (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_1223 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1255 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_323) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) ec27162_4222_1_323 (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_1225 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1263 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_349) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) ec27162_4222_1_349 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1242 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1269 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064840) ec27162_4222_1_228 (ec27162_4222_1_1250 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1289 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_393) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) ec27162_4222_1_393 B (ec27162_4222_1_1263 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1298 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1120 A D κ H c S) (ec27162_4222_1_1120 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1301 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Nat :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_154 (ec27162_4222_1_1116 A D κ H c S) (ec27162_4222_1_1116 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1303 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_358) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) ec27162_4222_1_358 (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_1255 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1304 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762435980390300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_365) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762435980390300) ec27162_4222_1_365 (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_1254 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1306 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_15 (ec27162_4222_1_1301 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1307 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1844674407370955163200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_369) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1844674407370955163200) ec27162_4222_1_369 (ec27162_4222_1_836 A D κ H c S) (ec27162_4222_1_1232 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1310 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Fintype.{0} (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @instFintypeSum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (ec27162_4222_1_1096 A D κ H c S) (ec27162_4222_1_1096 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1317 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Nat :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_154 (ec27162_4222_1_1137 A D κ H c S) (ec27162_4222_1_1137 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1330 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_403) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) ec27162_4222_1_403 (ec27162_4222_1_446 A) (ec27162_4222_1_1303 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_4222_1_1332 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762435980390300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_394) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762435980390300) ec27162_4222_1_394 (ec27162_4222_1_446 A) (ec27162_4222_1_1304 A D κ H c S)

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

lemma value_mult {x : a.Axis → ℤ} (hx : a.decode x = a.z₀) :
    |(eval x a.mult : ℝ)| = exp (a.T * H) := by
  rw [mult, map_mul, map_pow, eval_X, ← a.decode_none x, ← decode, hx]
  exact a.value

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
theorem ec48127_4810_1_155 :
    ∀ (K : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (Real.exp K)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).1)

omit g in
theorem ec48127_4810_1_175 :
    ∀ (K : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_4810_1_9 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4810_1_9 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec48127_4810_1_9 K)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4810_1_9 K) (ec48127_4810_1_11 K).1)

omit g in
theorem ec48127_4810_1_447 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_73 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_4810_1_329 B K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11258999050411566608416776)) (ec48127_4810_1_428 B K)

omit g in
theorem ec48127_4810_1_450 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_70 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_4810_1_363 B K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11258999050411566612873220)) (ec48127_4810_1_445 B K)

omit g in
theorem ec48127_4810_1_486 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_315 ec48127_4810_1_348) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_485 B K (ec48127_4810_1_155 K)

omit g in
theorem ec48127_4810_1_489 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.mul (Nat.succ (nat_lit 24)) ec48127_4810_1_398) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_438 B K ec48127_4810_1_398 Bool.true (nat_lit 24) (ec48127_4810_1_486 B K)

omit g in
theorem ec48127_4810_1_494 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_290 ec48127_4810_1_344) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_493 B K (ec48127_4810_1_175 K)

omit g in
theorem ec48127_4810_1_496 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.mul (Nat.succ (nat_lit 53687091199)) ec48127_4810_1_388) Bool.true :=
  fun (B K : Real) ↦ ec48127_4810_1_438 B K ec48127_4810_1_388 Bool.true (nat_lit 53687091199) (ec48127_4810_1_494 B K)

omit g in
theorem ec48127_4810_1_497 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_310 ec48127_4810_1_337) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_491 B K ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false B).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (ec48127_4810_1_457 B K H g)))

omit g in
theorem ec48127_4810_1_498 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) ec48127_4810_1_399 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_391 ec48127_4810_1_399) (Bool.or Bool.true Bool.true) :=
  fun (B K : Real) ↦ ec48127_4810_1_435 B K ec48127_4810_1_391 ec48127_4810_1_399 Bool.true Bool.true (ec48127_4810_1_496 B K)

omit g in
theorem ec48127_4810_1_499 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_305 ec48127_4810_1_340) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_492 B K ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false K).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K (ec48127_4810_1_458 B K H g)))

omit g in
theorem ec48127_4810_1_500 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.mul (Nat.succ (nat_lit 819199)) ec48127_4810_1_390) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_438 B K ec48127_4810_1_390 Bool.true (nat_lit 819199) (ec48127_4810_1_497 B K H g)

omit g in
theorem ec48127_4810_1_501 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.mul (Nat.succ (nat_lit 819199)) ec48127_4810_1_389) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_438 B K ec48127_4810_1_389 Bool.true (nat_lit 819199) (ec48127_4810_1_499 B K H g)

omit g in
theorem ec48127_4810_1_503 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) ec48127_4810_1_403 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_392 ec48127_4810_1_403) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_435 B K ec48127_4810_1_392 ec48127_4810_1_403 Bool.true Bool.false (ec48127_4810_1_500 B K H g)

omit g in
theorem ec48127_4810_1_504 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) ec48127_4810_1_385 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_393 ec48127_4810_1_385) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_435 B K ec48127_4810_1_393 ec48127_4810_1_385 Bool.true Bool.true (ec48127_4810_1_501 B K H g)

omit g in
theorem ec48127_4810_1_510 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_391 ec48127_4810_1_399) (Bool.or Bool.true Bool.true) :=
  fun (B K : Real) ↦ ec48127_4810_1_498 B K (ec48127_4810_1_489 B K)

omit g in
theorem ec48127_4810_1_511 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_392 ec48127_4810_1_403) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_503 B K H g (ec48127_4810_1_483 B K H g)

omit g in
theorem ec48127_4810_1_512 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) ec48127_4810_1_419 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_426 ec48127_4810_1_419) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_435 B K ec48127_4810_1_426 ec48127_4810_1_419 Bool.true Bool.true (ec48127_4810_1_511 B K H g)

omit g in
theorem ec48127_4810_1_514 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_393 ec48127_4810_1_385) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_504 B K H g (ec48127_4810_1_507 B K)

omit g in
theorem ec48127_4810_1_515 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) ec48127_4810_1_444 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_422 ec48127_4810_1_444) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_435 B K ec48127_4810_1_422 ec48127_4810_1_444 Bool.true Bool.false (ec48127_4810_1_514 B K H g)

omit g in
theorem ec48127_4810_1_516 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_422 ec48127_4810_1_444) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_515 B K H g (ec48127_4810_1_513 B K H g)

omit g in
theorem ec48127_4810_1_517 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) ec48127_4810_1_454 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4810_1_434 B K) (Nat.add ec48127_4810_1_453 ec48127_4810_1_454) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_435 B K ec48127_4810_1_453 ec48127_4810_1_454 Bool.true Bool.true (ec48127_4810_1_516 B K H g)

omit g in
theorem ec48127_4810_1_548 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4810_1_64 d) :=
  fun (B K : Real) ↦ ec48127_4810_1_331 B K

omit g in
theorem ec48127_4810_1_551 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K)) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_73 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_4810_1_447 B K

omit g in
theorem ec48127_4810_1_552 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K)) ec48127_4810_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4810_1_70 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_4810_1_450 B K

omit g in
theorem ec48127_4810_1_556 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real Real.instLE (ec48127_4810_1_203 B K) (ec48127_4810_1_23 K)) → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real Real.instLE (ec48127_4810_1_203 B K) (ec48127_4810_1_23 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 259614842926739536780266446431846400) ec48127_4810_1_224 (ec48127_4810_1_429 B K) (Nat.add ec48127_4810_1_453 ec48127_4810_1_454) (ec48127_4810_1_517 B K H g (ec48127_4810_1_528 B K ec48127_4810_1_446 ec48127_4810_1_451 Bool.true Bool.true (ec48127_4810_1_528 B K ec48127_4810_1_380 ec48127_4810_1_425 Bool.true Bool.true (ec48127_4810_1_521 B K ec48127_4810_1_379 Bool.true (nat_lit 53687091199) (ec48127_4810_1_437 B K (ec48127_4810_1_54 K) (ec48127_4810_1_542 B K) ec48127_4810_1_264 ec48127_4810_1_313 (ec48127_4810_1_431 B K ec48127_4810_1_117 (ec48127_4810_1_54 K) (ec48127_4810_1_319 B K) (ec48127_4810_1_465 B K)) (ec48127_4810_1_433 B K ec48127_4810_1_220 (ec48127_4810_1_542 B K) (ec48127_4810_1_423 B K) (ec48127_4810_1_432 B K)) (ec48127_4810_1_554 B K h))) (ec48127_4810_1_510 B K)) (ec48127_4810_1_512 B K H g (ec48127_4810_1_506 B K H g (ec48127_4810_1_521 B K ec48127_4810_1_400 Bool.false (nat_lit 53687091199) (ec48127_4810_1_477 B K (ec48127_4810_1_30 (nat_lit 1) (ec48127_4810_1_529 B K) (ec48127_4810_1_540 B K) (ec48127_4810_1_555 B K h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec48127_4810_1_64 (ec48127_4810_1_316 B K) (Nat.add ec48127_4810_1_256 ec48127_4810_1_215) (ec48127_4810_1_529 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_4810_1_540 B K)) (ec48127_4810_1_77 ec48127_4810_1_0) (Nat.mul (nat_lit 2) ec48127_4810_1_166) (ec48127_4810_1_539 B K ec48127_4810_1_0 (ec48127_4810_1_529 B K) ec48127_4810_1_141 (ec48127_4810_1_524 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4810_1_530 B K) (ec48127_4810_1_540 B K) ec48127_4810_1_166 (nat_lit 2) (ec48127_4810_1_548 B K ec48127_4810_1_36 (ec48127_4810_1_540 B K) (ec48127_4810_1_265 B K) (ec48127_4810_1_336 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4810_1_530 B K) ec48127_4810_1_256 ec48127_4810_1_215 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_4810_1_530 B K) (ec48127_4810_1_529 B K) (ec48127_4810_1_538 B K) ec48127_4810_1_127 ec48127_4810_1_209 (ec48127_4810_1_548 B K ec48127_4810_1_0 (ec48127_4810_1_529 B K) ec48127_4810_1_141 (ec48127_4810_1_524 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4810_1_530 B K) (ec48127_4810_1_540 B K) ec48127_4810_1_53 ec48127_4810_1_169 ec48127_4810_1_104 (ec48127_4810_1_531 B K) (ec48127_4810_1_539 B K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_4810_1_536 B K))) (ec48127_4810_1_541 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_4810_1_530 B K) ec48127_4810_1_53 (ec48127_4810_1_540 B K) ec48127_4810_1_114 ec48127_4810_1_169 (ec48127_4810_1_548 B K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_4810_1_536 B K)) (ec48127_4810_1_531 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11258999050411566608416768) ec48127_4810_1_41 (ec48127_4810_1_219 B K) (Nat.add ec48127_4810_1_196 ec48127_4810_1_156) ec48127_4810_1_53 (ec48127_4810_1_540 B K) ec48127_4810_1_63 (ec48127_4810_1_55 ec48127_4810_1_6) (ec48127_4810_1_519 B K) (ec48127_4810_1_535 B K ec48127_4810_1_6 (ec48127_4810_1_540 B K) ec48127_4810_1_130 (ec48127_4810_1_550 B K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4810_1_532 B K) ec48127_4810_1_196 ec48127_4810_1_156 Bool.true Bool.true (ec48127_4810_1_522 B K ec48127_4810_1_89 (ec48127_4810_1_540 B K) ec48127_4810_1_113 ec48127_4810_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4810_1_532 B K) ec48127_4810_1_53 ec48127_4810_1_67 (nat_lit 2814749762602891652104191) (ec48127_4810_1_535 B K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11258999050411566608416768)) (ec48127_4810_1_374 B K))) (ec48127_4810_1_241 B K ec48127_4810_1_6 (ec48127_4810_1_540 B K) ec48127_4810_1_130 (ec48127_4810_1_550 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 11258999050411566608416776) ec48127_4810_1_73 (ec48127_4810_1_317 B K) (Nat.add ec48127_4810_1_214 ec48127_4810_1_253) ec48127_4810_1_89 (ec48127_4810_1_540 B K) (Nat.mul (nat_lit 2814749762602891652104191) ec48127_4810_1_98) (ec48127_4810_1_92 ec48127_4810_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4810_1_518 B K) ec48127_4810_1_53 ec48127_4810_1_98 (nat_lit 2814749762602891652104191) (ec48127_4810_1_551 B K)) (ec48127_4810_1_525 B K ec48127_4810_1_45 (ec48127_4810_1_540 B K) (ec48127_4810_1_520 B K) (ec48127_4810_1_549 B K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4810_1_518 B K) ec48127_4810_1_214 ec48127_4810_1_253 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4810_1_518 B K) ec48127_4810_1_78 (ec48127_4810_1_529 B K) ec48127_4810_1_150 ec48127_4810_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4810_1_518 B K) ec48127_4810_1_53 ec48127_4810_1_108 (nat_lit 2814749762602891652104192) (ec48127_4810_1_525 B K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11258999050411566608416776)) (ec48127_4810_1_428 B K))) (ec48127_4810_1_547 B K ec48127_4810_1_12 (ec48127_4810_1_529 B K) ec48127_4810_1_143 (ec48127_4810_1_523 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 11258999050411566612873220) ec48127_4810_1_70 (ec48127_4810_1_343 B K) (Nat.add ec48127_4810_1_222 ec48127_4810_1_273) ec48127_4810_1_78 (ec48127_4810_1_529 B K) (Nat.mul (nat_lit 2814749762602891652104192) ec48127_4810_1_111) (ec48127_4810_1_75 ec48127_4810_1_46) (ec48127_4810_1_526 B K (nat_lit 2814749762602891652104192) (ec48127_4810_1_552 B K)) (ec48127_4810_1_543 B K ec48127_4810_1_46 (ec48127_4810_1_529 B K) (ec48127_4810_1_537 B K) (ec48127_4810_1_534 B K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4810_1_527 B K) ec48127_4810_1_222 ec48127_4810_1_273 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4810_1_527 B K) ec48127_4810_1_205 Bool.true (nat_lit 65535) (ec48127_4810_1_533 B K ec48127_4810_1_90 (ec48127_4810_1_542 B K) ec48127_4810_1_148 ec48127_4810_1_131 (ec48127_4810_1_545 B K ec48127_4810_1_53 ec48127_4810_1_94 (nat_lit 42949672891279474688) (ec48127_4810_1_543 B K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11258999050411566612873220)) (ec48127_4810_1_445 B K))) (ec48127_4810_1_544 B K ec48127_4810_1_15 (ec48127_4810_1_542 B K) ec48127_4810_1_138 (ec48127_4810_1_546 B K)) (ec48127_4810_1_100 (ec48127_4810_1_54 K) (ec48127_4810_1_542 B K) (ec48127_4810_1_100 (ec48127_4810_1_9 K) (ec48127_4810_1_54 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 171798691565122355204) ec48127_4810_1_72 (ec48127_4810_1_240 K) (Nat.add ec48127_4810_1_229 ec48127_4810_1_274) ec48127_4810_1_90 (ec48127_4810_1_9 K) (Nat.mul (nat_lit 42949672891279474688) ec48127_4810_1_96) (ec48127_4810_1_83 ec48127_4810_1_19) (ec48127_4810_1_321 K (nat_lit 42949672891279474688) (ec48127_4810_1_418 K)) (ec48127_4810_1_281 K ec48127_4810_1_19 (ec48127_4810_1_9 K) ec48127_4810_1_142 (ec48127_4810_1_387 K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4810_1_279 K) ec48127_4810_1_229 ec48127_4810_1_274 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4810_1_279 K) ec48127_4810_1_221 Bool.true (nat_lit 65535) (ec48127_4810_1_286 K ec48127_4810_1_86 (ec48127_4810_1_40 K) ec48127_4810_1_140 ec48127_4810_1_165 (ec48127_4810_1_284 K ec48127_4810_1_53 ec48127_4810_1_105 (nat_lit 655359998951424) (ec48127_4810_1_281 K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565122355204)) (ec48127_4810_1_407 K))) (ec48127_4810_1_278 K ec48127_4810_1_39 (ec48127_4810_1_40 K) (ec48127_4810_1_190 K) (ec48127_4810_1_280 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec48127_4810_1_86 (Real.exp K) (ec48127_4810_1_40 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2621440000262148) ec48127_4810_1_61 (ec48127_4810_1_232 K) (Nat.add ec48127_4810_1_223 ec48127_4810_1_272) ec48127_4810_1_86 (Real.exp K) (Nat.mul (nat_lit 655359998951424) ec48127_4810_1_107) (ec48127_4810_1_85 ec48127_4810_1_33) (ec48127_4810_1_318 K (nat_lit 655359998951424) (ec48127_4810_1_415 K)) (ec48127_4810_1_266 K ec48127_4810_1_33 (Real.exp K) (ec48127_4810_1_199 K) (ec48127_4810_1_268 K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4810_1_270 K) ec48127_4810_1_223 ec48127_4810_1_272 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4810_1_270 K) ec48127_4810_1_207 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_4810_1_270 K) ec48127_4810_1_88 (ec48127_4810_1_25 K) ec48127_4810_1_146 ec48127_4810_1_132 (ec48127_4810_1_277 K ec48127_4810_1_53 ec48127_4810_1_110 (nat_lit 10000000000) (ec48127_4810_1_266 K (nat_lit 1) ec48127_4810_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440000262148)) (ec48127_4810_1_406 K))) (ec48127_4810_1_269 K ec48127_4810_1_4 (ec48127_4810_1_25 K) ec48127_4810_1_145 (ec48127_4810_1_384 K)) (ec48127_4810_1_417 B K H g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4810_1_270 K) (ec48127_4810_1_50 K) (ec48127_4810_1_129 K) ec48127_4810_1_168 ec48127_4810_1_218 (ec48127_4810_1_277 K (ec48127_4810_1_25 K) ec48127_4810_1_149 (nat_lit 65536) (ec48127_4810_1_266 K ec48127_4810_1_4 (ec48127_4810_1_25 K) ec48127_4810_1_145 (ec48127_4810_1_384 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4810_1_270 K) (Real.exp K) ec48127_4810_1_80 ec48127_4810_1_164 ec48127_4810_1_147 (ec48127_4810_1_269 K ec48127_4810_1_33 (Real.exp K) (ec48127_4810_1_199 K) (ec48127_4810_1_268 K)) (ec48127_4810_1_318 K (nat_lit 1048576) (ec48127_4810_1_415 K))) (ec48127_4810_1_155 K)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48127_4810_1_40 K) (Real.exp K) (ec48127_4810_1_22 K))))) (ec48127_4810_1_286 K (ec48127_4810_1_65 K) (ec48127_4810_1_157 K) ec48127_4810_1_176 ec48127_4810_1_213 (ec48127_4810_1_284 K (ec48127_4810_1_40 K) ec48127_4810_1_163 (nat_lit 65536) (ec48127_4810_1_281 K ec48127_4810_1_39 (ec48127_4810_1_40 K) (ec48127_4810_1_190 K) (ec48127_4810_1_280 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4810_1_279 K) (ec48127_4810_1_9 K) ec48127_4810_1_80 ec48127_4810_1_144 ec48127_4810_1_135 (ec48127_4810_1_278 K ec48127_4810_1_19 (ec48127_4810_1_9 K) ec48127_4810_1_142 (ec48127_4810_1_387 K)) (ec48127_4810_1_321 K (nat_lit 1048576) (ec48127_4810_1_418 K))) (ec48127_4810_1_175 K)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48127_4810_1_54 K) (ec48127_4810_1_9 K) (ec48127_4810_1_29 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec48127_4810_1_54 K) (ec48127_4810_1_542 B K) (ec48127_4810_1_554 B K h))))) (ec48127_4810_1_533 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_4810_1_542 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4810_1_529 B K) ec48127_4810_1_80) ec48127_4810_1_161 ec48127_4810_1_217 (ec48127_4810_1_545 B K (ec48127_4810_1_542 B K) ec48127_4810_1_124 (nat_lit 65536) (ec48127_4810_1_543 B K ec48127_4810_1_15 (ec48127_4810_1_542 B K) ec48127_4810_1_138 (ec48127_4810_1_546 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4810_1_527 B K) (ec48127_4810_1_529 B K) ec48127_4810_1_80 ec48127_4810_1_172 ec48127_4810_1_123 (ec48127_4810_1_544 B K ec48127_4810_1_46 (ec48127_4810_1_529 B K) (ec48127_4810_1_537 B K) (ec48127_4810_1_534 B K)) (ec48127_4810_1_526 B K (nat_lit 1048576) (ec48127_4810_1_552 B K))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec48127_4810_1_529 B K)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4810_1_529 B K) (ec48127_4810_1_555 B K h))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_4810_1_518 B K) (ec48127_4810_1_529 B K) (ec48127_4810_1_538 B K) ec48127_4810_1_133 ec48127_4810_1_206 (ec48127_4810_1_525 B K ec48127_4810_1_12 (ec48127_4810_1_529 B K) ec48127_4810_1_143 (ec48127_4810_1_523 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4810_1_518 B K) (ec48127_4810_1_540 B K) ec48127_4810_1_53 ec48127_4810_1_167 ec48127_4810_1_98 (ec48127_4810_1_547 B K ec48127_4810_1_45 (ec48127_4810_1_540 B K) (ec48127_4810_1_520 B K) (ec48127_4810_1_549 B K)) (ec48127_4810_1_551 B K)) (ec48127_4810_1_541 B K))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_4810_1_532 B K) ec48127_4810_1_116 Bool.true (nat_lit 2814749762602891652104189) (ec48127_4810_1_522 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_4810_1_53 (nat_lit 0) ec48127_4810_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_4810_1_532 B K)) (ec48127_4810_1_519 B K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec48127_4810_1_557 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec48127_4810_1_203 B K) (ec48127_4810_1_23 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec48127_4810_1_203 B K) (ec48127_4810_1_23 K)) (ec48127_4810_1_556 B K H g)

omit g in
theorem ec48127_4810_1_558 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_203 B K) (ec48127_4810_1_121 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (by (try delta Preorder.toLE Real.instPreorder Nat.iterate instOfNatNat); exact (ec48127_4810_1_557 B K H g))

omit g in
theorem ec48127_4810_1_559 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 ec48127_4810_1_158 (ec48127_4810_1_203 B K)) (ec48127_4810_1_121 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 ec48127_4810_1_158 (ec48127_4810_1_203 B K)) (ec48127_4810_1_121 K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_203 B K) (ec48127_4810_1_121 K)) ((by (try delta Monoid.toMulOneClass Real.instMonoid); exact (@ec48127_4810_1_17 (ec48127_4810_1_26 (@instHMul.{0} Real (@MulOne.toMul.{0} Real ec48127_4810_1_60)) (ec48127_4810_1_3 (@One.toOfNat1.{0} Real (@MulOne.toOne.{0} Real ec48127_4810_1_60))) (ec48127_4810_1_203 B K)) (ec48127_4810_1_203 B K) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) _a (ec48127_4810_1_121 K)) (@one_mul.{0} Real ec48127_4810_1_31 (ec48127_4810_1_203 B K))))) (ec48127_4810_1_558 B K H g)

omit g in
theorem ec48127_4810_1_560 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 (ec48127_4810_1_159 ec48127_4810_1_53 (ec48127_4810_1_34 B K H a)) (ec48127_4810_1_203 B K)) (ec48127_4810_1_121 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 (ec48127_4810_1_159 ec48127_4810_1_53 (ec48127_4810_1_34 B K H a)) (ec48127_4810_1_203 B K)) (ec48127_4810_1_121 K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 ec48127_4810_1_158 (ec48127_4810_1_203 B K)) (ec48127_4810_1_121 K)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 (ec48127_4810_1_159 ec48127_4810_1_53 (ec48127_4810_1_34 B K H a)) (ec48127_4810_1_203 B K)) (ec48127_4810_1_121 K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 ec48127_4810_1_158 (ec48127_4810_1_203 B K)) (ec48127_4810_1_121 K))) (@ec48127_4810_1_17 (ec48127_4810_1_159 ec48127_4810_1_158 (ec48127_4810_1_34 B K H a)) ec48127_4810_1_158 (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 _a (ec48127_4810_1_203 B K)) (ec48127_4810_1_121 K)) (@one_pow.{0} Real Real.instMonoid (ec48127_4810_1_34 B K H a)))) (ec48127_4810_1_559 B K H g)

omit g in
theorem ec48127_4810_1_561 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_395 B K H a) (ec48127_4810_1_121 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_395 B K H a) (ec48127_4810_1_121 K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 (ec48127_4810_1_159 ec48127_4810_1_53 (ec48127_4810_1_34 B K H a)) (ec48127_4810_1_203 B K)) (ec48127_4810_1_121 K)) ((by (try delta OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis Int.instCommSemiring); exact (@ec48127_4810_1_17 (@Norm.norm.{0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int ec48127_4810_1_57) (@SeminormedRing.toNorm.{0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int ec48127_4810_1_57) (@SeminormedCommRing.toSeminormedRing.{0} (@MvPolynomial.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int ec48127_4810_1_57) (@OAI.NumberTheory.Transcendence.MvPolynomialNorm.instSeminormedCommRingMvPolynomial_solutions.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int ec48127_4810_1_1))) (ec48127_4810_1_200 B K H a ec48127_4810_1_57 (ec48127_4810_1_189 B K H a))) ec48127_4810_1_53 (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4810_1_66 (ec48127_4810_1_159 _a (ec48127_4810_1_34 B K H a)) (ec48127_4810_1_203 B K)) (ec48127_4810_1_121 K)) (@MvPolynomial.norm_X.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) Int ec48127_4810_1_1 Int.instNormOneClass (ec48127_4810_1_189 B K H a))))) (ec48127_4810_1_560 B K H a g)

/-! ## Target -/

lemma fits (i : a.ι) : |a.z₀ (some i)| < a.z₀ none ^ a.len i := by
  have h : K * a.size (some i) < a.len i := by
    rw [len, Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  rw [size, sizes, ← mul_div_assoc, div_lt_iff₀ g.Hpos, mul_comm K,
    ← lt_div_iff₀ g.Kpos, mul_div_assoc] at h
  rw [← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_pow]
  refine (Real.le_exp_log _).trans_lt ?_
  rw [Real.log_abs]
  refine (Real.exp_lt_exp.mpr h).trans_le ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le a.base.1 _

lemma target :
    ∃ x, a.decode x = a.z₀ ∧ ∀ j, |(x j : ℝ)| ≤ 2 * exp (H / K) := by
  have hb := a.base_pos.le
  choose d hd small using fun i => signed (by exact_mod_cast hb) (a.fits g i)
  let x : a.Axis → ℤ := fun v => v.elim (a.z₀ none) (fun p => d p.1 p.2)
  refine ⟨x, funext ?_, fun j => le_trans ?_ a.base.2⟩
  · rintro (_ | i)
    · exact a.decode_none x
    · simp only [decode, code, Option.elim_some, Digits.poly, map_sum, map_mul, map_pow, eval_X]
      exact hd i
  · rcases j with _ | ⟨i, k⟩
    · exact (abs_of_nonneg hb).le
    · exact_mod_cast small i k

/-! ## Lift -/

omit g in
theorem ec48127_8529_1_588 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_207 K J))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_207 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec48127_8529_1_207 K J)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_207 K J) (ec48127_8529_1_384 K J hJ))

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1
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

@[reducible] noncomputable def ec74239_1292_1_2 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec74239_1292_1_10 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec74239_1292_1_11 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_1292_1_2 P)

@[reducible] noncomputable def ec74239_1292_1_15 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_1292_1_11 P)

@[reducible] noncomputable def ec74239_1292_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1292_1_2 P)

@[reducible] noncomputable def ec74239_1292_1_26 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1292_1_11 P)

@[reducible] noncomputable def ec74239_1292_1_32 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_1292_1_15 P)

@[reducible] noncomputable def ec74239_1292_1_36 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1292_1_15 P)

@[reducible] noncomputable def ec74239_1292_1_45 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1292_1_32 P)

@[reducible] noncomputable def ec74239_1292_1_55 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec74239_1292_1_10 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec74239_1292_1_62 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614078674587999085190971392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614078674587999085190971392) (nat_lit 1) (ec74239_1292_1_19 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 39614078674587999085190971392))

@[reducible] noncomputable def ec74239_1292_1_64 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec74239_1292_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec74239_1292_1_69 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) (nat_lit 1) ec74239_1292_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640))

@[reducible] noncomputable def ec74239_1292_1_70 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec74239_1292_1_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec74239_1292_1_106 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec74239_1292_1_72 (ec74239_1292_1_2 P) ec74239_1292_1_16

@[reducible] noncomputable def ec74239_1292_1_108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec74239_1292_1_106 P)

@[reducible] noncomputable def ec74239_1292_1_111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614078674587999085190971392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) ec74239_1292_1_5) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614078674587999085190971392) ec74239_1292_1_5 ec74239_1292_1_31 (ec74239_1292_1_62 P)

@[reducible] noncomputable def ec74239_1292_1_117 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec74239_1292_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec74239_1292_1_8 (ec74239_1292_1_45 P) (ec74239_1292_1_55 P)

@[reducible] noncomputable def ec74239_1292_1_118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec74239_1292_1_3) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec74239_1292_1_3 (ec74239_1292_1_26 P) ec74239_1292_1_69

@[reducible] noncomputable def ec74239_1292_1_119 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1292_1_106 P)

@[reducible] noncomputable def ec74239_1292_1_125 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1292_1_108 P)

@[reducible] noncomputable def ec74239_1292_1_140 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614078674587999085190971392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) ec74239_1292_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614078674587999085190971392) ec74239_1292_1_18 (ec74239_1292_1_26 P) (ec74239_1292_1_111 P)

@[reducible] noncomputable def ec74239_1292_1_141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec74239_1292_1_20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec74239_1292_1_20 (ec74239_1292_1_15 P) (ec74239_1292_1_117 P)

@[reducible] noncomputable def ec74239_1292_1_144 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec74239_1292_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec74239_1292_1_17 ec74239_1292_1_44 (ec74239_1292_1_118 P)

@[reducible] noncomputable def ec74239_1292_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec74239_1292_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec74239_1292_1_1 ec74239_1292_1_116 ec74239_1292_1_70

@[reducible] noncomputable def ec74239_1292_1_155 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 39614078674587999085190971392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) ec74239_1292_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 39614078674587999085190971392) ec74239_1292_1_40 (ec74239_1292_1_2 P) (ec74239_1292_1_140 P)

@[reducible] noncomputable def ec74239_1451_1_149 :
    Real :=
  ec74239_1451_1_45 ec74239_1451_1_129

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


