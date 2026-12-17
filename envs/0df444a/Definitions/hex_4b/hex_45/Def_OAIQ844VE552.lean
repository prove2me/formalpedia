-- Prove2me | Definitions.hex_4b.hex_45.Def_OAIQ844VE552
-- name    : OAIQ844VE552
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:33:20.490898+00:00
-- url     : https://prove2.me/theorems/4b45e60c-b016-558b-923d-e5e85de64d1e
-- title:
--   Definitions bundle OAIQ844VE552 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 659 declarations of OpenAI's Lean: 285 definitions and 374 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_705`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1896_1_23`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1896_1_25`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1896_1_27`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1896_1_30`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1896_1_32`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1896_1_33`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1896_1_35`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1896_1_39`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1896_1_46`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_1974_1_139` and 245 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE528` and `OAIQ844VE530` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE558`, `OAIQ844VE559` and `OAIQ844VE561`.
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
import Definitions.hex_e7.hex_9a.Def_OAIQ844VE528
import Definitions.hex_b6.hex_8f.Def_OAIQ844VE530

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

attribute [local instance] s_ne_zero

@[reducible] noncomputable def ec82752_1634_1_705 :
    Nat :=
  ec82752_1634_1_551 ec82752_1634_1_241

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

namespace Range

variable {P}
  {u : ℝ}

@[reducible] noncomputable def ec91734_1896_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1896_1_21

@[reducible] noncomputable def ec91734_1896_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1896_1_21

@[reducible] noncomputable def ec91734_1896_1_27 :
    Nat :=
  ec91734_1896_1_23 (nat_lit 1)

@[reducible] noncomputable def ec91734_1896_1_30 :
    Nat :=
  ec91734_1896_1_25 (nat_lit 1)

@[reducible] noncomputable def ec91734_1896_1_32 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_1896_1_30

@[reducible] noncomputable def ec91734_1896_1_33 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec91734_1896_1_27

@[reducible] noncomputable def ec91734_1896_1_35 :
    Nat :=
  ec91734_1896_1_25 ec91734_1896_1_1

@[reducible] noncomputable def ec91734_1896_1_39 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec91734_1896_1_32

@[reducible] noncomputable def ec91734_1896_1_46 :
    Nat :=
  Nat.add ec91734_1896_1_33 ec91734_1896_1_35

theorem ec91734_1896_1_63 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec91734_1896_1_55) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec91734_1896_1_55 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

theorem ec91734_1896_1_98 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_1896_1_21 ec91734_1896_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_1896_1_21 ec91734_1896_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1896_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec91734_1896_1_21 ec91734_1896_1_82

theorem ec91734_1896_1_99 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_1896_1_21 ec91734_1896_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_1896_1_21 ec91734_1896_1_82) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1896_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec91734_1896_1_21 ec91734_1896_1_82

theorem ec91734_1896_1_229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_1896_1_228 P u)

theorem ec91734_1896_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_1896_1_228 P u)

theorem ec91734_1896_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1896_1_228 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_1896_1_228 P u)

theorem ec91734_1896_1_235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_1896_1_228 P u)

theorem ec91734_1896_1_236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1896_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_1896_1_228 P u)

theorem ec91734_1974_1_14 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (And (@LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)

@[reducible] noncomputable def ec91734_1974_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_22

@[reducible] noncomputable def ec91734_1974_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_22

@[reducible] noncomputable def ec91734_1974_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_21

@[reducible] noncomputable def ec91734_1974_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_21

@[reducible] noncomputable def ec91734_1974_1_30 :
    Nat :=
  ec91734_1974_1_26 (nat_lit 1)

@[reducible] noncomputable def ec91734_1974_1_31 :
    Nat :=
  ec91734_1974_1_24 (nat_lit 1)

@[reducible] noncomputable def ec91734_1974_1_36 :
    Nat :=
  ec91734_1974_1_23 (nat_lit 1)

@[reducible] noncomputable def ec91734_1974_1_38 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec91734_1974_1_36

@[reducible] noncomputable def ec91734_1974_1_39 :
    Nat :=
  ec91734_1974_1_25 ec91734_1974_1_5

@[reducible] noncomputable def ec91734_1974_1_40 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_1974_1_31

@[reducible] noncomputable def ec91734_1974_1_41 :
    Nat :=
  ec91734_1974_1_24 ec91734_1974_1_3

@[reducible] noncomputable def ec91734_1974_1_42 :
    Nat :=
  ec91734_1974_1_26 ec91734_1974_1_5

@[reducible] noncomputable def ec91734_1974_1_45 :
    Nat :=
  Nat.mul (nat_lit 20) ec91734_1974_1_39

@[reducible] noncomputable def ec91734_1974_1_48 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_1974_1_42

@[reducible] noncomputable def ec91734_1974_1_49 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec91734_1974_1_40

@[reducible] noncomputable def ec91734_1974_1_51 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19)) ec91734_1974_1_48

@[reducible] noncomputable def ec91734_1974_1_54 :
    Nat :=
  Nat.add ec91734_1974_1_38 ec91734_1974_1_41

@[reducible] noncomputable def ec91734_1974_1_56 :
    Nat :=
  Nat.add ec91734_1974_1_45 ec91734_1974_1_30

theorem ec91734_1974_1_62 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_1974_1_58 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_1974_1_58 P))) (ec91734_1974_1_58 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_1974_1_58 P)

theorem ec91734_1974_1_63 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_1974_1_58 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_1974_1_62 P).1

theorem ec91734_1974_1_71 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec91734_1974_1_55 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 20) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_1974_1_55 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20))

theorem ec91734_1974_1_74 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec91734_1974_1_65) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec91734_1974_1_65 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

theorem ec91734_1974_1_83 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1974_1_75 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1974_1_19 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1974_1_75 P) → @LT.lt.{0} Real Real.instLT (ec91734_1974_1_19 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91734_1974_1_75 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1974_1_19 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91734_1974_1_75 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec91734_1974_1_19 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1974_1_75 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1974_1_19 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1974_1_75 P) → @LE.le.{0} Real Real.instLE (ec91734_1974_1_19 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91734_1974_1_75 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1974_1_19 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91734_1974_1_75 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91734_1974_1_19 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1974_1_75 P) → @LE.le.{0} Real Real.instLE (ec91734_1974_1_75 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_1974_1_19 P) → @LE.le.{0} Real Real.instLE (ec91734_1974_1_19 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_1974_1_75 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_1974_1_19 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_1974_1_75 P) (ec91734_1974_1_19 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_1974_1_75 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_1974_1_19 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91734_1974_1_75 P) (ec91734_1974_1_19 P)

@[reducible] noncomputable def ec91734_1974_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85

@[reducible] noncomputable def ec91734_1974_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85

@[reducible] noncomputable def ec91734_1974_1_91 :
    Nat :=
  ec91734_1974_1_89 (nat_lit 1)

@[reducible] noncomputable def ec91734_1974_1_92 :
    Nat :=
  ec91734_1974_1_88 (nat_lit 1)

@[reducible] noncomputable def ec91734_1974_1_94 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_1974_1_92

@[reducible] noncomputable def ec91734_1974_1_95 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_6

@[reducible] noncomputable def ec91734_1974_1_96 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91734_1974_1_91

@[reducible] noncomputable def ec91734_1974_1_97 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_1974_1_91

@[reducible] noncomputable def ec91734_1974_1_99 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_6

@[reducible] noncomputable def ec91734_1974_1_100 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_18

@[reducible] noncomputable def ec91734_1974_1_101 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_18

@[reducible] noncomputable def ec91734_1974_1_102 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3215274765042)) ec91734_1974_1_97

@[reducible] noncomputable def ec91734_1974_1_103 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_33

@[reducible] noncomputable def ec91734_1974_1_104 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_33

theorem ec91734_1974_1_106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_21 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P)

theorem ec91734_1974_1_107 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P) ec91734_1974_1_21 (ec91734_1974_1_87 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P)

theorem ec91734_1974_1_108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_21 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P)

theorem ec91734_1974_1_110 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90

theorem ec91734_1974_1_111 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90

theorem ec91734_1974_1_112 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90 ec91734_1974_1_22 ec91734_1974_1_90 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90

@[reducible] noncomputable def ec91734_1974_1_113 :
    Nat :=
  Nat.mul (nat_lit 594) ec91734_1974_1_104

@[reducible] noncomputable def ec91734_1974_1_114 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_1974_1_103

@[reducible] noncomputable def ec91734_1974_1_115 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_43

@[reducible] noncomputable def ec91734_1974_1_116 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_43

@[reducible] noncomputable def ec91734_1974_1_117 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_46

@[reducible] noncomputable def ec91734_1974_1_118 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_46

@[reducible] noncomputable def ec91734_1974_1_119 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_50

@[reducible] noncomputable def ec91734_1974_1_120 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_50

@[reducible] noncomputable def ec91734_1974_1_121 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_52

@[reducible] noncomputable def ec91734_1974_1_122 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_52

@[reducible] noncomputable def ec91734_1974_1_123 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_53

@[reducible] noncomputable def ec91734_1974_1_124 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_53

@[reducible] noncomputable def ec91734_1974_1_126 :
    Nat :=
  Nat.mul (nat_lit 280) ec91734_1974_1_122

@[reducible] noncomputable def ec91734_1974_1_127 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_57

@[reducible] noncomputable def ec91734_1974_1_128 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_57

@[reducible] noncomputable def ec91734_1974_1_129 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_59

@[reducible] noncomputable def ec91734_1974_1_130 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_59

@[reducible] noncomputable def ec91734_1974_1_131 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_66

@[reducible] noncomputable def ec91734_1974_1_132 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_66

@[reducible] noncomputable def ec91734_1974_1_133 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_69

@[reducible] noncomputable def ec91734_1974_1_134 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_69

theorem ec91734_1974_1_135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec91734_1974_1_76 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_1974_1_76 P)).1 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2.2

@[reducible] noncomputable def ec91734_1974_1_136 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_73

@[reducible] noncomputable def ec91734_1974_1_137 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_73

@[reducible] noncomputable def ec91734_1974_1_138 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_77

@[reducible] noncomputable def ec91734_1974_1_139 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_77

@[reducible] noncomputable def ec91734_1974_1_140 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91734_1974_1_137

@[reducible] noncomputable def ec91734_1974_1_141 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_79

@[reducible] noncomputable def ec91734_1974_1_142 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_79

@[reducible] noncomputable def ec91734_1974_1_143 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_80

@[reducible] noncomputable def ec91734_1974_1_144 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_80

@[reducible] noncomputable def ec91734_1974_1_145 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_82

@[reducible] noncomputable def ec91734_1974_1_146 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_82

@[reducible] noncomputable def ec91734_1974_1_147 :
    Nat :=
  ec91734_1974_1_89 ec91734_1974_1_84

@[reducible] noncomputable def ec91734_1974_1_148 :
    Nat :=
  Nat.mul (nat_lit 2) ec91734_1974_1_146

@[reducible] noncomputable def ec91734_1974_1_149 :
    Nat :=
  ec91734_1974_1_88 ec91734_1974_1_84

@[reducible] noncomputable def ec91734_1974_1_150 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_1974_1_145

@[reducible] noncomputable def ec91734_1974_1_151 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_1974_1_147

@[reducible] noncomputable def ec91734_1974_1_152 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_1974_1_149

@[reducible] noncomputable def ec91734_1974_1_154 :
    Nat :=
  Nat.add ec91734_1974_1_99 ec91734_1974_1_101

@[reducible] noncomputable def ec91734_1974_1_155 :
    Nat :=
  ec91734_1974_1_1 ec91734_1974_1_154

@[reducible] noncomputable def ec91734_1974_1_156 :
    Nat :=
  Nat.add ec91734_1974_1_94 ec91734_1974_1_114

@[reducible] noncomputable def ec91734_1974_1_157 :
    Nat :=
  Nat.add ec91734_1974_1_117 ec91734_1974_1_95

@[reducible] noncomputable def ec91734_1974_1_158 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 46792703446)) ec91734_1974_1_156

@[reducible] noncomputable def ec91734_1974_1_159 :
    Nat :=
  ec91734_1974_1_1 ec91734_1974_1_157

@[reducible] noncomputable def ec91734_1974_1_161 :
    Nat :=
  Nat.add ec91734_1974_1_100 ec91734_1974_1_121

@[reducible] noncomputable def ec91734_1974_1_162 :
    Nat :=
  Nat.add ec91734_1974_1_127 ec91734_1974_1_96

@[reducible] noncomputable def ec91734_1974_1_163 :
    Nat :=
  ec91734_1974_1_1 ec91734_1974_1_161

@[reducible] noncomputable def ec91734_1974_1_164 :
    Nat :=
  Nat.add ec91734_1974_1_116 ec91734_1974_1_130

@[reducible] noncomputable def ec91734_1974_1_165 :
    Nat :=
  ec91734_1974_1_0 ec91734_1974_1_164

@[reducible] noncomputable def ec91734_1974_1_166 :
    Nat :=
  Nat.add ec91734_1974_1_128 ec91734_1974_1_124

@[reducible] noncomputable def ec91734_1974_1_168 :
    Nat :=
  ec91734_1974_1_0 ec91734_1974_1_166

@[reducible] noncomputable def ec91734_1974_1_169 :
    Nat :=
  Nat.add ec91734_1974_1_141 ec91734_1974_1_115

@[reducible] noncomputable def ec91734_1974_1_170 :
    Nat :=
  Nat.add ec91734_1974_1_104 ec91734_1974_1_146

@[reducible] noncomputable def ec91734_1974_1_171 :
    Nat :=
  ec91734_1974_1_0 ec91734_1974_1_169

@[reducible] noncomputable def ec91734_1974_1_172 :
    Nat :=
  Nat.add ec91734_1974_1_126 ec91734_1974_1_136

@[reducible] noncomputable def ec91734_1974_1_173 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1409286118399)) ec91734_1974_1_170

@[reducible] noncomputable def ec91734_1974_1_174 :
    Nat :=
  Nat.add ec91734_1974_1_123 ec91734_1974_1_139

@[reducible] noncomputable def ec91734_1974_1_175 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799)) ec91734_1974_1_172

@[reducible] noncomputable def ec91734_1974_1_176 :
    Nat :=
  Nat.add ec91734_1974_1_131 ec91734_1974_1_134

@[reducible] noncomputable def ec91734_1974_1_177 :
    Nat :=
  Nat.add ec91734_1974_1_113 ec91734_1974_1_151

@[reducible] noncomputable def ec91734_1974_1_178 :
    Nat :=
  ec91734_1974_1_0 ec91734_1974_1_174

@[reducible] noncomputable def ec91734_1974_1_179 :
    Nat :=
  Nat.add ec91734_1974_1_150 ec91734_1974_1_120

@[reducible] noncomputable def ec91734_1974_1_180 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5505023949)) ec91734_1974_1_177

theorem ec91734_1974_1_181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P) ec91734_1974_1_5 (ec91734_1974_1_81 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P) ec91734_1974_1_5 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91734_1974_1_81 P) (ec91734_1974_1_107 P)

@[reducible] noncomputable def ec91734_1974_1_182 :
    Nat :=
  Nat.add ec91734_1974_1_152 ec91734_1974_1_119

theorem ec91734_1974_1_183 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90 ec91734_1974_1_3 ec91734_1974_1_44 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90 ec91734_1974_1_3 ec91734_1974_1_70 ec91734_1974_1_44 ec91734_1974_1_112

@[reducible] noncomputable def ec91734_1974_1_184 :
    Nat :=
  Nat.add ec91734_1974_1_133 ec91734_1974_1_138

@[reducible] noncomputable def ec91734_1974_1_185 :
    Nat :=
  ec91734_1974_1_1 ec91734_1974_1_182

@[reducible] noncomputable def ec91734_1974_1_187 :
    Nat :=
  ec91734_1974_1_0 ec91734_1974_1_184

@[reducible] noncomputable def ec91734_1974_1_188 :
    Nat :=
  Nat.add ec91734_1974_1_142 ec91734_1974_1_143

@[reducible] noncomputable def ec91734_1974_1_189 :
    Nat :=
  Nat.add ec91734_1974_1_148 ec91734_1974_1_147

@[reducible] noncomputable def ec91734_1974_1_191 :
    Nat :=
  Nat.add ec91734_1974_1_140 ec91734_1974_1_162

@[reducible] noncomputable def ec91734_1974_1_192 :
    Nat :=
  ec91734_1974_1_0 ec91734_1974_1_191

@[reducible] noncomputable def ec91734_1974_1_193 :
    Nat :=
  Nat.add ec91734_1974_1_179 ec91734_1974_1_118

@[reducible] noncomputable def ec91734_1974_1_194 :
    Nat :=
  ec91734_1974_1_1 ec91734_1974_1_193

@[reducible] noncomputable def ec91734_1974_1_195 :
    Nat :=
  Nat.add ec91734_1974_1_129 ec91734_1974_1_176

@[reducible] noncomputable def ec91734_1974_1_196 :
    Nat :=
  ec91734_1974_1_0 ec91734_1974_1_195

@[reducible] noncomputable def ec91734_1974_1_198 :
    Nat :=
  Nat.add ec91734_1974_1_132 ec91734_1974_1_188

@[reducible] noncomputable def ec91734_1974_1_199 :
    Nat :=
  ec91734_1974_1_0 ec91734_1974_1_198

@[reducible] noncomputable def ec91734_1974_1_200 :
    Nat :=
  Nat.add ec91734_1974_1_158 ec91734_1974_1_168

@[reducible] noncomputable def ec91734_1974_1_201 :
    Nat :=
  Nat.add ec91734_1974_1_155 ec91734_1974_1_178

@[reducible] noncomputable def ec91734_1974_1_202 :
    Nat :=
  Nat.add ec91734_1974_1_144 ec91734_1974_1_189

@[reducible] noncomputable def ec91734_1974_1_203 :
    Nat :=
  ec91734_1974_1_0 ec91734_1974_1_202

@[reducible] noncomputable def ec91734_1974_1_204 :
    Nat :=
  Nat.add ec91734_1974_1_196 ec91734_1974_1_102

@[reducible] noncomputable def ec91734_1974_1_206 :
    Nat :=
  Nat.add ec91734_1974_1_173 ec91734_1974_1_180

@[reducible] noncomputable def ec91734_1974_1_207 :
    Nat :=
  Nat.add ec91734_1974_1_175 ec91734_1974_1_187

@[reducible] noncomputable def ec91734_1974_1_208 :
    Nat :=
  Nat.add ec91734_1974_1_192 ec91734_1974_1_163

@[reducible] noncomputable def ec91734_1974_1_209 :
    Nat :=
  Nat.add ec91734_1974_1_159 ec91734_1974_1_194

@[reducible] noncomputable def ec91734_1974_1_211 :
    Nat :=
  Nat.add ec91734_1974_1_199 ec91734_1974_1_165

@[reducible] noncomputable def ec91734_1974_1_212 :
    Nat :=
  Nat.add ec91734_1974_1_185 ec91734_1974_1_201

@[reducible] noncomputable def ec91734_1974_1_216 :
    Nat :=
  Nat.add ec91734_1974_1_171 ec91734_1974_1_211

@[reducible] noncomputable def ec91734_1974_1_217 :
    Nat :=
  Nat.add ec91734_1974_1_204 ec91734_1974_1_200

@[reducible] noncomputable def ec91734_1974_1_219 :
    Nat :=
  Nat.add ec91734_1974_1_203 ec91734_1974_1_206

@[reducible] noncomputable def ec91734_1974_1_224 :
    Nat :=
  Nat.add ec91734_1974_1_209 ec91734_1974_1_212

theorem ec91734_1974_1_225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47607133066172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47607133066172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47607133066172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)

theorem ec91734_1974_1_226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47607133066172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47607133066172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47607133066172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)

theorem ec91734_1974_1_227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_85 (ec91734_1974_1_223 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)

theorem ec91734_1974_1_229 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47607133066172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47607133066172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47607133066172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)

theorem ec91734_1974_1_230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_1974_1_228 P u)

theorem ec91734_1974_1_231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_1974_1_228 P u)

theorem ec91734_1974_1_232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_1974_1_228 P u)

theorem ec91734_1974_1_233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_1974_1_228 P u)

theorem ec91734_1974_1_234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_1974_1_228 P u)

theorem ec91734_1974_1_235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_1974_1_228 P u)

theorem ec91734_1974_1_236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_1974_1_228 P u)

theorem ec91734_1974_1_237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_1974_1_228 P u)

theorem ec91734_1974_1_238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_1974_1_228 P u)

@[reducible] noncomputable def ec91734_1974_1_239 :
    Nat :=
  Nat.add ec91734_1974_1_208 ec91734_1974_1_216

@[reducible] noncomputable def ec91734_1974_1_240 :
    Nat :=
  Nat.add ec91734_1974_1_207 ec91734_1974_1_219

@[reducible] noncomputable def ec91734_1974_1_241 :
    Nat :=
  Nat.add ec91734_1974_1_217 ec91734_1974_1_240

theorem ec91734_1974_1_242 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1974_1_70 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec91734_1974_1_22 ec91734_1974_1_90 (Nat.add ec91734_1974_1_49 ec91734_1974_1_54) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1974_1_70 (nat_lit 0) (ec91734_1974_1_23 ec91734_1974_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec91734_1974_1_109) (ec91734_1974_1_110 ec91734_1974_1_3 ec91734_1974_1_70 ec91734_1974_1_44 ec91734_1974_1_112) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_1974_1_109 ec91734_1974_1_49 ec91734_1974_1_54 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_1974_1_109 ec91734_1974_1_40 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_1974_1_109 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1974_1_29 (nat_lit 0) ec91734_1974_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec91734_1974_1_109) (ec91734_1974_1_111 (nat_lit 1) ec91734_1974_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_1974_1_183) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_1974_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec91734_1974_1_29) ec91734_1974_1_70 ec91734_1974_1_38 ec91734_1974_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_1974_1_109 ec91734_1974_1_29 ec91734_1974_1_36 (nat_lit 1000000) (ec91734_1974_1_110 (nat_lit 1) ec91734_1974_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_1974_1_183)) (ec91734_1974_1_111 ec91734_1974_1_3 ec91734_1974_1_70 ec91734_1974_1_44 ec91734_1974_1_112) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91734_1974_1_70 ec91734_1974_1_29 Bool.false (nat_lit 1000000) (nat_lit 0) ec91734_1974_1_68)))

@[reducible] noncomputable def ec91734_1974_1_243 :
    Nat :=
  Nat.add ec91734_1974_1_224 ec91734_1974_1_239

theorem ec91734_1974_1_244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) ec91734_1974_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_84 ec91734_1974_1_8 (ec91734_1974_1_222 P u) (ec91734_1974_1_227 P u)

theorem ec91734_1974_1_245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_84 (ec91734_1974_1_222 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_84 ec91734_1974_1_8 (ec91734_1974_1_222 P u) (ec91734_1974_1_227 P u)

theorem ec91734_1974_1_246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_82 (ec91734_1974_1_221 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_82 ec91734_1974_1_10 (ec91734_1974_1_221 P u) (ec91734_1974_1_245 P u)

theorem ec91734_1974_1_247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) ec91734_1974_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_82 ec91734_1974_1_10 (ec91734_1974_1_221 P u) (ec91734_1974_1_245 P u)

theorem ec91734_1974_1_248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_80 (ec91734_1974_1_220 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_80 ec91734_1974_1_15 (ec91734_1974_1_220 P u) (ec91734_1974_1_246 P u)

theorem ec91734_1974_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_79 (ec91734_1974_1_218 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_79 (ec91734_1974_1_9 P) (ec91734_1974_1_218 P u) (ec91734_1974_1_248 P u)

theorem ec91734_1974_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_77 (ec91734_1974_1_215 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_77 (ec91734_1974_1_11 P) (ec91734_1974_1_215 P u) (ec91734_1974_1_249 P u)

theorem ec91734_1974_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_73 (ec91734_1974_1_214 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_73 (ec91734_1974_1_64 P) (ec91734_1974_1_214 P u) (ec91734_1974_1_250 P u)

theorem ec91734_1974_1_252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_69 (ec91734_1974_1_213 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_69 (ec91734_1974_1_32 P) (ec91734_1974_1_213 P u) (ec91734_1974_1_251 P u)

theorem ec91734_1974_1_253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1974_1_78 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_66 (ec91734_1974_1_78 P) (ec91734_1974_1_210 P u) (ec91734_1974_1_252 P u)

theorem ec91734_1974_1_254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_66 (ec91734_1974_1_210 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_66 (ec91734_1974_1_78 P) (ec91734_1974_1_210 P u) (ec91734_1974_1_252 P u)

theorem ec91734_1974_1_255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (ec91734_1974_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_66 (ec91734_1974_1_78 P) (ec91734_1974_1_210 P u) (ec91734_1974_1_252 P u)

theorem ec91734_1974_1_256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (ec91734_1974_1_32 P) ec91734_1974_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_78 P) (ec91734_1974_1_32 P)) (Nat.add ec91734_1974_1_131 ec91734_1974_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_230 P u (ec91734_1974_1_78 P) (ec91734_1974_1_32 P) ec91734_1974_1_131 ec91734_1974_1_134 (ec91734_1974_1_255 P u)

theorem ec91734_1974_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_9 P) ec91734_1974_1_15) ec91734_1974_1_188 → @Eq.{1} Real (ec91734_1974_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_9 P) ec91734_1974_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_132 ec91734_1974_1_188) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_231 P u (ec91734_1974_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_9 P) ec91734_1974_1_15) ec91734_1974_1_132 ec91734_1974_1_188 (ec91734_1974_1_253 P u)

theorem ec91734_1974_1_258 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_9 P) ec91734_1974_1_15) (Nat.add ec91734_1974_1_142 ec91734_1974_1_143) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_230 P u (ec91734_1974_1_9 P) ec91734_1974_1_15 ec91734_1974_1_142 ec91734_1974_1_143 (ec91734_1974_1_229 P u ec91734_1974_1_79 (ec91734_1974_1_9 P) (ec91734_1974_1_218 P u) (ec91734_1974_1_248 P u)) (ec91734_1974_1_229 P u ec91734_1974_1_80 ec91734_1974_1_15 (ec91734_1974_1_220 P u) (ec91734_1974_1_246 P u))

theorem ec91734_1974_1_259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1974_1_93 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_59 (ec91734_1974_1_93 P) (ec91734_1974_1_205 P u) (ec91734_1974_1_254 P u)

theorem ec91734_1974_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_59 (ec91734_1974_1_205 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_59 (ec91734_1974_1_93 P) (ec91734_1974_1_205 P u) (ec91734_1974_1_254 P u)

theorem ec91734_1974_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (ec91734_1974_1_93 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_59 (ec91734_1974_1_93 P) (ec91734_1974_1_205 P u) (ec91734_1974_1_254 P u)

theorem ec91734_1974_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (ec91734_1974_1_58 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_57 (ec91734_1974_1_58 P) (ec91734_1974_1_197 P u) (ec91734_1974_1_260 P u)

theorem ec91734_1974_1_263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_57 (ec91734_1974_1_197 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_57 (ec91734_1974_1_58 P) (ec91734_1974_1_197 P u) (ec91734_1974_1_260 P u)

theorem ec91734_1974_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1974_1_58 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_57) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_57 (ec91734_1974_1_58 P) (ec91734_1974_1_197 P u) (ec91734_1974_1_260 P u)

theorem ec91734_1974_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_78 P) (ec91734_1974_1_32 P)) ec91734_1974_1_176 → @Eq.{1} Real (ec91734_1974_1_93 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_78 P) (ec91734_1974_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_129 ec91734_1974_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_231 P u (ec91734_1974_1_93 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_78 P) (ec91734_1974_1_32 P)) ec91734_1974_1_129 ec91734_1974_1_176 (ec91734_1974_1_259 P u)

theorem ec91734_1974_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_1974_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_1974_1_28 ec91734_1974_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_144 ec91734_1974_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_231 P u ec91734_1974_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_1974_1_28 ec91734_1974_1_8) ec91734_1974_1_144 ec91734_1974_1_189 (ec91734_1974_1_225 P u ec91734_1974_1_80 ec91734_1974_1_15 (ec91734_1974_1_220 P u) (ec91734_1974_1_246 P u)) (ec91734_1974_1_230 P u ec91734_1974_1_28 ec91734_1974_1_8 ec91734_1974_1_148 ec91734_1974_1_147 (ec91734_1974_1_233 P u ec91734_1974_1_10 ec91734_1974_1_146 (nat_lit 2) (ec91734_1974_1_247 P u)) (ec91734_1974_1_244 P u))

theorem ec91734_1974_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_144 ec91734_1974_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_266 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec91734_1974_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) ec91734_1974_1_37 ec91734_1974_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_58 P) ec91734_1974_1_37) (Nat.add ec91734_1974_1_127 ec91734_1974_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_230 P u (ec91734_1974_1_58 P) ec91734_1974_1_37 ec91734_1974_1_127 ec91734_1974_1_96 (ec91734_1974_1_262 P u)

theorem ec91734_1974_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (ec91734_1974_1_67 P) ec91734_1974_1_124 → @Eq.{1} Real (ec91734_1974_1_67 P) (ec91734_1974_1_58 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_128 ec91734_1974_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_236 P u (ec91734_1974_1_58 P) (ec91734_1974_1_67 P) ec91734_1974_1_128 ec91734_1974_1_124 (ec91734_1974_1_264 P u)

theorem ec91734_1974_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_53 (ec91734_1974_1_190 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_53 (ec91734_1974_1_67 P) (ec91734_1974_1_190 P u) (ec91734_1974_1_263 P u)

theorem ec91734_1974_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (ec91734_1974_1_67 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_53 (ec91734_1974_1_67 P) (ec91734_1974_1_190 P u) (ec91734_1974_1_263 P u)

theorem ec91734_1974_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1974_1_67 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_53 (ec91734_1974_1_67 P) (ec91734_1974_1_190 P u) (ec91734_1974_1_263 P u)

theorem ec91734_1974_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 12799)) ec91734_1974_1_202) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_202 Bool.false (nat_lit 12799) (ec91734_1974_1_267 P u)

theorem ec91734_1974_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (ec91734_1974_1_11 P) ec91734_1974_1_139 → @LE.le.{0} Real Real.instLE (ec91734_1974_1_67 P) (ec91734_1974_1_11 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_123 ec91734_1974_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_237 P u (ec91734_1974_1_67 P) (ec91734_1974_1_11 P) ec91734_1974_1_123 ec91734_1974_1_139 (ec91734_1974_1_272 P u)

theorem ec91734_1974_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (ec91734_1974_1_20 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_52 (ec91734_1974_1_20 P) (ec91734_1974_1_186 P u) (ec91734_1974_1_270 P u)

theorem ec91734_1974_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1974_1_20 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_52 (ec91734_1974_1_20 P) (ec91734_1974_1_186 P u) (ec91734_1974_1_270 P u)

theorem ec91734_1974_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_52 (ec91734_1974_1_186 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_52 (ec91734_1974_1_20 P) (ec91734_1974_1_186 P u) (ec91734_1974_1_270 P u)

theorem ec91734_1974_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_206 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_203 ec91734_1974_1_206) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_203 ec91734_1974_1_206 Bool.false Bool.false (ec91734_1974_1_273 P u)

theorem ec91734_1974_1_279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec91734_1974_1_20 P))) (Nat.mul (nat_lit 280) ec91734_1974_1_122) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_232 P u (ec91734_1974_1_20 P) ec91734_1974_1_122 (nat_lit 280) (ec91734_1974_1_276 P u)

theorem ec91734_1974_1_280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) ec91734_1974_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_50 ec91734_1974_1_13 (ec91734_1974_1_167 P u) (ec91734_1974_1_277 P u)

theorem ec91734_1974_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_50 (ec91734_1974_1_167 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_50 ec91734_1974_1_13 (ec91734_1974_1_167 P u) (ec91734_1974_1_277 P u)

theorem ec91734_1974_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_1974_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_50) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_50 ec91734_1974_1_13 (ec91734_1974_1_167 P u) (ec91734_1974_1_277 P u)

theorem ec91734_1974_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (ec91734_1974_1_64 P) ec91734_1974_1_136 → @Eq.{1} Real (ec91734_1974_1_64 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec91734_1974_1_20 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_126 ec91734_1974_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_236 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec91734_1974_1_20 P)) (ec91734_1974_1_64 P) ec91734_1974_1_126 ec91734_1974_1_136 (ec91734_1974_1_279 P u)

theorem ec91734_1974_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_1974_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_46 ec91734_1974_1_12 (ec91734_1974_1_160 P u) (ec91734_1974_1_281 P u)

theorem ec91734_1974_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) ec91734_1974_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_46 ec91734_1974_1_12 (ec91734_1974_1_160 P u) (ec91734_1974_1_281 P u)

theorem ec91734_1974_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_46 (ec91734_1974_1_160 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_46 ec91734_1974_1_12 (ec91734_1974_1_160 P u) (ec91734_1974_1_281 P u)

theorem ec91734_1974_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1974_1_2 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_43 (ec91734_1974_1_2 u) (ec91734_1974_1_153 P) (ec91734_1974_1_286 P u)

theorem ec91734_1974_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_43 (ec91734_1974_1_153 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_43 (ec91734_1974_1_2 u) (ec91734_1974_1_153 P) (ec91734_1974_1_286 P u)

theorem ec91734_1974_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (ec91734_1974_1_2 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_43 (ec91734_1974_1_2 u) (ec91734_1974_1_153 P) (ec91734_1974_1_286 P u)

theorem ec91734_1974_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) ec91734_1974_1_72 ec91734_1974_1_95 → @Eq.{1} Real ec91734_1974_1_72 ec91734_1974_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_117 ec91734_1974_1_95) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_236 P u ec91734_1974_1_12 ec91734_1974_1_72 ec91734_1974_1_117 ec91734_1974_1_95 (ec91734_1974_1_284 P u)

theorem ec91734_1974_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_1974_1_32 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1974_1_11 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_133 ec91734_1974_1_138) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_231 P u (ec91734_1974_1_32 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1974_1_11 P)) ec91734_1974_1_133 ec91734_1974_1_138 (ec91734_1974_1_225 P u ec91734_1974_1_69 (ec91734_1974_1_32 P) (ec91734_1974_1_213 P u) (ec91734_1974_1_251 P u)) (ec91734_1974_1_225 P u ec91734_1974_1_77 (ec91734_1974_1_11 P) (ec91734_1974_1_215 P u) (ec91734_1974_1_249 P u))

theorem ec91734_1974_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_133 ec91734_1974_1_138) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_291 P u (ec91734_1974_1_14 P).1

theorem ec91734_1974_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_1974_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_33 ec91734_1974_1_61 (ec91734_1974_1_125 P) (ec91734_1974_1_288 P u)

theorem ec91734_1974_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) ec91734_1974_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_33 ec91734_1974_1_61 (ec91734_1974_1_125 P) (ec91734_1974_1_288 P u)

theorem ec91734_1974_1_295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_33 (ec91734_1974_1_125 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_33 ec91734_1974_1_61 (ec91734_1974_1_125 P) (ec91734_1974_1_288 P u)

theorem ec91734_1974_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (ec91734_1974_1_93 P) ec91734_1974_1_130 → @LE.le.{0} Real Real.instLE (ec91734_1974_1_2 u) (ec91734_1974_1_93 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_116 ec91734_1974_1_130) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_237 P u (ec91734_1974_1_2 u) (ec91734_1974_1_93 P) ec91734_1974_1_116 ec91734_1974_1_130 (ec91734_1974_1_287 P u)

theorem ec91734_1974_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 12799)) ec91734_1974_1_184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_184 Bool.false (nat_lit 12799) (ec91734_1974_1_292 P u)

theorem ec91734_1974_1_298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (ec91734_1974_1_35 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_18 (ec91734_1974_1_35 P) ec91734_1974_1_98 (ec91734_1974_1_295 P u)

theorem ec91734_1974_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_1974_1_35 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_18) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_18 (ec91734_1974_1_35 P) ec91734_1974_1_98 (ec91734_1974_1_295 P u)

theorem ec91734_1974_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_18 ec91734_1974_1_98 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_18 (ec91734_1974_1_35 P) ec91734_1974_1_98 (ec91734_1974_1_295 P u)

theorem ec91734_1974_1_301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_1974_1_61) (Nat.mul (nat_lit 100) ec91734_1974_1_103) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_233 P u ec91734_1974_1_61 ec91734_1974_1_103 (nat_lit 100) (ec91734_1974_1_294 P u)

theorem ec91734_1974_1_302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_1974_1_61)) (Nat.mul (nat_lit 594) ec91734_1974_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_232 P u ec91734_1974_1_61 ec91734_1974_1_104 (nat_lit 594) (ec91734_1974_1_293 P u)

theorem ec91734_1974_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) ec91734_1974_1_10 ec91734_1974_1_146 → @Eq.{1} Real ec91734_1974_1_10 ec91734_1974_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_104 ec91734_1974_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_236 P u ec91734_1974_1_61 ec91734_1974_1_10 ec91734_1974_1_104 ec91734_1974_1_146 (ec91734_1974_1_293 P u)

theorem ec91734_1974_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_1974_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_1974_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_152 ec91734_1974_1_119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_236 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_1974_1_8) ec91734_1974_1_13 ec91734_1974_1_152 ec91734_1974_1_119 (ec91734_1974_1_232 P u ec91734_1974_1_8 ec91734_1974_1_149 (nat_lit 6) (ec91734_1974_1_225 P u ec91734_1974_1_84 ec91734_1974_1_8 (ec91734_1974_1_222 P u) (ec91734_1974_1_227 P u))) (ec91734_1974_1_280 P u)

theorem ec91734_1974_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_152 ec91734_1974_1_119) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_304 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec91734_1974_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_1974_1_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 ec91734_1974_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u ec91734_1974_1_6 ec91734_1974_1_72 ec91734_1974_1_47 (ec91734_1974_1_300 P u)

theorem ec91734_1974_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u) ec91734_1974_1_6 ec91734_1974_1_47 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_226 P u ec91734_1974_1_6 ec91734_1974_1_72 ec91734_1974_1_47 (ec91734_1974_1_300 P u)

theorem ec91734_1974_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) ec91734_1974_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 ec91734_1974_1_6) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u ec91734_1974_1_6 ec91734_1974_1_72 ec91734_1974_1_47 (ec91734_1974_1_300 P u)

theorem ec91734_1974_1_309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (ec91734_1974_1_20 P) ec91734_1974_1_121 → @LE.le.{0} Real Real.instLE (ec91734_1974_1_35 P) (ec91734_1974_1_20 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_100 ec91734_1974_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_237 P u (ec91734_1974_1_35 P) (ec91734_1974_1_20 P) ec91734_1974_1_100 ec91734_1974_1_121 (ec91734_1974_1_299 P u)

theorem ec91734_1974_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_1974_1_8) ec91734_1974_1_151 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_1974_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_1974_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_113 ec91734_1974_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_237 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_1974_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_1974_1_8) ec91734_1974_1_113 ec91734_1974_1_151 (ec91734_1974_1_302 P u)

theorem ec91734_1974_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 234881023999)) ec91734_1974_1_182) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_182 Bool.false (nat_lit 234881023999) (ec91734_1974_1_305 P u)

theorem ec91734_1974_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) ec91734_1974_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_1974_1_85 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_229 P u (nat_lit 1) ec91734_1974_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47607133066172)) (ec91734_1974_1_307 P u)

theorem ec91734_1974_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47607133066172) ec91734_1974_1_85 (ec91734_1974_1_223 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_1974_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_1974_1_85 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_225 P u (nat_lit 1) ec91734_1974_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47607133066172)) (ec91734_1974_1_307 P u)

theorem ec91734_1974_1_314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (ec91734_1974_1_35 P) ec91734_1974_1_101 → @LE.le.{0} Real Real.instLE ec91734_1974_1_72 (ec91734_1974_1_35 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_99 ec91734_1974_1_101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_237 P u ec91734_1974_1_72 (ec91734_1974_1_35 P) ec91734_1974_1_99 ec91734_1974_1_101 (ec91734_1974_1_306 P u)

theorem ec91734_1974_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_1974_1_27 ec91734_1974_1_13)) (Nat.add ec91734_1974_1_150 ec91734_1974_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_1974_1_228 P u) ec91734_1974_1_27 ec91734_1974_1_13 ec91734_1974_1_150 ec91734_1974_1_120 (ec91734_1974_1_232 P u ec91734_1974_1_10 ec91734_1974_1_145 (nat_lit 6) (ec91734_1974_1_225 P u ec91734_1974_1_82 ec91734_1974_1_10 (ec91734_1974_1_221 P u) (ec91734_1974_1_245 P u))) (ec91734_1974_1_282 P u)

theorem ec91734_1974_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_1974_1_29)) (Nat.mul (nat_lit 69) ec91734_1974_1_92) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_232 P u ec91734_1974_1_29 ec91734_1974_1_92 (nat_lit 69) (ec91734_1974_1_313 P u)

theorem ec91734_1974_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_1974_1_29) (Nat.mul (nat_lit 1048576) ec91734_1974_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_233 P u ec91734_1974_1_29 ec91734_1974_1_91 (nat_lit 1048576) (ec91734_1974_1_312 P u)

theorem ec91734_1974_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_201 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_185 ec91734_1974_1_201) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_185 ec91734_1974_1_201 Bool.false Bool.false (ec91734_1974_1_311 P u)

theorem ec91734_1974_1_319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_78 P) (ec91734_1974_1_32 P)) (Nat.add ec91734_1974_1_131 ec91734_1974_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_256 P u (ec91734_1974_1_229 P u ec91734_1974_1_69 (ec91734_1974_1_32 P) (ec91734_1974_1_213 P u) (ec91734_1974_1_251 P u))

theorem ec91734_1974_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) ec91734_1974_1_12 ec91734_1974_1_118 → @Eq.{1} Real ec91734_1974_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_1974_1_27 ec91734_1974_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_179 ec91734_1974_1_118) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_236 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_1974_1_27 ec91734_1974_1_13) ec91734_1974_1_12 ec91734_1974_1_179 ec91734_1974_1_118 (ec91734_1974_1_315 P u)

theorem ec91734_1974_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1974_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add (nat_lit 0) ec91734_1974_1_91) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_234 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1974_1_29 (nat_lit 0) ec91734_1974_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_1974_1_228 P u)) (ec91734_1974_1_312 P u)

theorem ec91734_1974_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add (nat_lit 0) ec91734_1974_1_91) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_321 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec91734_1974_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_1974_1_61) ec91734_1974_1_114 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_1974_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_1974_1_61) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_94 ec91734_1974_1_114) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_234 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_1974_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_1974_1_61) ec91734_1974_1_94 ec91734_1974_1_114 (ec91734_1974_1_316 P u)

theorem ec91734_1974_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_1974_1_67 P) (ec91734_1974_1_11 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_123 ec91734_1974_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_274 P u (ec91734_1974_1_229 P u ec91734_1974_1_77 (ec91734_1974_1_11 P) (ec91734_1974_1_215 P u) (ec91734_1974_1_249 P u))

theorem ec91734_1974_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_123 ec91734_1974_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_324 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_1974_1_60 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.digit_lower_bound P) (ec91734_1974_1_63 P))

theorem ec91734_1974_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_1974_1_10 ec91734_1974_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_104 ec91734_1974_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_303 P u (ec91734_1974_1_247 P u)

theorem ec91734_1974_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_104 ec91734_1974_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_326 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec91734_1974_1_328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 3215274765042)) ec91734_1974_1_97) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_97 Bool.true (nat_lit 3215274765042) (ec91734_1974_1_322 P u)

theorem ec91734_1974_1_329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_1974_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_1974_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_113 ec91734_1974_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_310 P u (ec91734_1974_1_233 P u ec91734_1974_1_8 ec91734_1974_1_147 (nat_lit 256) (ec91734_1974_1_244 P u))

theorem ec91734_1974_1_330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_113 ec91734_1974_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_329 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec91734_1974_1_331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 12799)) ec91734_1974_1_174) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_174 Bool.false (nat_lit 12799) (ec91734_1974_1_325 P u)

theorem ec91734_1974_1_332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 1409286118399)) ec91734_1974_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_170 Bool.false (nat_lit 1409286118399) (ec91734_1974_1_327 P u)

theorem ec91734_1974_1_333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 5505023949)) ec91734_1974_1_177) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_177 Bool.false (nat_lit 5505023949) (ec91734_1974_1_330 P u)

theorem ec91734_1974_1_334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_1974_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_9 P) ec91734_1974_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_132 ec91734_1974_1_188) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_257 P u (ec91734_1974_1_258 P u)

theorem ec91734_1974_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_132 ec91734_1974_1_188) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_334 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec91734_1974_1_75 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 20) (nat_lit 1) (ec91734_1974_1_71 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec91734_1974_1_135 P))

theorem ec91734_1974_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_1974_1_9 P) (ec91734_1974_1_2 u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_141 ec91734_1974_1_115) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_234 P u (ec91734_1974_1_9 P) (ec91734_1974_1_2 u) ec91734_1974_1_141 ec91734_1974_1_115 (ec91734_1974_1_225 P u ec91734_1974_1_79 (ec91734_1974_1_9 P) (ec91734_1974_1_218 P u) (ec91734_1974_1_248 P u)) (ec91734_1974_1_289 P u)

theorem ec91734_1974_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_173 ec91734_1974_1_180) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_173 ec91734_1974_1_180 Bool.false Bool.false (ec91734_1974_1_332 P u)

theorem ec91734_1974_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 12799)) ec91734_1974_1_198) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_198 Bool.false (nat_lit 12799) (ec91734_1974_1_335 P u)

theorem ec91734_1974_1_339 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_1974_1_64 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 280) (ec91734_1974_1_20 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_126 ec91734_1974_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_283 P u (ec91734_1974_1_229 P u ec91734_1974_1_73 (ec91734_1974_1_64 P) (ec91734_1974_1_214 P u) (ec91734_1974_1_250 P u))

theorem ec91734_1974_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_126 ec91734_1974_1_136) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_339 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91734_1974_1_7 P) ec91734_1974_1_17 (@Eq.refl.{1} Bool Bool.true)).2.2.1

theorem ec91734_1974_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_199 ec91734_1974_1_165) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_199 ec91734_1974_1_165 Bool.false Bool.false (ec91734_1974_1_338 P u)

theorem ec91734_1974_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 838860799)) ec91734_1974_1_172) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_172 Bool.false (nat_lit 838860799) (ec91734_1974_1_340 P u)

theorem ec91734_1974_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_175 ec91734_1974_1_187) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_175 ec91734_1974_1_187 Bool.false Bool.false (ec91734_1974_1_342 P u)

theorem ec91734_1974_1_344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_1974_1_67 P) (ec91734_1974_1_58 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_128 ec91734_1974_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_269 P u (ec91734_1974_1_271 P u)

theorem ec91734_1974_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_128 ec91734_1974_1_124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_344 P u (ec91734_1974_1_62 P).2

theorem ec91734_1974_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 12799)) ec91734_1974_1_166) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_166 Bool.false (nat_lit 12799) (ec91734_1974_1_345 P u)

theorem ec91734_1974_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_1974_1_2 u) (ec91734_1974_1_93 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_116 ec91734_1974_1_130) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_296 P u (ec91734_1974_1_261 P u)

theorem ec91734_1974_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_1974_1_93 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_78 P) (ec91734_1974_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_129 ec91734_1974_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_265 P u (ec91734_1974_1_319 P u)

theorem ec91734_1974_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_1974_1_35 P) (ec91734_1974_1_20 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_100 ec91734_1974_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_309 P u (ec91734_1974_1_275 P u)

theorem ec91734_1974_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_1974_1_228 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_58 P) ec91734_1974_1_37) (Nat.add ec91734_1974_1_127 ec91734_1974_1_96) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_268 P u (ec91734_1974_1_317 P u)

theorem ec91734_1974_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_100 ec91734_1974_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_349 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_1974_1_16 P) (ec91734_1974_1_7 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_1974_1_70 (ec91734_1974_1_16 P) ec91734_1974_1_242 (ec91734_1974_1_74 P)))

theorem ec91734_1974_1_352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_129 ec91734_1974_1_176) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_348 P u ((ec91734_1974_1_83 P).2.2.2.2.2.2.2.2.2.2.1 ((ec91734_1974_1_83 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 84) ec91734_1974_1_21 (ec91734_1974_1_87 P) (Nat.add ec91734_1974_1_51 ec91734_1974_1_56) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_1974_1_75 P) (nat_lit 0) (ec91734_1974_1_25 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_1974_1_105 P)) (ec91734_1974_1_106 P (nat_lit 1) (ec91734_1974_1_75 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec91734_1974_1_181 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_1974_1_105 P) ec91734_1974_1_51 ec91734_1974_1_56 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_1974_1_105 P) ec91734_1974_1_48 Bool.true (nat_lit 19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_1974_1_105 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (nat_lit 0) ec91734_1974_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_1974_1_105 P)) (ec91734_1974_1_108 P ec91734_1974_1_5 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91734_1974_1_81 P) (ec91734_1974_1_107 P)) (ec91734_1974_1_135 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_1974_1_105 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (ec91734_1974_1_75 P) ec91734_1974_1_45 ec91734_1974_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_1974_1_105 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec91734_1974_1_39 (nat_lit 20) (ec91734_1974_1_106 P ec91734_1974_1_5 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91734_1974_1_81 P) (ec91734_1974_1_107 P))) (ec91734_1974_1_108 P (nat_lit 1) (ec91734_1974_1_75 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec91734_1974_1_181 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_1974_1_75 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) Bool.false (nat_lit 20) (nat_lit 0) (ec91734_1974_1_71 P))))) ((ec91734_1974_1_14 P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_1974_1_60 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91734_1974_1_63 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.digit_lower_bound P)))))

theorem ec91734_1974_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 234881023999)) ec91734_1974_1_161) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_161 Bool.false (nat_lit 234881023999) (ec91734_1974_1_351 P u)

theorem ec91734_1974_1_354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 12799)) ec91734_1974_1_195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_195 Bool.false (nat_lit 12799) (ec91734_1974_1_352 P u)

theorem ec91734_1974_1_355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_1974_1_72 ec91734_1974_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_117 ec91734_1974_1_95) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_290 P u (ec91734_1974_1_308 P u)

theorem ec91734_1974_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_117 ec91734_1974_1_95) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_355 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec91734_1974_1_70 Bool.false (nat_lit 1000000) (nat_lit 1) ec91734_1974_1_68)

theorem ec91734_1974_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 234881023999)) ec91734_1974_1_157) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_157 Bool.false (nat_lit 234881023999) (ec91734_1974_1_356 P u)

theorem ec91734_1974_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_102 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_196 ec91734_1974_1_102) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_196 ec91734_1974_1_102 Bool.false Bool.true (ec91734_1974_1_354 P u)

theorem ec91734_1974_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_1974_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_1974_1_27 ec91734_1974_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_179 ec91734_1974_1_118) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_320 P u (ec91734_1974_1_285 P u)

theorem ec91734_1974_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_179 ec91734_1974_1_118) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_359 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec91734_1974_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_194 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_159 ec91734_1974_1_194) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_159 ec91734_1974_1_194 Bool.false Bool.false (ec91734_1974_1_357 P u)

theorem ec91734_1974_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 234881023999)) ec91734_1974_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_193 Bool.false (nat_lit 234881023999) (ec91734_1974_1_360 P u)

theorem ec91734_1974_1_363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE ec91734_1974_1_72 (ec91734_1974_1_35 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_99 ec91734_1974_1_101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_314 P u (ec91734_1974_1_298 P u)

theorem ec91734_1974_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_99 ec91734_1974_1_101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_363 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec91734_1974_1_70 (ec91734_1974_1_16 P) (ec91734_1974_1_74 P) ec91734_1974_1_242)

theorem ec91734_1974_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_1974_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_1974_1_61) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_94 ec91734_1974_1_114) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_323 P u (ec91734_1974_1_301 P u)

theorem ec91734_1974_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_94 ec91734_1974_1_114) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_365 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec91734_1974_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 234881023999)) ec91734_1974_1_154) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_154 Bool.false (nat_lit 234881023999) (ec91734_1974_1_364 P u)

theorem ec91734_1974_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 46792703446)) ec91734_1974_1_156) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_156 Bool.true (nat_lit 46792703446) (ec91734_1974_1_366 P u)

theorem ec91734_1974_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_178 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_155 ec91734_1974_1_178) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_155 ec91734_1974_1_178 Bool.false Bool.false (ec91734_1974_1_367 P u)

theorem ec91734_1974_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_158 ec91734_1974_1_168) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_158 ec91734_1974_1_168 Bool.true Bool.false (ec91734_1974_1_368 P u)

theorem ec91734_1974_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_1974_1_64 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_58 P) ec91734_1974_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_140 ec91734_1974_1_162) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_234 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_1974_1_64 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_1974_1_58 P) ec91734_1974_1_37) ec91734_1974_1_140 ec91734_1974_1_162 (ec91734_1974_1_232 P u (ec91734_1974_1_64 P) ec91734_1974_1_137 (nat_lit 65536) (ec91734_1974_1_225 P u ec91734_1974_1_73 (ec91734_1974_1_64 P) (ec91734_1974_1_214 P u) (ec91734_1974_1_250 P u))) (ec91734_1974_1_350 P u)

theorem ec91734_1974_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_140 ec91734_1974_1_162) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_371 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_1974_1_58 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91734_1974_1_7 P) ec91734_1974_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 140))).1)

theorem ec91734_1974_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_175 ec91734_1974_1_187) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_343 P u (ec91734_1974_1_297 P u)

theorem ec91734_1974_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ (nat_lit 12799)) ec91734_1974_1_191) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u ec91734_1974_1_191 Bool.true (nat_lit 12799) (ec91734_1974_1_372 P u)

theorem ec91734_1974_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_219 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_207 ec91734_1974_1_219) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_207 ec91734_1974_1_219 Bool.false Bool.false (ec91734_1974_1_373 P u)

theorem ec91734_1974_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_163 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_192 ec91734_1974_1_163) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_192 ec91734_1974_1_163 Bool.true Bool.false (ec91734_1974_1_374 P u)

theorem ec91734_1974_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_173 ec91734_1974_1_180) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_337 P u (ec91734_1974_1_333 P u)

theorem ec91734_1974_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_196 ec91734_1974_1_102) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_358 P u (ec91734_1974_1_328 P u)

theorem ec91734_1974_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_200 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_204 ec91734_1974_1_200) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_204 ec91734_1974_1_200 Bool.true Bool.true (ec91734_1974_1_378 P u)

theorem ec91734_1974_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_203 ec91734_1974_1_206) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_278 P u (ec91734_1974_1_377 P u)

theorem ec91734_1974_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_155 ec91734_1974_1_178) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_369 P u (ec91734_1974_1_331 P u)

theorem ec91734_1974_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_158 ec91734_1974_1_168) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_370 P u (ec91734_1974_1_346 P u)

theorem ec91734_1974_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_159 ec91734_1974_1_194) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_361 P u (ec91734_1974_1_362 P u)

theorem ec91734_1974_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_209 ec91734_1974_1_212) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_209 ec91734_1974_1_212 Bool.false Bool.false (ec91734_1974_1_383 P u)

theorem ec91734_1974_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_192 ec91734_1974_1_163) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_376 P u (ec91734_1974_1_353 P u)

theorem ec91734_1974_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_216 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_208 ec91734_1974_1_216) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_208 ec91734_1974_1_216 Bool.true Bool.true (ec91734_1974_1_385 P u)

theorem ec91734_1974_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_185 ec91734_1974_1_201) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_318 P u (ec91734_1974_1_381 P u)

theorem ec91734_1974_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_207 ec91734_1974_1_219) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_375 P u (ec91734_1974_1_380 P u)

theorem ec91734_1974_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_204 ec91734_1974_1_200) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_379 P u (ec91734_1974_1_382 P u)

theorem ec91734_1974_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_240 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_217 ec91734_1974_1_240) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_217 ec91734_1974_1_240 Bool.true Bool.false (ec91734_1974_1_389 P u)

theorem ec91734_1974_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_209 ec91734_1974_1_212) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_384 P u (ec91734_1974_1_387 P u)

theorem ec91734_1974_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_239 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_224 ec91734_1974_1_239) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_224 ec91734_1974_1_239 Bool.false Bool.true (ec91734_1974_1_391 P u)

theorem ec91734_1974_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_217 ec91734_1974_1_240) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_390 P u (ec91734_1974_1_388 P u)

theorem ec91734_1974_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) ec91734_1974_1_243 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.add ec91734_1974_1_241 ec91734_1974_1_243) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_235 P u ec91734_1974_1_241 ec91734_1974_1_243 Bool.true Bool.true (ec91734_1974_1_393 P u)

theorem ec91734_1974_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_1974_1_228 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_1974_1_238 P u

theorem ec91734_1974_1_396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), Not (@LE.le.{0} Real Real.instLE u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) u :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : Not (@LE.le.{0} Real Real.instLE u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) h

theorem ec91734_2081_1_6 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

theorem ec91734_2081_1_9 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2081_1_6 P).2

@[reducible] noncomputable def ec91734_2081_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_22

@[reducible] noncomputable def ec91734_2081_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_22

@[reducible] noncomputable def ec91734_2081_1_27 :
    Nat :=
  ec91734_2081_1_24 (nat_lit 1)

@[reducible] noncomputable def ec91734_2081_1_30 :
    Nat :=
  ec91734_2081_1_26 (nat_lit 1)

@[reducible] noncomputable def ec91734_2081_1_34 :
    Nat :=
  ec91734_2081_1_24 ec91734_2081_1_4

@[reducible] noncomputable def ec91734_2081_1_35 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec91734_2081_1_30

@[reducible] noncomputable def ec91734_2081_1_36 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2081_1_27

@[reducible] noncomputable def ec91734_2081_1_41 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec91734_2081_1_36

@[reducible] noncomputable def ec91734_2081_1_50 :
    Nat :=
  Nat.add ec91734_2081_1_35 ec91734_2081_1_34

theorem ec91734_2081_1_64 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec91734_2081_1_54) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec91734_2081_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

theorem ec91734_2081_1_68 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2081_1_65 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2081_1_65 P))) (ec91734_2081_1_65 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2081_1_65 P)

theorem ec91734_2081_1_72 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2081_1_65 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2081_1_68 P).1

theorem ec91734_2081_1_82 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2081_1_76 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2081_1_76 P))) (ec91734_2081_1_76 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2081_1_76 P)

theorem ec91734_2081_1_86 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2081_1_81 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2081_1_81 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91734_2081_1_81 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91734_2081_1_81 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2081_1_81 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2081_1_81 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91734_2081_1_81 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91734_2081_1_81 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2081_1_81 P) → @LE.le.{0} Real Real.instLE (ec91734_2081_1_81 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2081_1_81 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2081_1_81 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec91734_2081_1_97 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90

theorem ec91734_2081_1_98 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90

theorem ec91734_2081_1_99 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90 ec91734_2081_1_22 ec91734_2081_1_90 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90

@[reducible] noncomputable def ec91734_2081_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102

@[reducible] noncomputable def ec91734_2081_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102

@[reducible] noncomputable def ec91734_2081_1_105 :
    Nat :=
  ec91734_2081_1_103 (nat_lit 1)

@[reducible] noncomputable def ec91734_2081_1_106 :
    Nat :=
  ec91734_2081_1_104 (nat_lit 1)

@[reducible] noncomputable def ec91734_2081_1_107 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_8

@[reducible] noncomputable def ec91734_2081_1_108 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91734_2081_1_105

@[reducible] noncomputable def ec91734_2081_1_109 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_8

@[reducible] noncomputable def ec91734_2081_1_110 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_2081_1_106

@[reducible] noncomputable def ec91734_2081_1_111 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2081_1_105

@[reducible] noncomputable def ec91734_2081_1_112 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_20

@[reducible] noncomputable def ec91734_2081_1_113 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2081_1_107

@[reducible] noncomputable def ec91734_2081_1_114 :
    Nat :=
  Nat.mul (nat_lit 594) ec91734_2081_1_109

@[reducible] noncomputable def ec91734_2081_1_115 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_20

@[reducible] noncomputable def ec91734_2081_1_116 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 169602035168186367)) ec91734_2081_1_111

@[reducible] noncomputable def ec91734_2081_1_117 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_28

@[reducible] noncomputable def ec91734_2081_1_118 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_28

@[reducible] noncomputable def ec91734_2081_1_119 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_33

@[reducible] noncomputable def ec91734_2081_1_120 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_33

@[reducible] noncomputable def ec91734_2081_1_121 :
    Nat :=
  Nat.mul (nat_lit 3) ec91734_2081_1_119

@[reducible] noncomputable def ec91734_2081_1_122 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_40

@[reducible] noncomputable def ec91734_2081_1_123 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_40

@[reducible] noncomputable def ec91734_2081_1_124 :
    Nat :=
  Nat.mul (nat_lit 10000) ec91734_2081_1_120

@[reducible] noncomputable def ec91734_2081_1_125 :
    Nat :=
  Nat.mul (nat_lit 387) ec91734_2081_1_119

@[reducible] noncomputable def ec91734_2081_1_126 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_42

@[reducible] noncomputable def ec91734_2081_1_127 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_42

@[reducible] noncomputable def ec91734_2081_1_128 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_2081_1_122

@[reducible] noncomputable def ec91734_2081_1_129 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_43

@[reducible] noncomputable def ec91734_2081_1_130 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_43

@[reducible] noncomputable def ec91734_2081_1_131 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_44

@[reducible] noncomputable def ec91734_2081_1_132 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_44

@[reducible] noncomputable def ec91734_2081_1_133 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_45

@[reducible] noncomputable def ec91734_2081_1_134 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_45

@[reducible] noncomputable def ec91734_2081_1_135 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_2081_1_134

@[reducible] noncomputable def ec91734_2081_1_136 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_53

@[reducible] noncomputable def ec91734_2081_1_137 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_53

@[reducible] noncomputable def ec91734_2081_1_138 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_2081_1_133

@[reducible] noncomputable def ec91734_2081_1_139 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_58

@[reducible] noncomputable def ec91734_2081_1_140 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_58

@[reducible] noncomputable def ec91734_2081_1_141 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91734_2081_1_136

@[reducible] noncomputable def ec91734_2081_1_142 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_61

@[reducible] noncomputable def ec91734_2081_1_143 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_61

@[reducible] noncomputable def ec91734_2081_1_144 :
    Nat :=
  Nat.mul (nat_lit 300) ec91734_2081_1_140

@[reducible] noncomputable def ec91734_2081_1_146 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_63

@[reducible] noncomputable def ec91734_2081_1_147 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_63

@[reducible] noncomputable def ec91734_2081_1_148 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_69

@[reducible] noncomputable def ec91734_2081_1_149 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_69

@[reducible] noncomputable def ec91734_2081_1_150 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_77

@[reducible] noncomputable def ec91734_2081_1_151 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91734_2081_1_148

@[reducible] noncomputable def ec91734_2081_1_152 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_77

@[reducible] noncomputable def ec91734_2081_1_153 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_83

@[reducible] noncomputable def ec91734_2081_1_154 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_83

@[reducible] noncomputable def ec91734_2081_1_155 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_85

@[reducible] noncomputable def ec91734_2081_1_156 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_85

@[reducible] noncomputable def ec91734_2081_1_157 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_88

@[reducible] noncomputable def ec91734_2081_1_158 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_88

@[reducible] noncomputable def ec91734_2081_1_159 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_89

@[reducible] noncomputable def ec91734_2081_1_160 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_89

@[reducible] noncomputable def ec91734_2081_1_161 :
    Nat :=
  Nat.mul (nat_lit 4) ec91734_2081_1_158

@[reducible] noncomputable def ec91734_2081_1_163 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_92

@[reducible] noncomputable def ec91734_2081_1_164 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_92

@[reducible] noncomputable def ec91734_2081_1_165 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_94

@[reducible] noncomputable def ec91734_2081_1_166 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_94

@[reducible] noncomputable def ec91734_2081_1_167 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_95

@[reducible] noncomputable def ec91734_2081_1_168 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_95

@[reducible] noncomputable def ec91734_2081_1_169 :
    Nat :=
  ec91734_2081_1_104 ec91734_2081_1_96

@[reducible] noncomputable def ec91734_2081_1_170 :
    Nat :=
  ec91734_2081_1_103 ec91734_2081_1_96

@[reducible] noncomputable def ec91734_2081_1_172 :
    Nat :=
  Nat.add ec91734_2081_1_110 ec91734_2081_1_113

@[reducible] noncomputable def ec91734_2081_1_173 :
    Nat :=
  Nat.add ec91734_2081_1_118 ec91734_2081_1_108

@[reducible] noncomputable def ec91734_2081_1_174 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2467574427340799)) ec91734_2081_1_172

@[reducible] noncomputable def ec91734_2081_1_175 :
    Nat :=
  Nat.add ec91734_2081_1_109 ec91734_2081_1_123

@[reducible] noncomputable def ec91734_2081_1_176 :
    Nat :=
  Nat.add ec91734_2081_1_117 ec91734_2081_1_119

@[reducible] noncomputable def ec91734_2081_1_177 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74317535694028799)) ec91734_2081_1_175

@[reducible] noncomputable def ec91734_2081_1_178 :
    Nat :=
  Nat.add ec91734_2081_1_129 ec91734_2081_1_108

@[reducible] noncomputable def ec91734_2081_1_179 :
    Nat :=
  ec91734_2081_1_2 ec91734_2081_1_176

@[reducible] noncomputable def ec91734_2081_1_181 :
    Nat :=
  Nat.add ec91734_2081_1_114 ec91734_2081_1_135

@[reducible] noncomputable def ec91734_2081_1_182 :
    Nat :=
  Nat.add ec91734_2081_1_128 ec91734_2081_1_127

@[reducible] noncomputable def ec91734_2081_1_183 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 290302873804799)) ec91734_2081_1_181

@[reducible] noncomputable def ec91734_2081_1_184 :
    Nat :=
  Nat.add ec91734_2081_1_130 ec91734_2081_1_132

theorem ec91734_2081_1_185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2081_1_81 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2081_1_86 P).1 (ec91734_2081_1_82 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2081_1_71 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91734_2081_1_72 P) (ec91734_2081_1_9 P))

theorem ec91734_2081_1_186 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90 ec91734_2081_1_4 ec91734_2081_1_38 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90 ec91734_2081_1_4 ec91734_2081_1_60 ec91734_2081_1_38 ec91734_2081_1_99

@[reducible] noncomputable def ec91734_2081_1_187 :
    Nat :=
  Nat.add ec91734_2081_1_138 ec91734_2081_1_126

@[reducible] noncomputable def ec91734_2081_1_188 :
    Nat :=
  ec91734_2081_1_1 ec91734_2081_1_187

@[reducible] noncomputable def ec91734_2081_1_189 :
    Nat :=
  Nat.add ec91734_2081_1_124 ec91734_2081_1_146

@[reducible] noncomputable def ec91734_2081_1_190 :
    Nat :=
  ec91734_2081_1_3 ec91734_2081_1_189

@[reducible] noncomputable def ec91734_2081_1_191 :
    Nat :=
  Nat.add ec91734_2081_1_144 ec91734_2081_1_137

@[reducible] noncomputable def ec91734_2081_1_192 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41287519830015)) ec91734_2081_1_191

@[reducible] noncomputable def ec91734_2081_1_193 :
    Nat :=
  Nat.add ec91734_2081_1_115 ec91734_2081_1_167

@[reducible] noncomputable def ec91734_2081_1_194 :
    Nat :=
  Nat.add ec91734_2081_1_147 ec91734_2081_1_142

@[reducible] noncomputable def ec91734_2081_1_195 :
    Nat :=
  Nat.add ec91734_2081_1_163 ec91734_2081_1_121

@[reducible] noncomputable def ec91734_2081_1_196 :
    Nat :=
  ec91734_2081_1_1 ec91734_2081_1_193

@[reducible] noncomputable def ec91734_2081_1_197 :
    Nat :=
  Nat.add ec91734_2081_1_125 ec91734_2081_1_165

@[reducible] noncomputable def ec91734_2081_1_198 :
    Nat :=
  ec91734_2081_1_3 ec91734_2081_1_194

@[reducible] noncomputable def ec91734_2081_1_199 :
    Nat :=
  ec91734_2081_1_5 ec91734_2081_1_195

@[reducible] noncomputable def ec91734_2081_1_200 :
    Nat :=
  Nat.add ec91734_2081_1_131 ec91734_2081_1_161

@[reducible] noncomputable def ec91734_2081_1_201 :
    Nat :=
  ec91734_2081_1_3 ec91734_2081_1_197

@[reducible] noncomputable def ec91734_2081_1_202 :
    Nat :=
  Nat.add ec91734_2081_1_143 ec91734_2081_1_153

@[reducible] noncomputable def ec91734_2081_1_203 :
    Nat :=
  ec91734_2081_1_3 ec91734_2081_1_202

@[reducible] noncomputable def ec91734_2081_1_204 :
    Nat :=
  Nat.add ec91734_2081_1_152 ec91734_2081_1_154

@[reducible] noncomputable def ec91734_2081_1_205 :
    Nat :=
  Nat.add ec91734_2081_1_116 ec91734_2081_1_174

@[reducible] noncomputable def ec91734_2081_1_206 :
    Nat :=
  Nat.add ec91734_2081_1_169 ec91734_2081_1_139

@[reducible] noncomputable def ec91734_2081_1_207 :
    Nat :=
  Nat.add ec91734_2081_1_157 ec91734_2081_1_155

@[reducible] noncomputable def ec91734_2081_1_208 :
    Nat :=
  ec91734_2081_1_1 ec91734_2081_1_206

@[reducible] noncomputable def ec91734_2081_1_209 :
    Nat :=
  Nat.add ec91734_2081_1_166 ec91734_2081_1_150

@[reducible] noncomputable def ec91734_2081_1_210 :
    Nat :=
  Nat.add ec91734_2081_1_156 ec91734_2081_1_160

@[reducible] noncomputable def ec91734_2081_1_211 :
    Nat :=
  ec91734_2081_1_5 ec91734_2081_1_207

@[reducible] noncomputable def ec91734_2081_1_212 :
    Nat :=
  ec91734_2081_1_5 ec91734_2081_1_210

@[reducible] noncomputable def ec91734_2081_1_213 :
    Nat :=
  ec91734_2081_1_3 ec91734_2081_1_209

@[reducible] noncomputable def ec91734_2081_1_214 :
    Nat :=
  Nat.add ec91734_2081_1_159 ec91734_2081_1_164

@[reducible] noncomputable def ec91734_2081_1_215 :
    Nat :=
  Nat.add ec91734_2081_1_182 ec91734_2081_1_112

@[reducible] noncomputable def ec91734_2081_1_217 :
    Nat :=
  ec91734_2081_1_5 ec91734_2081_1_214

@[reducible] noncomputable def ec91734_2081_1_218 :
    Nat :=
  Nat.add ec91734_2081_1_141 ec91734_2081_1_173

@[reducible] noncomputable def ec91734_2081_1_219 :
    Nat :=
  ec91734_2081_1_1 ec91734_2081_1_215

@[reducible] noncomputable def ec91734_2081_1_220 :
    Nat :=
  ec91734_2081_1_2 ec91734_2081_1_218

@[reducible] noncomputable def ec91734_2081_1_221 :
    Nat :=
  Nat.add ec91734_2081_1_168 ec91734_2081_1_170

@[reducible] noncomputable def ec91734_2081_1_222 :
    Nat :=
  ec91734_2081_1_1 ec91734_2081_1_221

@[reducible] noncomputable def ec91734_2081_1_223 :
    Nat :=
  Nat.add ec91734_2081_1_151 ec91734_2081_1_178

@[reducible] noncomputable def ec91734_2081_1_226 :
    Nat :=
  Nat.add ec91734_2081_1_204 ec91734_2081_1_149

@[reducible] noncomputable def ec91734_2081_1_227 :
    Nat :=
  ec91734_2081_1_3 ec91734_2081_1_226

@[reducible] noncomputable def ec91734_2081_1_228 :
    Nat :=
  Nat.add ec91734_2081_1_177 ec91734_2081_1_188

@[reducible] noncomputable def ec91734_2081_1_230 :
    Nat :=
  Nat.add ec91734_2081_1_184 ec91734_2081_1_192

@[reducible] noncomputable def ec91734_2081_1_232 :
    Nat :=
  Nat.add ec91734_2081_1_201 ec91734_2081_1_196

@[reducible] noncomputable def ec91734_2081_1_233 :
    Nat :=
  Nat.add ec91734_2081_1_213 ec91734_2081_1_200

@[reducible] noncomputable def ec91734_2081_1_234 :
    Nat :=
  Nat.add ec91734_2081_1_222 ec91734_2081_1_203

@[reducible] noncomputable def ec91734_2081_1_235 :
    Nat :=
  Nat.add ec91734_2081_1_211 ec91734_2081_1_217

@[reducible] noncomputable def ec91734_2081_1_237 :
    Nat :=
  Nat.add ec91734_2081_1_212 ec91734_2081_1_220

@[reducible] noncomputable def ec91734_2081_1_238 :
    Nat :=
  Nat.add ec91734_2081_1_223 ec91734_2081_1_205

@[reducible] noncomputable def ec91734_2081_1_239 :
    Nat :=
  Nat.add ec91734_2081_1_179 ec91734_2081_1_230

@[reducible] noncomputable def ec91734_2081_1_241 :
    Nat :=
  Nat.add ec91734_2081_1_208 ec91734_2081_1_227

@[reducible] noncomputable def ec91734_2081_1_242 :
    Nat :=
  Nat.add ec91734_2081_1_219 ec91734_2081_1_228

@[reducible] noncomputable def ec91734_2081_1_243 :
    Nat :=
  Nat.add ec91734_2081_1_199 ec91734_2081_1_232

@[reducible] noncomputable def ec91734_2081_1_244 :
    Nat :=
  Nat.add ec91734_2081_1_190 ec91734_2081_1_233

@[reducible] noncomputable def ec91734_2081_1_245 :
    Nat :=
  Nat.add ec91734_2081_1_183 ec91734_2081_1_234

@[reducible] noncomputable def ec91734_2081_1_247 :
    Nat :=
  Nat.add ec91734_2081_1_198 ec91734_2081_1_235

@[reducible] noncomputable def ec91734_2081_1_252 :
    Nat :=
  Nat.add ec91734_2081_1_238 ec91734_2081_1_239

@[reducible] noncomputable def ec91734_2081_1_253 :
    Nat :=
  Nat.add ec91734_2081_1_237 ec91734_2081_1_241

@[reducible] noncomputable def ec91734_2081_1_256 :
    Nat :=
  Nat.add ec91734_2081_1_243 ec91734_2081_1_242

@[reducible] noncomputable def ec91734_2081_1_258 :
    Nat :=
  Nat.add ec91734_2081_1_247 ec91734_2081_1_244

theorem ec91734_2081_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_102 (ec91734_2081_1_260 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)

theorem ec91734_2081_1_262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2510510872637030424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2510510872637030424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2510510872637030424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)

theorem ec91734_2081_1_264 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2510510872637030424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2510510872637030424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2510510872637030424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)

theorem ec91734_2081_1_265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2510510872637030424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2510510872637030424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2510510872637030424) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)

theorem ec91734_2081_1_266 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2081_1_263 P u)

theorem ec91734_2081_1_267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2081_1_263 P u)

theorem ec91734_2081_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2081_1_263 P u)

theorem ec91734_2081_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2081_1_263 P u)

theorem ec91734_2081_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2081_1_263 P u)

theorem ec91734_2081_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2081_1_263 P u)

theorem ec91734_2081_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2081_1_263 P u)

theorem ec91734_2081_1_273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2081_1_263 P u)

theorem ec91734_2081_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2081_1_263 P u)

theorem ec91734_2081_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2081_1_263 P u)

theorem ec91734_2081_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2081_1_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul n ec91734_2081_1_119) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_267 P u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2081_1_119

@[reducible] noncomputable def ec91734_2081_1_277 :
    Nat :=
  Nat.add ec91734_2081_1_245 ec91734_2081_1_253

theorem ec91734_2081_1_278 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2081_1_60 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec91734_2081_1_22 ec91734_2081_1_90 (Nat.add ec91734_2081_1_41 ec91734_2081_1_50) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2081_1_60 (nat_lit 0) (ec91734_2081_1_26 ec91734_2081_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec91734_2081_1_100) (ec91734_2081_1_98 ec91734_2081_1_4 ec91734_2081_1_60 ec91734_2081_1_38 ec91734_2081_1_99) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_2081_1_100 ec91734_2081_1_41 ec91734_2081_1_50 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_2081_1_100 ec91734_2081_1_36 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2081_1_100 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2081_1_25 (nat_lit 0) ec91734_2081_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec91734_2081_1_100) (ec91734_2081_1_97 (nat_lit 1) ec91734_2081_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_2081_1_186) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_2081_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec91734_2081_1_25) ec91734_2081_1_60 ec91734_2081_1_35 ec91734_2081_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_2081_1_100 ec91734_2081_1_25 ec91734_2081_1_30 (nat_lit 1000000) (ec91734_2081_1_98 (nat_lit 1) ec91734_2081_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_2081_1_186)) (ec91734_2081_1_97 ec91734_2081_1_4 ec91734_2081_1_60 ec91734_2081_1_38 ec91734_2081_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91734_2081_1_60 ec91734_2081_1_25 Bool.false (nat_lit 1000000) (nat_lit 0) ec91734_2081_1_59)))

@[reducible] noncomputable def ec91734_2081_1_279 :
    Nat :=
  Nat.add ec91734_2081_1_252 ec91734_2081_1_258

@[reducible] noncomputable def ec91734_2081_1_280 :
    Nat :=
  Nat.add ec91734_2081_1_256 ec91734_2081_1_277

theorem ec91734_2081_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_96 (ec91734_2081_1_259 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_96 (ec91734_2081_1_31 P) (ec91734_2081_1_259 P u) (ec91734_2081_1_261 P u)

theorem ec91734_2081_1_282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_95 (ec91734_2081_1_257 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_95 ec91734_2081_1_62 (ec91734_2081_1_257 P u) (ec91734_2081_1_281 P u)

theorem ec91734_2081_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_94 (ec91734_2081_1_255 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_94 (ec91734_2081_1_76 P) (ec91734_2081_1_255 P u) (ec91734_2081_1_282 P u)

theorem ec91734_2081_1_284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_92 (ec91734_2081_1_254 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_92 (ec91734_2081_1_66 P) (ec91734_2081_1_254 P u) (ec91734_2081_1_283 P u)

theorem ec91734_2081_1_285 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE ec91734_2081_1_62 (ec91734_2081_1_31 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_168 ec91734_2081_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_272 P u ec91734_2081_1_62 (ec91734_2081_1_31 P) ec91734_2081_1_168 ec91734_2081_1_170 (ec91734_2081_1_262 P u ec91734_2081_1_95 ec91734_2081_1_62 (ec91734_2081_1_257 P u) (ec91734_2081_1_281 P u)) (ec91734_2081_1_264 P u ec91734_2081_1_96 (ec91734_2081_1_31 P) (ec91734_2081_1_259 P u) (ec91734_2081_1_261 P u))

theorem ec91734_2081_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec91734_2081_1_121 → @Eq.{1} Real (ec91734_2081_1_66 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_163 ec91734_2081_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_274 P u (ec91734_2081_1_66 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec91734_2081_1_163 ec91734_2081_1_121 (ec91734_2081_1_262 P u ec91734_2081_1_92 (ec91734_2081_1_66 P) (ec91734_2081_1_254 P u) (ec91734_2081_1_283 P u))

theorem ec91734_2081_1_287 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_79 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_89 (ec91734_2081_1_79 P) (ec91734_2081_1_251 P u) (ec91734_2081_1_284 P u)

theorem ec91734_2081_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_79 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_89) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_89 (ec91734_2081_1_79 P) (ec91734_2081_1_251 P u) (ec91734_2081_1_284 P u)

theorem ec91734_2081_1_289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_89 (ec91734_2081_1_251 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_89 (ec91734_2081_1_79 P) (ec91734_2081_1_251 P u) (ec91734_2081_1_284 P u)

theorem ec91734_2081_1_290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_168 ec91734_2081_1_170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_285 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec91734_2081_1_60 (ec91734_2081_1_18 P) (ec91734_2081_1_64 P) ec91734_2081_1_278)

theorem ec91734_2081_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 12386255949004799)) ec91734_2081_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_221 Bool.false (nat_lit 12386255949004799) (ec91734_2081_1_290 P u)

theorem ec91734_2081_1_292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (ec91734_2081_1_66 P) ec91734_2081_1_164 → @Eq.{1} Real (ec91734_2081_1_79 P) (ec91734_2081_1_66 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_159 ec91734_2081_1_164) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_274 P u (ec91734_2081_1_79 P) (ec91734_2081_1_66 P) ec91734_2081_1_159 ec91734_2081_1_164 (ec91734_2081_1_287 P u)

theorem ec91734_2081_1_293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_88 (ec91734_2081_1_250 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_88 (ec91734_2081_1_75 u) (ec91734_2081_1_250 P u) (ec91734_2081_1_289 P u)

theorem ec91734_2081_1_294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_75 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_88 (ec91734_2081_1_75 u) (ec91734_2081_1_250 P u) (ec91734_2081_1_289 P u)

theorem ec91734_2081_1_296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_203 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_222 ec91734_2081_1_203) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_222 ec91734_2081_1_203 Bool.false Bool.false (ec91734_2081_1_291 P u)

theorem ec91734_2081_1_298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (ec91734_2081_1_80 u) ec91734_2081_1_155 → @Eq.{1} Real (ec91734_2081_1_80 u) (ec91734_2081_1_75 u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_157 ec91734_2081_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u (ec91734_2081_1_75 u) (ec91734_2081_1_80 u) ec91734_2081_1_157 ec91734_2081_1_155 (ec91734_2081_1_294 P u)

theorem ec91734_2081_1_299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_80 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_85 (ec91734_2081_1_80 u) (ec91734_2081_1_249 P u) (ec91734_2081_1_293 P u)

theorem ec91734_2081_1_300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_85 (ec91734_2081_1_249 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_85 (ec91734_2081_1_80 u) (ec91734_2081_1_249 P u) (ec91734_2081_1_293 P u)

theorem ec91734_2081_1_301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_80 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_85 (ec91734_2081_1_80 u) (ec91734_2081_1_249 P u) (ec91734_2081_1_293 P u)

theorem ec91734_2081_1_302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (ec91734_2081_1_79 P) ec91734_2081_1_160 → @LT.lt.{0} Real Real.instLT (ec91734_2081_1_80 u) (ec91734_2081_1_79 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_156 ec91734_2081_1_160) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_273 P u (ec91734_2081_1_80 u) (ec91734_2081_1_79 P) ec91734_2081_1_156 ec91734_2081_1_160 (ec91734_2081_1_299 P u)

theorem ec91734_2081_1_303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_83 (ec91734_2081_1_248 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_83 (ec91734_2081_1_14 P) (ec91734_2081_1_248 P u) (ec91734_2081_1_300 P u)

theorem ec91734_2081_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_14 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_83 (ec91734_2081_1_14 P) (ec91734_2081_1_248 P u) (ec91734_2081_1_300 P u)

theorem ec91734_2081_1_305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_14 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_83 (ec91734_2081_1_14 P) (ec91734_2081_1_248 P u) (ec91734_2081_1_300 P u)

theorem ec91734_2081_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_77 (ec91734_2081_1_246 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_77 (ec91734_2081_1_84 P) (ec91734_2081_1_246 P u) (ec91734_2081_1_303 P u)

theorem ec91734_2081_1_307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_84 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_77 (ec91734_2081_1_84 P) (ec91734_2081_1_246 P u) (ec91734_2081_1_303 P u)

theorem ec91734_2081_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_84 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_77 (ec91734_2081_1_84 P) (ec91734_2081_1_246 P u) (ec91734_2081_1_303 P u)

theorem ec91734_2081_1_309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_14 P)) ec91734_2081_1_154 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_84 P) (ec91734_2081_1_14 P))) (Nat.add ec91734_2081_1_152 ec91734_2081_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_270 P u (ec91734_2081_1_84 P) (ec91734_2081_1_14 P) ec91734_2081_1_152 ec91734_2081_1_154 (ec91734_2081_1_308 P u)

theorem ec91734_2081_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_93 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_69) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_69 (ec91734_2081_1_93 P) (ec91734_2081_1_240 P u) (ec91734_2081_1_306 P u)

theorem ec91734_2081_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_69 (ec91734_2081_1_240 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_69 (ec91734_2081_1_93 P) (ec91734_2081_1_240 P u) (ec91734_2081_1_306 P u)

theorem ec91734_2081_1_314 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_65 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_63 (ec91734_2081_1_65 P) (ec91734_2081_1_236 P u) (ec91734_2081_1_312 P u)

theorem ec91734_2081_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_63 (ec91734_2081_1_236 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_63 (ec91734_2081_1_65 P) (ec91734_2081_1_236 P u) (ec91734_2081_1_312 P u)

theorem ec91734_2081_1_316 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_65 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_63) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_63 (ec91734_2081_1_65 P) (ec91734_2081_1_236 P u) (ec91734_2081_1_312 P u)

theorem ec91734_2081_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2081_1_79 P) (ec91734_2081_1_66 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_159 ec91734_2081_1_164) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_292 P u (ec91734_2081_1_264 P u ec91734_2081_1_92 (ec91734_2081_1_66 P) (ec91734_2081_1_254 P u) (ec91734_2081_1_283 P u))

theorem ec91734_2081_1_318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_159 ec91734_2081_1_164) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_317 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2081_1_66 P)).2

theorem ec91734_2081_1_320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (ec91734_2081_1_78 P) ec91734_2081_1_142 → @Eq.{1} Real (ec91734_2081_1_78 P) (ec91734_2081_1_65 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_147 ec91734_2081_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u (ec91734_2081_1_65 P) (ec91734_2081_1_78 P) ec91734_2081_1_147 ec91734_2081_1_142 (ec91734_2081_1_314 P u)

theorem ec91734_2081_1_321 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_78 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_61 (ec91734_2081_1_78 P) (ec91734_2081_1_231 P u) (ec91734_2081_1_315 P u)

theorem ec91734_2081_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_61 (ec91734_2081_1_231 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_61 (ec91734_2081_1_78 P) (ec91734_2081_1_231 P u) (ec91734_2081_1_315 P u)

theorem ec91734_2081_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_78 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_61) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_61 (ec91734_2081_1_78 P) (ec91734_2081_1_231 P u) (ec91734_2081_1_315 P u)

theorem ec91734_2081_1_324 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 3)) ec91734_2081_1_214) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_214 Bool.false (nat_lit 3) (ec91734_2081_1_318 P u)

theorem ec91734_2081_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (ec91734_2081_1_14 P) ec91734_2081_1_153 → @LE.le.{0} Real Real.instLE (ec91734_2081_1_78 P) (ec91734_2081_1_14 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_143 ec91734_2081_1_153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_272 P u (ec91734_2081_1_78 P) (ec91734_2081_1_14 P) ec91734_2081_1_143 ec91734_2081_1_153 (ec91734_2081_1_323 P u)

theorem ec91734_2081_1_326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_58 (ec91734_2081_1_229 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_58 (ec91734_2081_1_16 P) (ec91734_2081_1_229 P u) (ec91734_2081_1_322 P u)

theorem ec91734_2081_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_16 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_58) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_58 (ec91734_2081_1_16 P) (ec91734_2081_1_229 P u) (ec91734_2081_1_322 P u)

theorem ec91734_2081_1_331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_56 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_53) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_53 (ec91734_2081_1_56 P) (ec91734_2081_1_225 P u) (ec91734_2081_1_326 P u)

theorem ec91734_2081_1_332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_53 (ec91734_2081_1_225 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_53 (ec91734_2081_1_56 P) (ec91734_2081_1_225 P u) (ec91734_2081_1_326 P u)

theorem ec91734_2081_1_334 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2081_1_56 P))) (Nat.mul (nat_lit 65536) ec91734_2081_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_269 P u (ec91734_2081_1_56 P) ec91734_2081_1_136 (nat_lit 65536) (ec91734_2081_1_331 P u)

theorem ec91734_2081_1_335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) ec91734_2081_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_45 ec91734_2081_1_11 (ec91734_2081_1_224 P u) (ec91734_2081_1_332 P u)

theorem ec91734_2081_1_336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_45 (ec91734_2081_1_224 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_45 ec91734_2081_1_11 (ec91734_2081_1_224 P u) (ec91734_2081_1_332 P u)

theorem ec91734_2081_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2081_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_45) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_45 ec91734_2081_1_11 (ec91734_2081_1_224 P u) (ec91734_2081_1_332 P u)

theorem ec91734_2081_1_340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_2081_1_80 u) (ec91734_2081_1_79 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_156 ec91734_2081_1_160) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_302 P u (ec91734_2081_1_288 P u)

theorem ec91734_2081_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2081_1_11) (Nat.mul (nat_lit 256) ec91734_2081_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_267 P u ec91734_2081_1_11 ec91734_2081_1_134 (nat_lit 256) (ec91734_2081_1_335 P u)

theorem ec91734_2081_1_342 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2081_1_11)) (Nat.mul (nat_lit 6) ec91734_2081_1_133) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_269 P u ec91734_2081_1_11 ec91734_2081_1_133 (nat_lit 6) (ec91734_2081_1_337 P u)

theorem ec91734_2081_1_343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_51 P) ec91734_2081_1_32) ec91734_2081_1_173 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2081_1_56 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_51 P) ec91734_2081_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_141 ec91734_2081_1_173) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_273 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2081_1_56 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_51 P) ec91734_2081_1_32) ec91734_2081_1_141 ec91734_2081_1_173 (ec91734_2081_1_334 P u)

theorem ec91734_2081_1_345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_44 (ec91734_2081_1_216 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_44 u (ec91734_2081_1_216 P) (ec91734_2081_1_336 P u)

theorem ec91734_2081_1_348 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2081_1_31 P) (ec91734_2081_1_16 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_169 ec91734_2081_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_272 P u (ec91734_2081_1_31 P) (ec91734_2081_1_16 P) ec91734_2081_1_169 ec91734_2081_1_139 (ec91734_2081_1_262 P u ec91734_2081_1_96 (ec91734_2081_1_31 P) (ec91734_2081_1_259 P u) (ec91734_2081_1_261 P u)) (ec91734_2081_1_327 P u)

theorem ec91734_2081_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) ec91734_2081_1_12 ec91734_2081_1_126 → @Eq.{1} Real ec91734_2081_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2081_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_138 ec91734_2081_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2081_1_11) ec91734_2081_1_12 ec91734_2081_1_138 ec91734_2081_1_126 (ec91734_2081_1_342 P u)

theorem ec91734_2081_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2081_1_80 u) (ec91734_2081_1_75 u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_157 ec91734_2081_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_298 P u (ec91734_2081_1_301 P u)

theorem ec91734_2081_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_157 ec91734_2081_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_350 P u (ec91734_2081_1_73 u).2

theorem ec91734_2081_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_43 (ec91734_2081_1_180 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_43 (ec91734_2081_1_91 P) (ec91734_2081_1_180 P) (ec91734_2081_1_345 P u)

theorem ec91734_2081_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_169 ec91734_2081_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_348 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2081_1_18 P) (ec91734_2081_1_7 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2081_1_60 (ec91734_2081_1_18 P) ec91734_2081_1_278 (ec91734_2081_1_64 P)))

theorem ec91734_2081_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 3)) ec91734_2081_1_207) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_207 Bool.false (nat_lit 3) (ec91734_2081_1_351 P u)

theorem ec91734_2081_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_42 (ec91734_2081_1_171 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_42 ec91734_2081_1_12 (ec91734_2081_1_171 P) (ec91734_2081_1_353 P u)

theorem ec91734_2081_1_360 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) ec91734_2081_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_42 ec91734_2081_1_12 (ec91734_2081_1_171 P) (ec91734_2081_1_353 P u)

theorem ec91734_2081_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2081_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_42) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_42 ec91734_2081_1_12 (ec91734_2081_1_171 P) (ec91734_2081_1_353 P u)

theorem ec91734_2081_1_364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 12386255949004799)) ec91734_2081_1_206) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_206 Bool.false (nat_lit 12386255949004799) (ec91734_2081_1_357 P u)

theorem ec91734_2081_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2081_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_40 ec91734_2081_1_15 (ec91734_2081_1_162 P) (ec91734_2081_1_359 P u)

theorem ec91734_2081_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_40 (ec91734_2081_1_162 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_40 ec91734_2081_1_15 (ec91734_2081_1_162 P) (ec91734_2081_1_359 P u)

theorem ec91734_2081_1_367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) ec91734_2081_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_40 ec91734_2081_1_15 (ec91734_2081_1_162 P) (ec91734_2081_1_359 P u)

theorem ec91734_2081_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_217 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_211 ec91734_2081_1_217) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_211 ec91734_2081_1_217 Bool.false Bool.false (ec91734_2081_1_358 P u)

theorem ec91734_2081_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_208 ec91734_2081_1_227) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_208 ec91734_2081_1_227 Bool.false Bool.false (ec91734_2081_1_364 P u)

theorem ec91734_2081_1_370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2081_1_15)) (Nat.mul (nat_lit 6) ec91734_2081_1_122) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_269 P u ec91734_2081_1_15 ec91734_2081_1_122 (nat_lit 6) (ec91734_2081_1_365 P u)

theorem ec91734_2081_1_371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_33 (ec91734_2081_1_145 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_33 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2081_1_145 P) (ec91734_2081_1_366 P u)

theorem ec91734_2081_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_33 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2081_1_145 P) (ec91734_2081_1_366 P u)

theorem ec91734_2081_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_33) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_33 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2081_1_145 P) (ec91734_2081_1_366 P u)

theorem ec91734_2081_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 387) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 387) ec91734_2081_1_119) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_276 P u (nat_lit 387) (ec91734_2081_1_372 P u)

theorem ec91734_2081_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 3) ec91734_2081_1_119) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_276 P u (nat_lit 3) (ec91734_2081_1_372 P u)

theorem ec91734_2081_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec91734_2081_1_120) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_269 P u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2081_1_120 (nat_lit 10000) (ec91734_2081_1_373 P u)

theorem ec91734_2081_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_28 ec91734_2081_1_101 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_28 (ec91734_2081_1_51 P) ec91734_2081_1_101 (ec91734_2081_1_371 P u)

theorem ec91734_2081_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (ec91734_2081_1_51 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_28) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_28 (ec91734_2081_1_51 P) ec91734_2081_1_101 (ec91734_2081_1_371 P u)

theorem ec91734_2081_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2081_1_12) ec91734_2081_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2081_1_23 ec91734_2081_1_12)) (Nat.add ec91734_2081_1_128 ec91734_2081_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_270 P u ec91734_2081_1_23 ec91734_2081_1_12 ec91734_2081_1_128 ec91734_2081_1_127 (ec91734_2081_1_370 P u)

theorem ec91734_2081_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_20 ec91734_2081_1_87 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_20 ec91734_2081_1_10 ec91734_2081_1_87 (ec91734_2081_1_378 P u)

theorem ec91734_2081_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) ec91734_2081_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 ec91734_2081_1_20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u ec91734_2081_1_20 ec91734_2081_1_10 ec91734_2081_1_87 (ec91734_2081_1_378 P u)

theorem ec91734_2081_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2081_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_20) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_20 ec91734_2081_1_10 ec91734_2081_1_87 (ec91734_2081_1_378 P u)

theorem ec91734_2081_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_13 P))) ec91734_2081_1_125 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2081_1_263 P u) (ec91734_2081_1_13 P) ec91734_2081_1_125 (ec91734_2081_1_374 P u)

theorem ec91734_2081_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) ec91734_2081_1_32 ec91734_2081_1_108 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_51 P) ec91734_2081_1_32) (Nat.add ec91734_2081_1_118 ec91734_2081_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_275 P u (ec91734_2081_1_51 P) ec91734_2081_1_32 ec91734_2081_1_118 ec91734_2081_1_108 (ec91734_2081_1_379 P u)

theorem ec91734_2081_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (ec91734_2081_1_65 P) ec91734_2081_1_146 → @Eq.{1} Real (ec91734_2081_1_65 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_124 ec91734_2081_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec91734_2081_1_65 P) ec91734_2081_1_124 ec91734_2081_1_146 (ec91734_2081_1_376 P u)

theorem ec91734_2081_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_84 P) (ec91734_2081_1_14 P))) (Nat.add ec91734_2081_1_152 ec91734_2081_1_154) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_309 P u (ec91734_2081_1_305 P u)

theorem ec91734_2081_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2081_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2081_1_102 ec91734_2081_1_8) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_262 P u ec91734_2081_1_8 ec91734_2081_1_52 ec91734_2081_1_39 (ec91734_2081_1_381 P u)

theorem ec91734_2081_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u) ec91734_2081_1_8 ec91734_2081_1_39 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_265 P u ec91734_2081_1_8 ec91734_2081_1_52 ec91734_2081_1_39 (ec91734_2081_1_381 P u)

theorem ec91734_2081_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) ec91734_2081_1_62 ec91734_2081_1_167 → @Eq.{1} Real ec91734_2081_1_62 ec91734_2081_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_115 ec91734_2081_1_167) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u ec91734_2081_1_10 ec91734_2081_1_62 ec91734_2081_1_115 ec91734_2081_1_167 (ec91734_2081_1_383 P u)

theorem ec91734_2081_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (ec91734_2081_1_76 P) ec91734_2081_1_165 → @Eq.{1} Real (ec91734_2081_1_76 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_13 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_125 ec91734_2081_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_13 P)) (ec91734_2081_1_76 P) ec91734_2081_1_125 ec91734_2081_1_165 (ec91734_2081_1_384 P u)

theorem ec91734_2081_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (ec91734_2081_1_93 P) ec91734_2081_1_149 → @Eq.{1} Real (ec91734_2081_1_93 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_84 P) (ec91734_2081_1_14 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_204 ec91734_2081_1_149) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_84 P) (ec91734_2081_1_14 P)) (ec91734_2081_1_93 P) ec91734_2081_1_204 ec91734_2081_1_149 (ec91734_2081_1_388 P u)

theorem ec91734_2081_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2510510872637030424) ec91734_2081_1_102 (ec91734_2081_1_260 P u)) ec91734_2081_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2081_1_102 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_264 P u (nat_lit 1) ec91734_2081_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2510510872637030424)) (ec91734_2081_1_391 P u)

theorem ec91734_2081_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2081_1_52)) (Nat.mul (nat_lit 594) ec91734_2081_1_109) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_269 P u ec91734_2081_1_52 ec91734_2081_1_109 (nat_lit 594) (ec91734_2081_1_389 P u)

theorem ec91734_2081_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) ec91734_2081_1_15 ec91734_2081_1_123 → @Eq.{1} Real ec91734_2081_1_15 ec91734_2081_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_109 ec91734_2081_1_123) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u ec91734_2081_1_52 ec91734_2081_1_15 ec91734_2081_1_109 ec91734_2081_1_123 (ec91734_2081_1_389 P u)

theorem ec91734_2081_1_401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_2081_1_25) (Nat.mul (nat_lit 1048576) ec91734_2081_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_267 P u ec91734_2081_1_25 ec91734_2081_1_105 (nat_lit 1048576) (ec91734_2081_1_395 P u)

theorem ec91734_2081_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2081_1_11) ec91734_2081_1_135 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2081_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2081_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_114 ec91734_2081_1_135) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_272 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2081_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2081_1_11) ec91734_2081_1_114 ec91734_2081_1_135 (ec91734_2081_1_398 P u)

theorem ec91734_2081_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2081_1_78 P) (ec91734_2081_1_14 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_143 ec91734_2081_1_153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_325 P u (ec91734_2081_1_304 P u)

theorem ec91734_2081_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_143 ec91734_2081_1_153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_406 P u (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2081_1_71 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91734_2081_1_9 P) (ec91734_2081_1_72 P))

theorem ec91734_2081_1_409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2081_1_202) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_202 Bool.false (nat_lit 65535) (ec91734_2081_1_407 P u)

theorem ec91734_2081_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2081_1_62 ec91734_2081_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_115 ec91734_2081_1_167) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_392 P u (ec91734_2081_1_264 P u ec91734_2081_1_95 ec91734_2081_1_62 (ec91734_2081_1_257 P u) (ec91734_2081_1_281 P u))

theorem ec91734_2081_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_115 ec91734_2081_1_167) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_410 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec91734_2081_1_60 Bool.false (nat_lit 1000000) (nat_lit 1) ec91734_2081_1_59)

theorem ec91734_2081_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 12386255949004799)) ec91734_2081_1_193) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_193 Bool.false (nat_lit 12386255949004799) (ec91734_2081_1_411 P u)

theorem ec91734_2081_1_416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2081_1_76 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2081_1_13 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_125 ec91734_2081_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_393 P u (ec91734_2081_1_264 P u ec91734_2081_1_94 (ec91734_2081_1_76 P) (ec91734_2081_1_255 P u) (ec91734_2081_1_282 P u))

theorem ec91734_2081_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_125 ec91734_2081_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_416 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2081_1_76 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 387) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_2081_1_55 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 387) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec91734_2081_1_49 Bool.false (nat_lit 387) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 387)))))

theorem ec91734_2081_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2081_1_66 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_163 ec91734_2081_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_286 P u (ec91734_2081_1_375 P u)

theorem ec91734_2081_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_163 ec91734_2081_1_121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_418 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2081_1_66 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_2081_1_48 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))))

theorem ec91734_2081_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2081_1_78 P) (ec91734_2081_1_65 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_147 ec91734_2081_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_320 P u (ec91734_2081_1_321 P u)

theorem ec91734_2081_1_421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_147 ec91734_2081_1_142) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_420 P u (ec91734_2081_1_68 P).2

theorem ec91734_2081_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2081_1_197) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_197 Bool.false (nat_lit 65535) (ec91734_2081_1_417 P u)

theorem ec91734_2081_1_423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 3)) ec91734_2081_1_195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_195 Bool.false (nat_lit 3) (ec91734_2081_1_419 P u)

theorem ec91734_2081_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2081_1_194) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_194 Bool.false (nat_lit 65535) (ec91734_2081_1_421 P u)

theorem ec91734_2081_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_196 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_201 ec91734_2081_1_196) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_201 ec91734_2081_1_196 Bool.false Bool.false (ec91734_2081_1_422 P u)

theorem ec91734_2081_1_426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_232 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_199 ec91734_2081_1_232) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_199 ec91734_2081_1_232 Bool.false Bool.false (ec91734_2081_1_423 P u)

theorem ec91734_2081_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_235 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_198 ec91734_2081_1_235) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_198 ec91734_2081_1_235 Bool.false Bool.false (ec91734_2081_1_424 P u)

theorem ec91734_2081_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_211 ec91734_2081_1_217) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_368 P u (ec91734_2081_1_324 P u)

theorem ec91734_2081_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_222 ec91734_2081_1_203) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_296 P u (ec91734_2081_1_409 P u)

theorem ec91734_2081_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2081_1_65 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_124 ec91734_2081_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_387 P u (ec91734_2081_1_316 P u)

theorem ec91734_2081_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_124 ec91734_2081_1_146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_433 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2081_1_65 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_2081_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

theorem ec91734_2081_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2081_1_93 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_84 P) (ec91734_2081_1_14 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_204 ec91734_2081_1_149) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_394 P u (ec91734_2081_1_311 P u)

theorem ec91734_2081_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_204 ec91734_2081_1_149) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_435 P u ((ec91734_2081_1_86 P).2.2.2.2.2.2.2.2.2.2.1 (ec91734_2081_1_185 P))

theorem ec91734_2081_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2081_1_189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_189 Bool.false (nat_lit 65535) (ec91734_2081_1_434 P u)

theorem ec91734_2081_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2081_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_226 Bool.false (nat_lit 65535) (ec91734_2081_1_436 P u)

theorem ec91734_2081_1_441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_233 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_190 ec91734_2081_1_233) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_190 ec91734_2081_1_233 Bool.false Bool.false (ec91734_2081_1_437 P u)

theorem ec91734_2081_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2081_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2081_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_138 ec91734_2081_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_349 P u (ec91734_2081_1_360 P u)

theorem ec91734_2081_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_138 ec91734_2081_1_126) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_442 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec91734_2081_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 12386255949004799)) ec91734_2081_1_187) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_187 Bool.false (nat_lit 12386255949004799) (ec91734_2081_1_443 P u)

theorem ec91734_2081_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2081_1_23 ec91734_2081_1_12)) (Nat.add ec91734_2081_1_128 ec91734_2081_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_380 P u (ec91734_2081_1_361 P u)

theorem ec91734_2081_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) ec91734_2081_1_10 ec91734_2081_1_112 → @Eq.{1} Real ec91734_2081_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2081_1_23 ec91734_2081_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_182 ec91734_2081_1_112) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_266 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2081_1_23 ec91734_2081_1_12) ec91734_2081_1_10 ec91734_2081_1_182 ec91734_2081_1_112 (ec91734_2081_1_446 P u)

theorem ec91734_2081_1_448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2081_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2081_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_114 ec91734_2081_1_135) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_402 P u (ec91734_2081_1_341 P u)

theorem ec91734_2081_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_114 ec91734_2081_1_135) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_448 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec91734_2081_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 290302873804799)) ec91734_2081_1_181) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_181 Bool.false (nat_lit 290302873804799) (ec91734_2081_1_449 P u)

theorem ec91734_2081_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2081_1_15 ec91734_2081_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_109 ec91734_2081_1_123) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_399 P u (ec91734_2081_1_367 P u)

theorem ec91734_2081_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_109 ec91734_2081_1_123) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_454 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec91734_2081_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_234 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_183 ec91734_2081_1_234) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_183 ec91734_2081_1_234 Bool.false Bool.false (ec91734_2081_1_450 P u)

theorem ec91734_2081_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 74317535694028799)) ec91734_2081_1_175) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_175 Bool.false (nat_lit 74317535694028799) (ec91734_2081_1_455 P u)

theorem ec91734_2081_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_188 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_177 ec91734_2081_1_188) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_177 ec91734_2081_1_188 Bool.false Bool.false (ec91734_2081_1_458 P u)

theorem ec91734_2081_1_462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2081_1_263 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_51 P) ec91734_2081_1_32) (Nat.add ec91734_2081_1_118 ec91734_2081_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_386 P u (ec91734_2081_1_401 P u)

theorem ec91734_2081_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_201 ec91734_2081_1_196) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_425 P u (ec91734_2081_1_413 P u)

theorem ec91734_2081_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_208 ec91734_2081_1_227) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_369 P u (ec91734_2081_1_438 P u)

theorem ec91734_2081_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2081_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2081_1_23 ec91734_2081_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_182 ec91734_2081_1_112) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_447 P u (ec91734_2081_1_382 P u)

theorem ec91734_2081_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_182 ec91734_2081_1_112) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_471 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec91734_2081_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2081_1_56 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2081_1_51 P) ec91734_2081_1_32) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_141 ec91734_2081_1_173) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_343 P u (ec91734_2081_1_462 P u)

theorem ec91734_2081_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_141 ec91734_2081_1_173) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_473 P u ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_2081_1_51 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91734_2081_1_7 P) ec91734_2081_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

theorem ec91734_2081_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 12386255949004799)) ec91734_2081_1_215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_215 Bool.false (nat_lit 12386255949004799) (ec91734_2081_1_472 P u)

theorem ec91734_2081_1_476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_198 ec91734_2081_1_235) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_427 P u (ec91734_2081_1_431 P u)

theorem ec91734_2081_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.mul (Nat.succ (nat_lit 629997555)) ec91734_2081_1_218) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_268 P u ec91734_2081_1_218 Bool.true (nat_lit 629997555) (ec91734_2081_1_474 P u)

theorem ec91734_2081_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_228 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_219 ec91734_2081_1_228) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_219 ec91734_2081_1_228 Bool.false Bool.false (ec91734_2081_1_475 P u)

theorem ec91734_2081_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_244 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_247 ec91734_2081_1_244) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_247 ec91734_2081_1_244 Bool.false Bool.false (ec91734_2081_1_476 P u)

theorem ec91734_2081_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_183 ec91734_2081_1_234) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_457 P u (ec91734_2081_1_432 P u)

theorem ec91734_2081_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_253 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_245 ec91734_2081_1_253) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_245 ec91734_2081_1_253 Bool.false Bool.true (ec91734_2081_1_482 P u)

theorem ec91734_2081_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_177 ec91734_2081_1_188) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_460 P u (ec91734_2081_1_445 P u)

theorem ec91734_2081_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_199 ec91734_2081_1_232) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_426 P u (ec91734_2081_1_466 P u)

theorem ec91734_2081_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_242 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_243 ec91734_2081_1_242) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_243 ec91734_2081_1_242 Bool.false Bool.false (ec91734_2081_1_486 P u)

theorem ec91734_2081_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_219 ec91734_2081_1_228) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_478 P u (ec91734_2081_1_485 P u)

theorem ec91734_2081_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_243 ec91734_2081_1_242) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_487 P u (ec91734_2081_1_491 P u)

theorem ec91734_2081_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) ec91734_2081_1_277 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2081_1_263 P u) (Nat.add ec91734_2081_1_256 ec91734_2081_1_277) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2081_1_271 P u ec91734_2081_1_256 ec91734_2081_1_277 Bool.false Bool.true (ec91734_2081_1_493 P u)

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


