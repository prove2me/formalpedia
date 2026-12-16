-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1266_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:23:56.078625+00:00
-- url     : https://prove2.me/submissions/0d53a93e-454c-4066-90c8-dd83e06fe289

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_1c.hex_d1.Def_OAIQ846ER014
import Definitions.hex_7f.hex_0a.Def_OAIQ846ER019
import Theorems.hex_75.hex_2d.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_ec76579_4939_1_157_q846
import Theorems.hex_3c.hex_ec.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_ec76579_4939_1_99_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

namespace Frame

variable {p} (c : Frame p)

private theorem ec76579_4939_1_865 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_351 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)

private theorem ec76579_4939_1_866 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)

private theorem ec76579_4939_1_867 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)

private theorem ec76579_4939_1_868 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)

private theorem ec76579_4939_1_870 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76579_4939_1_864 p c P)

private theorem ec76579_4939_1_871 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76579_4939_1_864 p c P)

private theorem ec76579_4939_1_876 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76579_4939_1_864 p c P)

private theorem ec76579_4939_1_877 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76579_4939_1_864 p c P)

private theorem ec76579_4939_1_878 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76579_4939_1_864 p c P)

private theorem ec76579_4939_1_912 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_342 (ec76579_4939_1_855 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_342 (ec76579_4939_1_335 P) (ec76579_4939_1_855 p c P) (ec76579_4939_1_868 p c P)

private theorem ec76579_4939_1_924 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_329 (ec76579_4939_1_850 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_329 (ec76579_4939_1_399 p c P) (ec76579_4939_1_850 p c P) (ec76579_4939_1_912 p c P)

private theorem ec76579_4939_1_931 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_316 (ec76579_4939_1_844 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_316 (ec76579_4939_1_353 P) (ec76579_4939_1_844 p c P) (ec76579_4939_1_924 p c P)

private theorem ec76579_4939_1_951 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_306 (ec76579_4939_1_842 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_306 (ec76579_4939_1_90 p) (ec76579_4939_1_842 p c P) (ec76579_4939_1_931 p c P)

private theorem ec76579_4939_1_968 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_290 (ec76579_4939_1_837 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_290 (ec76579_4939_1_47 p c) (ec76579_4939_1_837 p c P) (ec76579_4939_1_951 p c P)

private theorem ec76579_4939_1_990 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_287 (ec76579_4939_1_836 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_287 (ec76579_4939_1_225 p) (ec76579_4939_1_836 p c P) (ec76579_4939_1_968 p c P)

private theorem ec76579_4939_1_1011 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_280 (ec76579_4939_1_835 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_280 (ec76579_4939_1_60 p c) (ec76579_4939_1_835 p c P) (ec76579_4939_1_990 p c P)

private theorem ec76579_4939_1_1034 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_278 (ec76579_4939_1_820 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_278 (ec76579_4939_1_134 p c) (ec76579_4939_1_820 p c P) (ec76579_4939_1_1011 p c P)

private theorem ec76579_4939_1_1055 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_270 (ec76579_4939_1_816 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_270 (ec76579_4939_1_26 p) (ec76579_4939_1_816 p c P) (ec76579_4939_1_1034 p c P)

private theorem ec76579_4939_1_1065 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_267 (ec76579_4939_1_785 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_267 (ec76579_4939_1_577 p c P) (ec76579_4939_1_785 p c P) (ec76579_4939_1_1055 p c P)

private theorem ec76579_4939_1_1074 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_249 (ec76579_4939_1_782 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_249 (ec76579_4939_1_102 p c) (ec76579_4939_1_782 p c P) (ec76579_4939_1_1065 p c P)

private theorem ec76579_4939_1_1085 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_245 (ec76579_4939_1_779 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_245 ec76579_4939_1_28 (ec76579_4939_1_779 p c P) (ec76579_4939_1_1074 p c P)

private theorem ec76579_4939_1_1086 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 ec76579_4939_1_245) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_867 p c P ec76579_4939_1_245 ec76579_4939_1_28 (ec76579_4939_1_779 p c P) (ec76579_4939_1_1074 p c P)

private theorem ec76579_4939_1_1095 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec76579_4939_1_28)) (Nat.mul (nat_lit 3) ec76579_4939_1_476) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_871 p c P ec76579_4939_1_28 ec76579_4939_1_476 (nat_lit 3) (ec76579_4939_1_1086 p c P)

private theorem ec76579_4939_1_1097 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 ec76579_4939_1_231) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_867 p c P ec76579_4939_1_231 ec76579_4939_1_23 (ec76579_4939_1_774 p c P) (ec76579_4939_1_1085 p c P)

private theorem ec76579_4939_1_1098 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) ec76579_4939_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_351 ec76579_4939_1_231) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_865 p c P ec76579_4939_1_231 ec76579_4939_1_23 (ec76579_4939_1_774 p c P) (ec76579_4939_1_1085 p c P)

private theorem ec76579_4939_1_1099 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_231 (ec76579_4939_1_774 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_231 ec76579_4939_1_23 (ec76579_4939_1_774 p c P) (ec76579_4939_1_1085 p c P)

private theorem ec76579_4939_1_1103 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) ec76579_4939_1_23 ec76579_4939_1_463 → @Eq Real ec76579_4939_1_23 ec76579_4939_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_485 ec76579_4939_1_463) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_878 p c P ec76579_4939_1_57 ec76579_4939_1_23 ec76579_4939_1_485 ec76579_4939_1_463 (ec76579_4939_1_1095 p c P)

private theorem ec76579_4939_1_1107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_209 (ec76579_4939_1_739 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_209 (ec76579_4939_1_561 p c P) (ec76579_4939_1_739 p c P) (ec76579_4939_1_1099 p c P)

private theorem ec76579_4939_1_1116 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) ec76579_4939_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_351 ec76579_4939_1_202) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_865 p c P ec76579_4939_1_202 ec76579_4939_1_27 (ec76579_4939_1_735 p c P) (ec76579_4939_1_1107 p c P)

private theorem ec76579_4939_1_1117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_202 (ec76579_4939_1_735 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_202 ec76579_4939_1_27 (ec76579_4939_1_735 p c P) (ec76579_4939_1_1107 p c P)

private theorem ec76579_4939_1_1118 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 ec76579_4939_1_202) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_867 p c P ec76579_4939_1_202 ec76579_4939_1_27 (ec76579_4939_1_735 p c P) (ec76579_4939_1_1107 p c P)

private theorem ec76579_4939_1_1126 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec76579_4939_1_27)) (Nat.mul (nat_lit 3) ec76579_4939_1_448) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_871 p c P ec76579_4939_1_27 ec76579_4939_1_448 (nat_lit 3) (ec76579_4939_1_1118 p c P)

private theorem ec76579_4939_1_1128 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) ec76579_4939_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_351 ec76579_4939_1_188) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_865 p c P ec76579_4939_1_188 ec76579_4939_1_25 (ec76579_4939_1_732 p c P) (ec76579_4939_1_1117 p c P)

private theorem ec76579_4939_1_1129 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_188 (ec76579_4939_1_732 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_188 ec76579_4939_1_25 (ec76579_4939_1_732 p c P) (ec76579_4939_1_1117 p c P)

private theorem ec76579_4939_1_1132 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_23) ec76579_4939_1_466 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76579_4939_1_69 ec76579_4939_1_23)) (Nat.add ec76579_4939_1_453 ec76579_4939_1_466) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_877 p c P ec76579_4939_1_69 ec76579_4939_1_23 ec76579_4939_1_453 ec76579_4939_1_466 (ec76579_4939_1_1126 p c P)

private theorem ec76579_4939_1_1138 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_173 (ec76579_4939_1_722 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_173 ec76579_4939_1_233 (ec76579_4939_1_722 p c P) (ec76579_4939_1_1129 p c P)

private theorem ec76579_4939_1_1143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_138 (ec76579_4939_1_693 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_138 (ec76579_4939_1_334 P) (ec76579_4939_1_693 p c P) (ec76579_4939_1_1138 p c P)

private theorem ec76579_4939_1_1149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_110 (ec76579_4939_1_682 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_110 (ec76579_4939_1_236 p) (ec76579_4939_1_682 p c P) (ec76579_4939_1_1143 p c P)

private theorem ec76579_4939_1_1154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 ec76579_4939_1_94) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_867 p c P ec76579_4939_1_94 ec76579_4939_1_232 (ec76579_4939_1_652 p c P) (ec76579_4939_1_1149 p c P)

private theorem ec76579_4939_1_1166 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) ec76579_4939_1_27 ec76579_4939_1_444 → @Eq Real ec76579_4939_1_27 ec76579_4939_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_400 ec76579_4939_1_444) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_878 p c P ec76579_4939_1_232 ec76579_4939_1_27 ec76579_4939_1_400 ec76579_4939_1_444 (ec76579_4939_1_1154 p c P)

private theorem ec76579_4939_1_1202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec76579_4939_1_23 ec76579_4939_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_485 ec76579_4939_1_463) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1103 p c P (ec76579_4939_1_1098 p c P)

private theorem ec76579_4939_1_1203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_485 ec76579_4939_1_463) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1202 p c P ec76579_4939_1_99_q846

private theorem ec76579_4939_1_1207 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_636) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_870 p c P ec76579_4939_1_636 Bool.false (nat_lit 255) (ec76579_4939_1_1203 p c P)

private theorem ec76579_4939_1_1213 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76579_4939_1_69 ec76579_4939_1_23)) (Nat.add ec76579_4939_1_453 ec76579_4939_1_466) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1132 p c P (ec76579_4939_1_1097 p c P)

private theorem ec76579_4939_1_1215 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) ec76579_4939_1_25 ec76579_4939_1_437 → @Eq Real ec76579_4939_1_25 ec76579_4939_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_621 ec76579_4939_1_437) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_878 p c P ec76579_4939_1_139 ec76579_4939_1_25 ec76579_4939_1_621 ec76579_4939_1_437 (ec76579_4939_1_1213 p c P)

private theorem ec76579_4939_1_1225 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec76579_4939_1_27 ec76579_4939_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_400 ec76579_4939_1_444) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1166 p c P (ec76579_4939_1_1116 p c P)

private theorem ec76579_4939_1_1226 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_400 ec76579_4939_1_444) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1225 p c P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec76579_4939_1_1228 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ (nat_lit 767)) ec76579_4939_1_578) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_870 p c P ec76579_4939_1_578 Bool.false (nat_lit 767) (ec76579_4939_1_1226 p c P)

private theorem ec76579_4939_1_1230 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) ec76579_4939_1_641 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_581 ec76579_4939_1_641) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_876 p c P ec76579_4939_1_581 ec76579_4939_1_641 Bool.false Bool.false (ec76579_4939_1_1228 p c P)

private theorem ec76579_4939_1_1246 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec76579_4939_1_25 ec76579_4939_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_621 ec76579_4939_1_437) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1215 p c P (ec76579_4939_1_1128 p c P)

private theorem ec76579_4939_1_1247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_621 ec76579_4939_1_437) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1246 p c P ec76579_4939_1_157_q846

private theorem ec76579_4939_1_1249 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_683) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_870 p c P ec76579_4939_1_683 Bool.false (nat_lit 255) (ec76579_4939_1_1247 p c P)

private theorem ec76579_4939_1_1250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) ec76579_4939_1_719 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_684 ec76579_4939_1_719) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_876 p c P ec76579_4939_1_684 ec76579_4939_1_719 Bool.false Bool.false (ec76579_4939_1_1249 p c P)

private theorem ec76579_4939_1_1257 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_581 ec76579_4939_1_641) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1230 p c P (ec76579_4939_1_1207 p c P)

private theorem ec76579_4939_1_1265 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_684 ec76579_4939_1_719) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1250 p c P (ec76579_4939_1_1257 p c P)

private theorem ec76579_4939_1_1266_q846_oai :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) ec76579_4939_1_755 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_772 ec76579_4939_1_755) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_876 p c P ec76579_4939_1_772 ec76579_4939_1_755 Bool.false Bool.false (ec76579_4939_1_1265 p c P)

/-! ## Slope geometry -/

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1266_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1266_q846_oai
