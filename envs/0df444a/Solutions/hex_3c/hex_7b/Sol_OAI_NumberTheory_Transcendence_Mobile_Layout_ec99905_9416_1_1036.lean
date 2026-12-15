-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1036
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:45:39.997375+00:00
-- url     : https://prove2.me/submissions/41d63c49-3b3d-4a9b-92a9-fdea644c9d70

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_a8.hex_9c.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_909
import Theorems.hex_26.hex_af.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_9416_1_18 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0

private theorem ec99905_9416_1_254 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9416_1_249)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9416_1_249)) ec99905_9416_1_249) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec99905_9416_1_249

private theorem ec99905_9416_1_257 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9416_1_249)) ec99905_9416_1_249 :=
  ec99905_9416_1_254.2

private theorem ec99905_9416_1_258 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9416_1_249) :=
  ec99905_9416_1_254.1

private theorem ec99905_9416_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_62 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_9416_1_256 (ec99905_9416_1_62 e) (ec99905_9416_1_18 e ec_h0) ec99905_9416_1_258

private theorem ec99905_9416_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_222 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a)

private theorem ec99905_9416_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a) ec99905_9416_1_222 (ec99905_9416_1_774 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a)

private theorem ec99905_9416_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_222 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a)

private theorem ec99905_9416_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17120) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a)

private theorem ec99905_9416_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_786 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_786 e a) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9416_1_786 e a)

private theorem ec99905_9416_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_786 e a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_786 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9416_1_786 e a)

private theorem ec99905_9416_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_786 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_786 e a) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9416_1_786 e a)

private theorem ec99905_9416_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9416_1_786 e a)

private theorem ec99905_9416_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9416_1_786 e a)

private theorem ec99905_9416_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_786 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_786 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9416_1_786 e a)

private theorem ec99905_9416_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_786 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_786 e a) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9416_1_786 e a)

private theorem ec99905_9416_1_873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a) ec99905_9416_1_212 (ec99905_9416_1_752 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_787 e a ec99905_9416_1_212 (ec99905_9416_1_403 e a) (ec99905_9416_1_752 e a) (ec99905_9416_1_784 e a)

private theorem ec99905_9416_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a) ec99905_9416_1_198 (ec99905_9416_1_730 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_787 e a ec99905_9416_1_198 ec99905_9416_1_249 (ec99905_9416_1_730 e a) (ec99905_9416_1_873 e a)

private theorem ec99905_9416_1_907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a) ec99905_9416_1_176 (ec99905_9416_1_670 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_787 e a ec99905_9416_1_176 ec99905_9416_1_268 (ec99905_9416_1_670 e a) (ec99905_9416_1_895 e a)

private theorem ec99905_9416_1_912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a) ec99905_9416_1_83 (ec99905_9416_1_524 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_787 e a ec99905_9416_1_83 ec99905_9416_1_262 (ec99905_9416_1_524 e a) (ec99905_9416_1_909 e a)

private theorem ec99905_9416_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a) ec99905_9416_1_35 (ec99905_9416_1_468 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_787 e a ec99905_9416_1_35 (ec99905_9416_1_0 a) (ec99905_9416_1_468 e) (ec99905_9416_1_912 e a)

private theorem ec99905_9416_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17120) ec99905_9416_1_222 (ec99905_9416_1_774 e a)) ec99905_9416_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_222 ec99905_9416_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_783 e a ec99905_9416_1_17 ec99905_9416_1_63 (ec99905_9416_1_364 e) (ec99905_9416_1_915 e a)

private theorem ec99905_9416_1_1032 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) (Nat.add ec99905_9416_1_649 ec99905_9416_1_713) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (a : Real) ↦ ec99905_9416_1_792 e a ec99905_9416_1_649 ec99905_9416_1_713 Bool.true Bool.true (ec99905_9416_1_792 e a ec99905_9416_1_567 ec99905_9416_1_317 Bool.false Bool.true (ec99905_9416_1_791 e a ec99905_9416_1_550 Bool.false (nat_lit 39) (ec99905_9416_1_794 e a ec99905_9416_1_268 (ec99905_9416_1_92 e) ec99905_9416_1_342 ec99905_9416_1_336 (ec99905_9416_1_785 e a ec99905_9416_1_176 ec99905_9416_1_268 (ec99905_9416_1_670 e a) (ec99905_9416_1_895 e a)) (ec99905_9416_1_783 e a ec99905_9416_1_121 (ec99905_9416_1_92 e) (ec99905_9416_1_641 e a) (ec99905_9416_1_907 e a)) (ec99905_9416_1_526 e ec_h0))) (ec99905_9416_1_791 e a ec99905_9416_1_281 Bool.true (nat_lit 3929) (ec99905_9416_1_788 e a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9416_1_63 (nat_lit 0) ec99905_9416_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9416_1_786 e a)) (ec99905_9416_1_918 e a) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec99905_9416_1_792 e a ec99905_9416_1_521 ec99905_9416_1_580 Bool.true Bool.false (ec99905_9416_1_788 e a ec99905_9416_1_291 ec99905_9416_1_101 ec99905_9416_1_335 ec99905_9416_1_277 (ec99905_9416_1_793 e a ec99905_9416_1_262 ec99905_9416_1_305 (nat_lit 100) (ec99905_9416_1_785 e a ec99905_9416_1_83 ec99905_9416_1_262 (ec99905_9416_1_524 e a) (ec99905_9416_1_909 e a))) (ec99905_9416_1_789 e a ec99905_9416_1_63 ec99905_9416_1_260 (nat_lit 70) (ec99905_9416_1_918 e a)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec99905_9416_1_791 e a ec99905_9416_1_568 Bool.false (nat_lit 39) (ec99905_9416_1_790 e a ec99905_9416_1_249 ec99905_9416_1_268 ec99905_9416_1_365 ec99905_9416_1_341 (ec99905_9416_1_785 e a ec99905_9416_1_198 ec99905_9416_1_249 (ec99905_9416_1_730 e a) (ec99905_9416_1_873 e a)) (ec99905_9416_1_783 e a ec99905_9416_1_176 ec99905_9416_1_268 (ec99905_9416_1_670 e a) (ec99905_9416_1_895 e a)) ec99905_9416_1_257)))

private theorem ec99905_9416_1_1036_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) ec99905_9416_1_804 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_786 e a) (Nat.add ec99905_9416_1_770 ec99905_9416_1_804) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (a : Real) ↦ ec99905_9416_1_792 e a ec99905_9416_1_770 ec99905_9416_1_804 Bool.true Bool.false (ec99905_9416_1_1032 e ec_h0 a)

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1036_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1036_oai
