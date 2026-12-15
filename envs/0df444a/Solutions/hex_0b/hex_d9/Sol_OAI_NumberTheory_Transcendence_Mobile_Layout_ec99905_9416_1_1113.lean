-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1113
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:45:47.996795+00:00
-- url     : https://prove2.me/submissions/81140f0d-6e0d-4334-9f64-20a44daa84aa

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
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_f2.hex_04.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_920
import Theorems.hex_1a.hex_69.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_921
import Theorems.hex_21.hex_a4.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_924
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

private theorem ec99905_9416_1_373 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_9416_1_249) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_9416_1_63)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99905_9416_1_249 ec99905_9416_1_63 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec99905_9416_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_9416_1_256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9416_1_62 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec99905_9416_1_256 (ec99905_9416_1_62 e) (ec99905_9416_1_18 e ec_h0) ec99905_9416_1_258

private theorem ec99905_9416_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_265 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a)

private theorem ec99905_9416_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_265 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a)

private theorem ec99905_9416_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a)

private theorem ec99905_9416_1_813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_265 (ec99905_9416_1_802 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a)

private theorem ec99905_9416_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_809 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_809 e a) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99905_9416_1_809 e a)

private theorem ec99905_9416_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_809 e a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_809 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99905_9416_1_809 e a)

private theorem ec99905_9416_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_809 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_809 e a) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99905_9416_1_809 e a)

private theorem ec99905_9416_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99905_9416_1_809 e a)

private theorem ec99905_9416_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_809 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_809 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99905_9416_1_809 e a)

private theorem ec99905_9416_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_809 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_809 e a) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99905_9416_1_809 e a)

private theorem ec99905_9416_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99905_9416_1_809 e a)

private theorem ec99905_9416_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_252 (ec99905_9416_1_776 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_812 e a ec99905_9416_1_252 (ec99905_9416_1_403 e a) (ec99905_9416_1_776 e a) (ec99905_9416_1_813 e a)

private theorem ec99905_9416_1_905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_220 (ec99905_9416_1_760 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_812 e a ec99905_9416_1_220 ec99905_9416_1_249 (ec99905_9416_1_760 e a) (ec99905_9416_1_892 e a)

private theorem ec99905_9416_1_925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_133 (ec99905_9416_1_583 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_812 e a ec99905_9416_1_133 ec99905_9416_1_262 (ec99905_9416_1_583 e a) (ec99905_9416_1_921 e a)

private theorem ec99905_9416_1_928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_67 (ec99905_9416_1_518 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_812 e a ec99905_9416_1_67 (ec99905_9416_1_29 e) (ec99905_9416_1_518 e a) (ec99905_9416_1_925 e a)

private theorem ec99905_9416_1_931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_44 (ec99905_9416_1_464 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_812 e a ec99905_9416_1_44 (ec99905_9416_1_0 a) (ec99905_9416_1_464 e) (ec99905_9416_1_928 e a)

private theorem ec99905_9416_1_935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a)) ec99905_9416_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_265 ec99905_9416_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_811 e a ec99905_9416_1_20 ec99905_9416_1_63 (ec99905_9416_1_361 e) (ec99905_9416_1_931 e a)

private theorem ec99905_9416_1_963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.add ec99905_9416_1_624 ec99905_9416_1_356) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (a : Real) ↦ ec99905_9416_1_820 e a ec99905_9416_1_624 ec99905_9416_1_356 Bool.false Bool.true (ec99905_9416_1_817 e a ec99905_9416_1_616 Bool.false (nat_lit 49) (ec99905_9416_1_819 e a ec99905_9416_1_268 (ec99905_9416_1_92 e) ec99905_9416_1_423 ec99905_9416_1_397 (ec99905_9416_1_810 e a ec99905_9416_1_206 ec99905_9416_1_268 (ec99905_9416_1_739 e a) (ec99905_9416_1_905 e a)) (ec99905_9416_1_920 e a) (ec99905_9416_1_526 e ec_h0))) (ec99905_9416_1_817 e a ec99905_9416_1_320 Bool.true (nat_lit 4789) (ec99905_9416_1_816 e a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9416_1_63 (nat_lit 0) ec99905_9416_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99905_9416_1_809 e a)) (ec99905_9416_1_935 e a) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec99905_9416_1_965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.add ec99905_9416_1_637 ec99905_9416_1_614) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_820 e a ec99905_9416_1_637 ec99905_9416_1_614 Bool.false Bool.false (ec99905_9416_1_817 e a ec99905_9416_1_626 Bool.false (nat_lit 49) (ec99905_9416_1_814 e a ec99905_9416_1_249 ec99905_9416_1_268 ec99905_9416_1_444 ec99905_9416_1_428 (ec99905_9416_1_810 e a ec99905_9416_1_220 ec99905_9416_1_249 (ec99905_9416_1_760 e a) (ec99905_9416_1_892 e a)) (ec99905_9416_1_811 e a ec99905_9416_1_206 ec99905_9416_1_268 (ec99905_9416_1_739 e a) (ec99905_9416_1_905 e a)) ec99905_9416_1_257)) (ec99905_9416_1_817 e a ec99905_9416_1_605 Bool.false (nat_lit 49) (ec99905_9416_1_814 e a ec99905_9416_1_99 ec99905_9416_1_249 ec99905_9416_1_322 ec99905_9416_1_447 (ec99905_9416_1_818 e a ec99905_9416_1_63 ec99905_9416_1_303 (nat_lit 100) (ec99905_9416_1_810 e a ec99905_9416_1_20 ec99905_9416_1_63 (ec99905_9416_1_361 e) (ec99905_9416_1_931 e a))) (ec99905_9416_1_811 e a ec99905_9416_1_220 ec99905_9416_1_249 (ec99905_9416_1_760 e a) (ec99905_9416_1_892 e a)) ec99905_9416_1_373))

private theorem ec99905_9416_1_970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) ec99905_9416_1_773 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.add ec99905_9416_1_682 ec99905_9416_1_773) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (a : Real) ↦ ec99905_9416_1_820 e a ec99905_9416_1_682 ec99905_9416_1_773 Bool.true Bool.true (ec99905_9416_1_963 e ec_h0 a)

private theorem ec99905_9416_1_1059 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.add ec99905_9416_1_582 ec99905_9416_1_743) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_820 e a ec99905_9416_1_582 ec99905_9416_1_743 Bool.true Bool.false (ec99905_9416_1_817 e a ec99905_9416_1_572 Bool.true (nat_lit 2) (ec99905_9416_1_816 e a ec99905_9416_1_291 ec99905_9416_1_101 ec99905_9416_1_396 ec99905_9416_1_331 (ec99905_9416_1_818 e a ec99905_9416_1_262 ec99905_9416_1_382 (nat_lit 100) (ec99905_9416_1_924 e a)) (ec99905_9416_1_815 e a ec99905_9416_1_63 ec99905_9416_1_299 (nat_lit 70) (ec99905_9416_1_935 e a)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec99905_9416_1_965 e a)

private theorem ec99905_9416_1_1111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.add ec99905_9416_1_682 ec99905_9416_1_773) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (a : Real) ↦ ec99905_9416_1_970 e ec_h0 a (ec99905_9416_1_1059 e a)

private theorem ec99905_9416_1_1113_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) ec99905_9416_1_843 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_809 e a) (Nat.add ec99905_9416_1_838 ec99905_9416_1_843) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (a : Real) ↦ ec99905_9416_1_820 e a ec99905_9416_1_838 ec99905_9416_1_843 Bool.true Bool.false (ec99905_9416_1_1111 e ec_h0 a)

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1113_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1113_oai
