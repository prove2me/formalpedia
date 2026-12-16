-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1150_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:03:54.522982+00:00
-- url     : https://prove2.me/submissions/1914a82f-809c-47f3-8004-876c32a2100b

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
import Definitions.hex_65.hex_3c.Def_OAIQ841OZ019
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_a2.hex_18.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_231_s841
import Theorems.hex_e5.hex_d7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_373_s841
import Theorems.hex_60.hex_73.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_526_s841
import Theorems.hex_91.hex_78.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_849_s841
import Theorems.hex_4d.hex_8b.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_914_s841
import Theorems.hex_aa.hex_d6.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_929_s841
import Theorems.hex_ea.hex_e3.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_941_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec99905_9416_1_254 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9416_1_249)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9416_1_249)) ec99905_9416_1_249) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_9416_1_249

private theorem ec99905_9416_1_257 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9416_1_249)) ec99905_9416_1_249 :=
  ec99905_9416_1_254.2

private theorem ec99905_9416_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_300 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a)

private theorem ec99905_9416_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9416_1_300 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a)

private theorem ec99905_9416_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) ec99905_9416_1_300 (ec99905_9416_1_840 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a)

private theorem ec99905_9416_1_848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a)

private theorem ec99905_9416_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_9416_1_847 e a)

private theorem ec99905_9416_1_852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_847 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_847 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_9416_1_847 e a)

private theorem ec99905_9416_1_853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_847 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_847 e a) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_9416_1_847 e a)

private theorem ec99905_9416_1_854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_9416_1_847 e a)

private theorem ec99905_9416_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_847 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_847 e a) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_9416_1_847 e a)

private theorem ec99905_9416_1_856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_847 e a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9416_1_847 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_9416_1_847 e a)

private theorem ec99905_9416_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) ec99905_9416_1_273 (ec99905_9416_1_805 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_848 e a ec99905_9416_1_273 (ec99905_9416_1_403 e a) (ec99905_9416_1_805 e a) (ec99905_9416_1_846 e a)

private theorem ec99905_9416_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) ec99905_9416_1_264 (ec99905_9416_1_799 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_848 e a ec99905_9416_1_264 (ec99905_9416_1_32 e) (ec99905_9416_1_799 e a) (ec99905_9416_1_894 e a)

private theorem ec99905_9416_1_923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) ec99905_9416_1_219 (ec99905_9416_1_761 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_848 e a ec99905_9416_1_219 (ec99905_9416_1_250 e) (ec99905_9416_1_761 e a) (ec99905_9416_1_914_s841 e a)

private theorem ec99905_9416_1_933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) ec99905_9416_1_189 (ec99905_9416_1_716 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_848 e a ec99905_9416_1_189 (ec99905_9416_1_151 e) (ec99905_9416_1_716 e a) (ec99905_9416_1_929_s841 e a)

private theorem ec99905_9416_1_939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) ec99905_9416_1_172 (ec99905_9416_1_665 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_848 e a ec99905_9416_1_172 (ec99905_9416_1_92 e) (ec99905_9416_1_665 e a) (ec99905_9416_1_933 e a)

private theorem ec99905_9416_1_940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a)) (ec99905_9416_1_92 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_300 ec99905_9416_1_172) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_844 e a ec99905_9416_1_172 (ec99905_9416_1_92 e) (ec99905_9416_1_665 e a) (ec99905_9416_1_933 e a)

private theorem ec99905_9416_1_942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) ec99905_9416_1_85 (ec99905_9416_1_516 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_848 e a ec99905_9416_1_85 (ec99905_9416_1_29 e) (ec99905_9416_1_516 e a) (ec99905_9416_1_941_s841 e a)

private theorem ec99905_9416_1_944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) ec99905_9416_1_43 (ec99905_9416_1_461 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_848 e a ec99905_9416_1_43 (ec99905_9416_1_0 a) (ec99905_9416_1_461 e) (ec99905_9416_1_942 e a)

private theorem ec99905_9416_1_945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a)) ec99905_9416_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9416_1_300 ec99905_9416_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_844 e a ec99905_9416_1_8 ec99905_9416_1_63 (ec99905_9416_1_360 e) (ec99905_9416_1_944 e a)

private theorem ec99905_9416_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23400) ec99905_9416_1_300 (ec99905_9416_1_840 e a) ec99905_9416_1_8 (ec99905_9416_1_360 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_848 e a ec99905_9416_1_8 ec99905_9416_1_63 (ec99905_9416_1_360 e) (ec99905_9416_1_944 e a)

private theorem ec99905_9416_1_954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) ec99905_9416_1_615 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_636 ec99905_9416_1_615) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_854 e a ec99905_9416_1_636 ec99905_9416_1_615 Bool.false Bool.false (ec99905_9416_1_850 e a ec99905_9416_1_630 Bool.false (nat_lit 49) (ec99905_9416_1_853 e a ec99905_9416_1_99 ec99905_9416_1_249 ec99905_9416_1_370 ec99905_9416_1_498 (ec99905_9416_1_852 e a ec99905_9416_1_63 ec99905_9416_1_348 (nat_lit 100) (ec99905_9416_1_845 e a ec99905_9416_1_8 ec99905_9416_1_63 (ec99905_9416_1_360 e) (ec99905_9416_1_944 e a))) (ec99905_9416_1_844 e a ec99905_9416_1_247 ec99905_9416_1_249 (ec99905_9416_1_777 e a) (ec99905_9416_1_908 e a)) ec99905_9416_1_373_s841))

private theorem ec99905_9416_1_979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @Eq Real (ec99905_9416_1_298 e) (ec99905_9416_1_146 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_437 ec99905_9416_1_328) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_853 e a (ec99905_9416_1_146 e) (ec99905_9416_1_298 e) ec99905_9416_1_437 ec99905_9416_1_328 (ec99905_9416_1_852 e a (ec99905_9416_1_92 e) ec99905_9416_1_431 (nat_lit 2) (ec99905_9416_1_845 e a ec99905_9416_1_172 (ec99905_9416_1_92 e) (ec99905_9416_1_665 e a) (ec99905_9416_1_933 e a))) (ec99905_9416_1_844 e a (nat_lit 1) (ec99905_9416_1_298 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23400)) (ec99905_9416_1_946 e a))

private theorem ec99905_9416_1_980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_437 ec99905_9416_1_328) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_979 e a (ec99905_9416_1_231_s841 e)

private theorem ec99905_9416_1_987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.mul (Nat.succ (nat_lit 49)) ec99905_9416_1_602) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_850 e a ec99905_9416_1_602 Bool.false (nat_lit 49) (ec99905_9416_1_980 e a)

private theorem ec99905_9416_1_988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @LT.lt Real Real.instLT ec99905_9416_1_291 ec99905_9416_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_425 ec99905_9416_1_376) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_855 e a ec99905_9416_1_291 ec99905_9416_1_101 ec99905_9416_1_425 ec99905_9416_1_376 (ec99905_9416_1_852 e a ec99905_9416_1_262 ec99905_9416_1_415 (nat_lit 100) (ec99905_9416_1_845 e a ec99905_9416_1_123 ec99905_9416_1_262 (ec99905_9416_1_584 e a) (ec99905_9416_1_939 e a))) (ec99905_9416_1_856 e a ec99905_9416_1_63 ec99905_9416_1_349 (nat_lit 70) (ec99905_9416_1_945 e a))

private theorem ec99905_9416_1_989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_425 ec99905_9416_1_376) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_988 e a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_9416_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.mul (Nat.succ (nat_lit 2)) ec99905_9416_1_610) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_850 e a ec99905_9416_1_610 Bool.true (nat_lit 2) (ec99905_9416_1_989 e a)

private theorem ec99905_9416_1_1061 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_404 ec99905_9416_1_620) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_854 e a ec99905_9416_1_404 ec99905_9416_1_620 Bool.true Bool.true (ec99905_9416_1_850 e a ec99905_9416_1_368 Bool.true (nat_lit 4789) (ec99905_9416_1_855 e a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9416_1_63 (nat_lit 0) ec99905_9416_1_349 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_9416_1_847 e a)) (ec99905_9416_1_945 e a) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_9416_1_993 e a)

private theorem ec99905_9416_1_1076 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_636 ec99905_9416_1_615) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_954 e a (ec99905_9416_1_987 e a)

private theorem ec99905_9416_1_1105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_644 ec99905_9416_1_696) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (a : Real) ↦ ec99905_9416_1_854 e a ec99905_9416_1_644 ec99905_9416_1_696 Bool.false Bool.true (ec99905_9416_1_850 e a ec99905_9416_1_632 Bool.false (nat_lit 49) (ec99905_9416_1_849_s841 e a ec99905_9416_1_268 (ec99905_9416_1_92 e) ec99905_9416_1_458 ec99905_9416_1_422 (ec99905_9416_1_845 e a ec99905_9416_1_201 ec99905_9416_1_268 (ec99905_9416_1_738 e a) (ec99905_9416_1_923 e a)) (ec99905_9416_1_940 e a) (ec99905_9416_1_526_s841 e ec_h0))) (ec99905_9416_1_1061 e a)

private theorem ec99905_9416_1_1106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_652 ec99905_9416_1_744) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_854 e a ec99905_9416_1_652 ec99905_9416_1_744 Bool.false Bool.false (ec99905_9416_1_850 e a ec99905_9416_1_648 Bool.false (nat_lit 49) (ec99905_9416_1_853 e a ec99905_9416_1_249 ec99905_9416_1_268 ec99905_9416_1_496 ec99905_9416_1_467 (ec99905_9416_1_845 e a ec99905_9416_1_247 ec99905_9416_1_249 (ec99905_9416_1_777 e a) (ec99905_9416_1_908 e a)) (ec99905_9416_1_844 e a ec99905_9416_1_201 ec99905_9416_1_268 (ec99905_9416_1_738 e a) (ec99905_9416_1_923 e a)) ec99905_9416_1_257)) (ec99905_9416_1_1076 e a)

private theorem ec99905_9416_1_1108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) ec99905_9416_1_796 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_764 ec99905_9416_1_796) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (a : Real) ↦ ec99905_9416_1_854 e a ec99905_9416_1_764 ec99905_9416_1_796 Bool.true Bool.false (ec99905_9416_1_1105 e ec_h0 a)

private theorem ec99905_9416_1_1148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_764 ec99905_9416_1_796) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (a : Real) ↦ ec99905_9416_1_1108 e ec_h0 a (ec99905_9416_1_1106 e a)

private theorem ec99905_9416_1_1150_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (a : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) ec99905_9416_1_871 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9416_1_847 e a) (Nat.add ec99905_9416_1_860 ec99905_9416_1_871) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (a : Real) ↦ ec99905_9416_1_854 e a ec99905_9416_1_860 ec99905_9416_1_871 Bool.true Bool.false (ec99905_9416_1_1148 e ec_h0 a)

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1150_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1150_s841_oai
