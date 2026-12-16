-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19593_s841
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:13:17.733774+00:00
-- url     : https://prove2.me/submissions/2ceeb308-7111-4fd8-b465-a693dc3e0ecc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_5f.hex_ca.Def_OAIQ841OZ023
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_49.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_ae.hex_76.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19592_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

section Natural
variable (m n : ℕ)

theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
end Natural

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

namespace Engine

private theorem ec53842_1252_1_595 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec53842_1252_1_482 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_1252_1_482

private theorem ec53842_1252_1_2929 :
    @Eq Real ec53842_1252_1_923 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_1252_1_923 ec53842_1252_1_576 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_482)

private theorem ec53842_1252_1_12758 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_13502 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) (ec53842_1252_1_12669 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12758 ι ec_h0 d (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_13831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_595 (ec53842_1252_1_12669 ι ec_h0 d) (@Fintype.card_pos (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (ec53842_1252_1_12227 ι ec_h0 d) (@instNonemptyOfInhabited (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instInhabited ι d)))

private theorem ec53842_1252_1_13836 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_13831 ι ec_h0 d).1

private theorem ec53842_1252_1_13921 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) (ec53842_1252_1_13524 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13524 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12758 ι ec_h0 d (ec53842_1252_1_13524 ι ec_h0 d)

private theorem ec53842_1252_1_14033 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (y : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_13976 ι ec_h0 d) y) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13976 ι ec_h0 d) y) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_1252_1_13976 ι ec_h0 d)

private theorem ec53842_1252_1_14190 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_13976 ι ec_h0 d) (ec53842_1252_1_12205 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13976 ι ec_h0 d) (ec53842_1252_1_12205 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_14033 ι ec_h0 d (ec53842_1252_1_12205 ι ec_h0 d)

private theorem ec53842_1252_1_15353 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d)

private theorem ec53842_1252_1_15354 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2097 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d)

private theorem ec53842_1252_1_15355 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2097 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d)

private theorem ec53842_1252_1_15356 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d)

private theorem ec53842_1252_1_15358 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15349 ι ec_h0 d)

private theorem ec53842_1252_1_15361 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_15349 ι ec_h0 d)

private theorem ec53842_1252_1_15363 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_15349 ι ec_h0 d)

private theorem ec53842_1252_1_15366 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15349 ι ec_h0 d)

private theorem ec53842_1252_1_15369 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) (Nat.mul (Nat.succ n) k) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15349 ι ec_h0 d)

private theorem ec53842_1252_1_15412 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) (ec53842_1252_1_12705 ι ec_h0 d) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12705 ι ec_h0 d) y) (Nat.add k l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15363 ι ec_h0 d (ec53842_1252_1_12705 ι ec_h0 d)

private theorem ec53842_1252_1_16058 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_1650 (ec53842_1252_1_15302 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15353 ι ec_h0 d ec53842_1252_1_1650 (ec53842_1252_1_12205 ι ec_h0 d) (ec53842_1252_1_15302 ι ec_h0 d) (ec53842_1252_1_15356 ι ec_h0 d)

private theorem ec53842_1252_1_16208 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_1086 (ec53842_1252_1_15099 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15353 ι ec_h0 d ec53842_1252_1_1086 (ec53842_1252_1_13976 ι ec_h0 d) (ec53842_1252_1_15099 ι ec_h0 d) (ec53842_1252_1_16058 ι ec_h0 d)

private theorem ec53842_1252_1_16309 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d)) (ec53842_1252_1_12705 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2097 ec53842_1252_1_839) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15355 ι ec_h0 d ec53842_1252_1_839 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14900 ι ec_h0 d) (ec53842_1252_1_16208 ι ec_h0 d)

private theorem ec53842_1252_1_16310 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_839 (ec53842_1252_1_14900 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15353 ι ec_h0 d ec53842_1252_1_839 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14900 ι ec_h0 d) (ec53842_1252_1_16208 ι ec_h0 d)

private theorem ec53842_1252_1_16369 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_466 (ec53842_1252_1_14804 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15353 ι ec_h0 d ec53842_1252_1_466 ec53842_1252_1_923 (ec53842_1252_1_14804 ι ec_h0 d) (ec53842_1252_1_16310 ι ec_h0 d)

private theorem ec53842_1252_1_16419 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_121 (ec53842_1252_1_14272 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15353 ι ec_h0 d ec53842_1252_1_121 (ec53842_1252_1_13544 ι ec_h0 d) (ec53842_1252_1_14272 ι ec_h0 d) (ec53842_1252_1_16369 ι ec_h0 d)

private theorem ec53842_1252_1_19529 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2097 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15354 ι ec_h0 d

private theorem ec53842_1252_1_19536 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_1650 (ec53842_1252_1_15302 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16058 ι ec_h0 d

private theorem ec53842_1252_1_19540 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) (ec53842_1252_1_12669 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13502 ι ec_h0 d

private theorem ec53842_1252_1_19545 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2097 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15355 ι ec_h0 d

private theorem ec53842_1252_1_19546 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_121 (ec53842_1252_1_14272 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16419 ι ec_h0 d

private theorem ec53842_1252_1_19547 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15356 ι ec_h0 d

private theorem ec53842_1252_1_19548 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d)) (ec53842_1252_1_12705 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2097 ec53842_1252_1_839) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16309 ι ec_h0 d

private theorem ec53842_1252_1_19549 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_466 (ec53842_1252_1_14804 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16369 ι ec_h0 d

private theorem ec53842_1252_1_19550 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) (ec53842_1252_1_12705 ι ec_h0 d) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12705 ι ec_h0 d) y) (Nat.add k l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15412 ι ec_h0 d

private theorem ec53842_1252_1_19551 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15358 ι ec_h0 d

private theorem ec53842_1252_1_19560 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) ec53842_1252_1_839 (ec53842_1252_1_14900 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16310 ι ec_h0 d

private theorem ec53842_1252_1_19561 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15366 ι ec_h0 d

private theorem ec53842_1252_1_19562 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) (ec53842_1252_1_13524 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13524 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13921 ι ec_h0 d

private theorem ec53842_1252_1_19563 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15349 ι ec_h0 d) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15361 ι ec_h0 d

private theorem ec53842_1252_1_19564 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13836 ι ec_h0 d

private theorem ec53842_1252_1_19570 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_13976 ι ec_h0 d) (ec53842_1252_1_12205 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13976 ι ec_h0 d) (ec53842_1252_1_12205 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_14190 ι ec_h0 d

private theorem ec53842_1252_1_19571 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15349 ι ec_h0 d) (Nat.mul (Nat.succ n) k) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15369 ι ec_h0 d

private theorem ec53842_1252_1_19593_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19576 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 68) ec53842_1252_1_2097 (ec53842_1252_1_15333 ι ec_h0 d) (Nat.add ec53842_1252_1_9131 ec53842_1252_1_9631) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19576 ι ec_h0 d) (nat_lit 0) (ec53842_1252_1_2116 ec53842_1252_1_1650) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_19574 ι ec_h0 d)) (ec53842_1252_1_19529 ι ec_h0 d ec53842_1252_1_1650 (ec53842_1252_1_19576 ι ec_h0 d) (ec53842_1252_1_19533 ι ec_h0 d) (ec53842_1252_1_19547 ι ec_h0 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_19561 ι ec_h0 d ec53842_1252_1_9131 ec53842_1252_1_9631 Bool.true Bool.true (ec53842_1252_1_19561 ι ec_h0 d ec53842_1252_1_5035 ec53842_1252_1_7803 Bool.true Bool.false (ec53842_1252_1_19571 ι ec_h0 d ec53842_1252_1_4841 Bool.true (nat_lit 4) (ec53842_1252_1_19551 ι ec_h0 d ec53842_1252_1_923 (ec53842_1252_1_19556 ι ec_h0 d) ec53842_1252_1_2574 ec53842_1252_1_2872 (ec53842_1252_1_19529 ι ec_h0 d ec53842_1252_1_466 ec53842_1252_1_923 (ec53842_1252_1_19572 ι ec_h0 d) (ec53842_1252_1_19560 ι ec_h0 d)) (ec53842_1252_1_19548 ι ec_h0 d) (ec53842_1252_1_19564 ι ec_h0 d))) (ec53842_1252_1_19561 ι ec_h0 d ec53842_1252_1_3153 ec53842_1252_1_6512 Bool.false Bool.false (ec53842_1252_1_19571 ι ec_h0 d ec53842_1252_1_2824 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_19574 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 (nat_lit 0) ec53842_1252_1_2714 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_19574 ι ec_h0 d)) (ec53842_1252_1_19545 ι ec_h0 d ec53842_1252_1_466 ec53842_1252_1_923 (ec53842_1252_1_19572 ι ec_h0 d) (ec53842_1252_1_19560 ι ec_h0 d)) ec53842_1252_1_2929)) (ec53842_1252_1_19563 ι ec_h0 d (ec53842_1252_1_19528 ι ec_h0 d) (ec53842_1252_1_19539 ι ec_h0 d) ec53842_1252_1_2266 ec53842_1252_1_5431 (ec53842_1252_1_19529 ι ec_h0 d (nat_lit 1) (ec53842_1252_1_19528 ι ec_h0 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec53842_1252_1_19546 ι ec_h0 d)) (ec53842_1252_1_15363 ι ec_h0 d (ec53842_1252_1_19527 ι ec_h0 d) (ec53842_1252_1_19576 ι ec_h0 d) ec53842_1252_1_2982 ec53842_1252_1_3287 (ec53842_1252_1_19545 ι ec_h0 d ec53842_1252_1_1086 (ec53842_1252_1_19527 ι ec_h0 d) (ec53842_1252_1_19557 ι ec_h0 d) (ec53842_1252_1_19536 ι ec_h0 d)) (ec53842_1252_1_19545 ι ec_h0 d ec53842_1252_1_1650 (ec53842_1252_1_19576 ι ec_h0 d) (ec53842_1252_1_19533 ι ec_h0 d) (ec53842_1252_1_19547 ι ec_h0 d))) (ec53842_1252_1_19570 ι ec_h0 d)))) (ec53842_1252_1_19561 ι ec_h0 d ec53842_1252_1_6350 ec53842_1252_1_8192 Bool.false Bool.true (ec53842_1252_1_19563 ι ec_h0 d (ec53842_1252_1_19527 ι ec_h0 d) (ec53842_1252_1_19567 ι ec_h0 d) ec53842_1252_1_3054 ec53842_1252_1_4541 (ec53842_1252_1_19529 ι ec_h0 d ec53842_1252_1_1086 (ec53842_1252_1_19527 ι ec_h0 d) (ec53842_1252_1_19557 ι ec_h0 d) (ec53842_1252_1_19536 ι ec_h0 d)) (ec53842_1252_1_19550 ι ec_h0 d (ec53842_1252_1_19577 ι ec_h0 d) ec53842_1252_1_2872 ec53842_1252_1_2406 (ec53842_1252_1_19548 ι ec_h0 d) (ec53842_1252_1_19545 ι ec_h0 d ec53842_1252_1_121 (ec53842_1252_1_19577 ι ec_h0 d) (ec53842_1252_1_19530 ι ec_h0 d) (ec53842_1252_1_19549 ι ec_h0 d))) (ec53842_1252_1_19562 ι ec_h0 d)) (ec53842_1252_1_19561 ι ec_h0 d ec53842_1252_1_6192 ec53842_1252_1_4601 Bool.false Bool.true (ec53842_1252_1_19563 ι ec_h0 d (ec53842_1252_1_19577 ι ec_h0 d) (ec53842_1252_1_19538 ι ec_h0 d) ec53842_1252_1_2522 ec53842_1252_1_4981 (ec53842_1252_1_19529 ι ec_h0 d ec53842_1252_1_121 (ec53842_1252_1_19577 ι ec_h0 d) (ec53842_1252_1_19530 ι ec_h0 d) (ec53842_1252_1_19549 ι ec_h0 d)) (ec53842_1252_1_19550 ι ec_h0 d (ec53842_1252_1_19556 ι ec_h0 d) ec53842_1252_1_2872 ec53842_1252_1_2872 (ec53842_1252_1_19548 ι ec_h0 d) (ec53842_1252_1_19548 ι ec_h0 d)) (ec53842_1252_1_19540 ι ec_h0 d)) (ec53842_1252_1_19551 ι ec_h0 d (ec53842_1252_1_19541 ι ec_h0 d) (ec53842_1252_1_19528 ι ec_h0 d) ec53842_1252_1_3004 ec53842_1252_1_2242 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_19574 ι ec_h0 d) (ec53842_1252_1_19556 ι ec_h0 d) ec53842_1252_1_2774 (nat_lit 8) (ec53842_1252_1_19529 ι ec_h0 d ec53842_1252_1_839 (ec53842_1252_1_19556 ι ec_h0 d) (ec53842_1252_1_14900 ι ec_h0 d) (ec53842_1252_1_16208 ι ec_h0 d))) (ec53842_1252_1_19545 ι ec_h0 d (nat_lit 1) (ec53842_1252_1_19528 ι ec_h0 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec53842_1252_1_19546 ι ec_h0 d)) (ec53842_1252_1_19592_s841 ι ec_h0 C c S k genericMarker d s hs h)))))

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19593_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19593_s841_oai
