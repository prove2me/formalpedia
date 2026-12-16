-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19159_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:24:09.069724+00:00
-- url     : https://prove2.me/submissions/e85b79d1-d886-4887-8bf5-de013e1c795a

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
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_55.hex_b1.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19109_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

section Natural
variable (m n : ℕ)

theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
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

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec53842_1252_1_13540 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13420 ι ec_h0 C c d)) ec53842_1252_1_354) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354

private theorem ec53842_1252_1_13795 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_13837 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (ec53842_1252_1_13795 ι ec_h0 C c d).2.1

private theorem ec53842_1252_1_14813 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13580 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13613 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_13580 ι ec_h0 C c d) (ec53842_1252_1_13613 ι ec_h0 C c d) (ec53842_1252_1_13540 ι ec_h0 C c d)

private theorem ec53842_1252_1_15334 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 435213295061266502917818636) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 435213295061266502917818636) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2683 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15336 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 435213295061266502917818636) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 435213295061266502917818636) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2683 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15337 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 435213295061266502917818636) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 435213295061266502917818636) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15339 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15340 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15341 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15342 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15343 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15344 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15345 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15346 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15359 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) ec53842_1252_1_2978 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576)) (Nat.mul n ec53842_1252_1_2978) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15340 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_2978

private theorem ec53842_1252_1_16057 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_2396 (ec53842_1252_1_15299 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_2396 (ec53842_1252_1_12169 k) (ec53842_1252_1_15299 ι ec_h0 C c k d s) (ec53842_1252_1_15339 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16199 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_2253 (ec53842_1252_1_15276 ι ec_h0 C c d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_2253 (ec53842_1252_1_11895 k) (ec53842_1252_1_15276 ι ec_h0 C c d s) (ec53842_1252_1_16057 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16318 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_1849 (ec53842_1252_1_15085 ι ec_h0 C c d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_1849 (ec53842_1252_1_13659 ι ec_h0 C c d) (ec53842_1252_1_15085 ι ec_h0 C c d s) (ec53842_1252_1_16199 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16376 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_1534 (ec53842_1252_1_14963 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_1534 (ec53842_1252_1_11878 s) (ec53842_1252_1_14963 ι ec_h0 C c d) (ec53842_1252_1_16318 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16377 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) (ec53842_1252_1_11878 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2683 ec53842_1252_1_1534) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15336 ι ec_h0 C c k d s ec53842_1252_1_1534 (ec53842_1252_1_11878 s) (ec53842_1252_1_14963 ι ec_h0 C c d) (ec53842_1252_1_16318 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16428 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_1197 (ec53842_1252_1_14532 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_1197 (ec53842_1252_1_13604 ι ec_h0 C c d) (ec53842_1252_1_14532 ι ec_h0 C c d) (ec53842_1252_1_16376 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16456 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_848 (ec53842_1252_1_13723 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_848 (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_13723 ι ec_h0 d) (ec53842_1252_1_16428 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16471 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_358 (ec53842_1252_1_13547 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_358 ec53842_1252_1_2813 (ec53842_1252_1_13547 ι ec_h0 d) (ec53842_1252_1_16456 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16485 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2683 ec53842_1252_1_270) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15336 ι ec_h0 C c k d s ec53842_1252_1_270 ec53842_1252_1_576 (ec53842_1252_1_13307 ι ec_h0 d) (ec53842_1252_1_16471 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16486 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2683 ec53842_1252_1_270) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15334 ι ec_h0 C c k d s ec53842_1252_1_270 ec53842_1252_1_576 (ec53842_1252_1_13307 ι ec_h0 d) (ec53842_1252_1_16471 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16863 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5698 ec53842_1252_1_8957) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15342 ι ec_h0 C c k d s ec53842_1252_1_5698 ec53842_1252_1_8957 Bool.true Bool.false (ec53842_1252_1_15343 ι ec_h0 C c k d s ec53842_1252_1_998 ec53842_1252_1_3016 ec53842_1252_1_3331 ec53842_1252_1_3406 (ec53842_1252_1_15359 ι ec_h0 C c k d s (nat_lit 69) (ec53842_1252_1_16486 ι ec_h0 C c k d s)) (ec53842_1252_1_15346 ι ec_h0 C c k d s ec53842_1252_1_2813 ec53842_1252_1_3241 (nat_lit 100) (ec53842_1252_1_15336 ι ec_h0 C c k d s ec53842_1252_1_358 ec53842_1252_1_2813 (ec53842_1252_1_13547 ι ec_h0 d) (ec53842_1252_1_16456 ι ec_h0 C c k d s))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1) (ec53842_1252_1_15342 ι ec_h0 C c k d s ec53842_1252_1_6401 ec53842_1252_1_6297 Bool.false Bool.false (ec53842_1252_1_15345 ι ec_h0 C c k d s ec53842_1252_1_6190 Bool.false (nat_lit 9) (ec53842_1252_1_15344 ι ec_h0 C c k d s (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_13659 ι ec_h0 C c d) ec53842_1252_1_3511 ec53842_1252_1_4026 (ec53842_1252_1_15334 ι ec_h0 C c k d s ec53842_1252_1_848 (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_13723 ι ec_h0 d) (ec53842_1252_1_16428 ι ec_h0 C c k d s)) (ec53842_1252_1_15336 ι ec_h0 C c k d s ec53842_1252_1_1849 (ec53842_1252_1_13659 ι ec_h0 C c d) (ec53842_1252_1_15085 ι ec_h0 C c d s) (ec53842_1252_1_16199 ι ec_h0 C c k d s)) (ec53842_1252_1_14813 ι ec_h0 C c d))) (ec53842_1252_1_15345 ι ec_h0 C c k d s ec53842_1252_1_6133 Bool.false (nat_lit 9) (ec53842_1252_1_15344 ι ec_h0 C c k d s (ec53842_1252_1_13667 ι ec_h0 C c d) (ec53842_1252_1_13694 ι ec_h0 C c d) ec53842_1252_1_3828 ec53842_1252_1_3465 (ec53842_1252_1_15340 ι ec_h0 C c k d s (ec53842_1252_1_13604 ι ec_h0 C c d) ec53842_1252_1_3660 (nat_lit 10) (ec53842_1252_1_15334 ι ec_h0 C c k d s ec53842_1252_1_1197 (ec53842_1252_1_13604 ι ec_h0 C c d) (ec53842_1252_1_14532 ι ec_h0 C c d) (ec53842_1252_1_16376 ι ec_h0 C c k d s))) (ec53842_1252_1_15336 ι ec_h0 C c k d s ec53842_1252_1_848 (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_13723 ι ec_h0 d) (ec53842_1252_1_16428 ι ec_h0 C c k d s)) (ec53842_1252_1_13837 ι ec_h0 C c d))))

private theorem ec53842_1252_1_19114 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_4135 ec53842_1252_1_3914) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15341 ι ec_h0 C c k d s (ec53842_1252_1_13659 ι ec_h0 C c d) (ec53842_1252_1_11878 s) ec53842_1252_1_4135 ec53842_1252_1_3914 (ec53842_1252_1_15334 ι ec_h0 C c k d s ec53842_1252_1_1849 (ec53842_1252_1_13659 ι ec_h0 C c d) (ec53842_1252_1_15085 ι ec_h0 C c d s) (ec53842_1252_1_16199 ι ec_h0 C c k d s)) (ec53842_1252_1_16377 ι ec_h0 C c k d s) (ec53842_1252_1_19109_s841 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_19115 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_1252_1_6470) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15345 ι ec_h0 C c k d s ec53842_1252_1_6470 Bool.false (nat_lit 9) (ec53842_1252_1_19114 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_19116 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) ec53842_1252_1_3568 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6643 ec53842_1252_1_3568) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15342 ι ec_h0 C c k d s ec53842_1252_1_6643 ec53842_1252_1_3568 Bool.false Bool.true (ec53842_1252_1_19115 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_19120 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6643 ec53842_1252_1_3568) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_19116 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_15345 ι ec_h0 C c k d s ec53842_1252_1_3282 Bool.true (nat_lit 108803323765316625629184068) (ec53842_1252_1_15343 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_2983 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)) (ec53842_1252_1_16485 ι ec_h0 C c k d s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec53842_1252_1_19121 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) ec53842_1252_1_9906 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8089 ec53842_1252_1_9906) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15342 ι ec_h0 C c k d s ec53842_1252_1_8089 ec53842_1252_1_9906 Bool.true Bool.true (ec53842_1252_1_19120 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_19158 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8089 ec53842_1252_1_9906) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_19121 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_16863 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_19159_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) ec53842_1252_1_11093 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10744 ec53842_1252_1_11093) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15342 ι ec_h0 C c k d s ec53842_1252_1_10744 ec53842_1252_1_11093 Bool.true Bool.true (ec53842_1252_1_19158 ι ec_h0 C c S k genericMarker d s hs)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19159_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19159_s841_oai
