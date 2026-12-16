-- Prove2me | Definitions.hex_f6.hex_60.Def_OAIQ844VE061
-- name    : OAIQ844VE061
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:06:40.303178+00:00
-- url     : https://prove2.me/theorems/f660e37c-f9a0-5b7b-98ce-182146a20eb8
-- title:
--   Definitions bundle OAIQ844VE061 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 391 declarations of OpenAI's Lean: 303 definitions, 2 inductive types or structures and 86 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_123`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_186`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_196`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_198`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_199` and 265 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_BasePowers`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/BasePowers.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_TargetSplitting`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetSplitting.lean), [`EffectiveVojta_Obstruction_JetAgreement`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/JetAgreement.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean), [`Transcendence_Shared_PolyAction_Bounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/PolyAction/Bounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE023`, `OAIQ844VE027`, `OAIQ844VE028`, `OAIQ844VE031`, `OAIQ844VE032`, `OAIQ844VE033`, `OAIQ844VE034`, `OAIQ844VE036` and `OAIQ844VE039` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE091`, `OAIQ844VE092`, `OAIQ844VE093`, `OAIQ844VE094`, `OAIQ844VE097` and `OAIQ844VE098`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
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
import Mathlib.NumberTheory.Chebyshev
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
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6f.hex_3b.Def_OAIQ844VE023
import Definitions.hex_a4.hex_37.Def_OAIQ844VE027
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031
import Definitions.hex_ae.hex_ab.Def_OAIQ844VE032
import Definitions.hex_f9.hex_10.Def_OAIQ844VE033
import Definitions.hex_72.hex_a2.Def_OAIQ844VE034
import Definitions.hex_3d.hex_1f.Def_OAIQ844VE036
import Definitions.hex_1d.hex_8d.Def_OAIQ844VE039

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_BasePowers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jets of base powers

At integer centers, high Frobenius powers in the base slots have constant jets.
-/

section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial

variable (p s : ℕ) {ι : Type}

lemma deg_basePower_of_weight [NeZero s] (w : ι × Fin s → ℝ) (i : ι) :
    Deg w (lastWeight p s * w (i, 0)) (basePower p s i) :=
  (Deg.X le_rfl).pow _

lemma deg_basePower [NeZero s] (i : ι) :
    Deg (wt p) (lastWeight p s) (basePower p s i) := by
  simpa [wt] using deg_basePower_of_weight p s (wt p) i

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

theorem intNEq (a b : ℤ) (h : ¬a = b) :
    ((a : ℝ) ≤ b → RealTerm.add a 1 ≤ b) ∧ ((b : ℝ) ≤ a → RealTerm.add b 1 ≤ a) := by
  constructor
  · intro g
    exact (intLt a b (lt_of_le_of_ne (by exact_mod_cast g) h)).2
  · intro g
    exact (intLt b a (lt_of_le_of_ne (by exact_mod_cast g) (Ne.symm h))).2

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_PolyAction_Bounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Norm

variable [SeminormedCommRing R]

variable [NormOneClass R]

lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)

end Norm

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

variable {A D κ H c B K : ℝ}

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

lemma cut_nonneg : 0 ≤ cut A := g.Apos.le.trans cut_ge

omit g in
@[reducible] noncomputable def ec27162_4222_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24484) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064596) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629173657604) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27162_4222_1_16

omit g in
@[reducible] noncomputable def ec27162_4222_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_4222_1_17

omit g in
@[reducible] noncomputable def ec27162_4222_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_33

omit g in
@[reducible] noncomputable def ec27162_4222_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_18

omit g in
@[reducible] noncomputable def ec27162_4222_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) ec27162_4222_1_3

omit g in
@[reducible] noncomputable def ec27162_4222_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_4222_1_32

omit g in
@[reducible] noncomputable def ec27162_4222_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064596) ec27162_4222_1_23

omit g in
@[reducible] noncomputable def ec27162_4222_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24484) ec27162_4222_1_0

omit g in
@[reducible] noncomputable def ec27162_4222_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec27162_4222_1_2

omit g in
@[reducible] noncomputable def ec27162_4222_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_22

omit g in
@[reducible] noncomputable def ec27162_4222_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629173657604) ec27162_4222_1_47

omit g in
@[reducible] noncomputable def ec27162_4222_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec27162_4222_1_26

omit g in
@[reducible] noncomputable def ec27162_4222_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec27162_4222_1_44

omit g in
@[reducible] noncomputable def ec27162_4222_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27162_4222_1_36

omit g in
@[reducible] noncomputable def ec27162_4222_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_46

omit g in
@[reducible] noncomputable def ec27162_4222_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_13

omit g in
@[reducible] noncomputable def ec27162_4222_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_43

omit g in
@[reducible] noncomputable def ec27162_4222_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) ec27162_4222_1_39

omit g in
@[reducible] noncomputable def ec27162_4222_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) ec27162_4222_1_28

omit g in
@[reducible] noncomputable def ec27162_4222_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) ec27162_4222_1_19

omit g in
@[reducible] noncomputable def ec27162_4222_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec27162_4222_1_48

omit g in
@[reducible] noncomputable def ec27162_4222_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec27162_4222_1_6

omit g in
@[reducible] noncomputable def ec27162_4222_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_51

omit g in
@[reducible] noncomputable def ec27162_4222_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec27162_4222_1_24

omit g in
@[reducible] noncomputable def ec27162_4222_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec27162_4222_1_7

omit g in
@[reducible] noncomputable def ec27162_4222_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) ec27162_4222_1_70

omit g in
@[reducible] noncomputable def ec27162_4222_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec27162_4222_1_75

omit g in
@[reducible] noncomputable def ec27162_4222_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_82

omit g in
@[reducible] noncomputable def ec27162_4222_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) ec27162_4222_1_85

omit g in
@[reducible] noncomputable def ec27162_4222_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_69

omit g in
@[reducible] noncomputable def ec27162_4222_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_4222_1_66

omit g in
@[reducible] noncomputable def ec27162_4222_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec27162_4222_1_92

omit g in
@[reducible] noncomputable def ec27162_4222_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) ec27162_4222_1_87

omit g in
@[reducible] noncomputable def ec27162_4222_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec27162_4222_1_80

omit g in
@[reducible] noncomputable def ec27162_4222_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27162_4222_1_64

omit g in
@[reducible] noncomputable def ec27162_4222_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_67

omit g in
@[reducible] noncomputable def ec27162_4222_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_76

omit g in
@[reducible] noncomputable def ec27162_4222_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec27162_4222_1_89

omit g in
@[reducible] noncomputable def ec27162_4222_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_83

omit g in
@[reducible] noncomputable def ec27162_4222_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27162_4222_1_81

omit g in
@[reducible] noncomputable def ec27162_4222_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_4222_1_71

omit g in
@[reducible] noncomputable def ec27162_4222_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_90

omit g in
@[reducible] noncomputable def ec27162_4222_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_84

omit g in
@[reducible] noncomputable def ec27162_4222_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_132

omit g in
@[reducible] noncomputable def ec27162_4222_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec27162_4222_1_137

omit g in
@[reducible] noncomputable def ec27162_4222_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_162

omit g in
@[reducible] noncomputable def ec27162_4222_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) ec27162_4222_1_138

omit g in
@[reducible] noncomputable def ec27162_4222_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_4222_1_159

omit g in
@[reducible] noncomputable def ec27162_4222_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_152

omit g in
@[reducible] noncomputable def ec27162_4222_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_147

omit g in
@[reducible] noncomputable def ec27162_4222_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_160

omit g in
@[reducible] noncomputable def ec27162_4222_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_123

omit g in
@[reducible] noncomputable def ec27162_4222_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_146

omit g in
@[reducible] noncomputable def ec27162_4222_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_249

omit g in
@[reducible] noncomputable def ec27162_4222_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_209

omit g in
@[reducible] noncomputable def ec27162_4222_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_240

omit g in
@[reducible] noncomputable def ec27162_4222_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_222

omit g in
@[reducible] noncomputable def ec27162_4222_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_238

omit g in
@[reducible] noncomputable def ec27162_4222_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_245

omit g in
@[reducible] noncomputable def ec27162_4222_1_330 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_253

omit g in
@[reducible] noncomputable def ec27162_4222_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_270

omit g in
@[reducible] noncomputable def ec27162_4222_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_323

omit g in
@[reducible] noncomputable def ec27162_4222_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_320

omit g in
@[reducible] noncomputable def ec27162_4222_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_330

omit g in
@[reducible] noncomputable def ec27162_4222_1_370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_290

omit g in
@[reducible] noncomputable def ec27162_4222_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_273

omit g in
@[reducible] noncomputable def ec27162_4222_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_300

omit g in
@[reducible] noncomputable def ec27162_4222_1_393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_349

omit g in
@[reducible] noncomputable def ec27162_4222_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_365

omit g in
@[reducible] noncomputable def ec27162_4222_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_369

omit g in
@[reducible] noncomputable def ec27162_4222_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_370

omit g in
@[reducible] noncomputable def ec27162_4222_1_403 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_358

omit g in
@[reducible] noncomputable def ec27162_4222_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_378

omit g in
@[reducible] noncomputable def ec27162_4222_1_412 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_374

omit g in
@[reducible] noncomputable def ec27162_4222_1_414 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec27162_4222_1_50 ec27162_4222_1_306

omit g in
@[reducible] noncomputable def ec27162_4222_1_421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_394

omit g in
@[reducible] noncomputable def ec27162_4222_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_412

omit g in
@[reducible] noncomputable def ec27162_4222_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_403

omit g in
@[reducible] noncomputable def ec27162_4222_1_427 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_393

omit g in
@[reducible] noncomputable def ec27162_4222_1_434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1844674407370955163200) ec27162_4222_1_396

omit g in
@[reducible] noncomputable def ec27162_4222_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_408

omit g in
@[reducible] noncomputable def ec27162_4222_1_437 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_399

omit g in
@[reducible] noncomputable def ec27162_4222_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_427

omit g in
@[reducible] noncomputable def ec27162_4222_1_450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_436

omit g in
@[reducible] noncomputable def ec27162_4222_1_453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_422

omit g in
@[reducible] noncomputable def ec27162_4222_1_456 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_424

omit g in
@[reducible] noncomputable def ec27162_4222_1_457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_421

omit g in
@[reducible] noncomputable def ec27162_4222_1_463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_437

omit g in
@[reducible] noncomputable def ec27162_4222_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_456

omit g in
@[reducible] noncomputable def ec27162_4222_1_475 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit g in
@[reducible] noncomputable def ec27162_4222_1_476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328800) ec27162_4222_1_450

omit g in
@[reducible] noncomputable def ec27162_4222_1_478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_457

omit g in
@[reducible] noncomputable def ec27162_4222_1_479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_463

omit g in
@[reducible] noncomputable def ec27162_4222_1_480 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_449

omit g in
@[reducible] noncomputable def ec27162_4222_1_482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_453

omit g in
@[reducible] noncomputable def ec27162_4222_1_488 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456324954741698926611005440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_22) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456324954741698926611005440) ec27162_4222_1_22 (ec27162_4222_1_111 A) ec27162_4222_1_303

omit g in
@[reducible] noncomputable def ec27162_4222_1_489 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec27162_4222_1_2) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec27162_4222_1_2 (ec27162_4222_1_111 A) ec27162_4222_1_298

omit g in
@[reducible] noncomputable def ec27162_4222_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_480

omit g in
@[reducible] noncomputable def ec27162_4222_1_498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_479

omit g in
@[reducible] noncomputable def ec27162_4222_1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_473

omit g in
@[reducible] noncomputable def ec27162_4222_1_504 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_478

omit g in
@[reducible] noncomputable def ec27162_4222_1_510 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec27162_4222_1_475

omit g in
@[reducible] noncomputable def ec27162_4222_1_514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_482

omit g in
@[reducible] noncomputable def ec27162_4222_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec27162_4222_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec27162_4222_1_7 ec27162_4222_1_164 ec27162_4222_1_297

omit g in
@[reducible] noncomputable def ec27162_4222_1_521 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_499

omit g in
@[reducible] noncomputable def ec27162_4222_1_522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_504

omit g in
@[reducible] noncomputable def ec27162_4222_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_514

omit g in
@[reducible] noncomputable def ec27162_4222_1_533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_496

omit g in
@[reducible] noncomputable def ec27162_4222_1_548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_531

omit g in
@[reducible] noncomputable def ec27162_4222_1_568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_533

omit g in
@[reducible] noncomputable def ec27162_4222_1_588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_568

omit g in
@[reducible] noncomputable def ec27162_4222_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_548

omit g in
@[reducible] noncomputable def ec27162_4222_1_596 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_68) :=
  fun (A : Real) ↦ ec27162_4222_1_258 A (ec27162_4222_1_468 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_604 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_588

omit g in
@[reducible] noncomputable def ec27162_4222_1_610 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_4222_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec27162_4222_1_71 ec27162_4222_1_59 ec27162_4222_1_465

omit g in
@[reducible] noncomputable def ec27162_4222_1_613 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) ec27162_4222_1_28) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) ec27162_4222_1_28 (ec27162_4222_1_409 A) ec27162_4222_1_316

omit g in
@[reducible] noncomputable def ec27162_4222_1_615 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec27162_4222_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec27162_4222_1_80 ec27162_4222_1_57 ec27162_4222_1_467

omit g in
@[reducible] noncomputable def ec27162_4222_1_627 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456324954741698926611005440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_76) :=
  fun (A B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456324954741698926611005440) ec27162_4222_1_76 (ec27162_4222_1_30 B) (ec27162_4222_1_488 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_636 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24484) ec27162_4222_1_0) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24484) ec27162_4222_1_0 (ec27162_4222_1_435 A) ec27162_4222_1_309

omit g in
@[reducible] noncomputable def ec27162_4222_1_637 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec27162_4222_1_75) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec27162_4222_1_75 (ec27162_4222_1_56 A) (ec27162_4222_1_489 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_676 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec27162_4222_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec27162_4222_1_26 ec27162_4222_1_475 ec27162_4222_1_289

omit g in
@[reducible] noncomputable def ec27162_4222_1_677 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) ec27162_4222_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) ec27162_4222_1_51 ec27162_4222_1_475 ec27162_4222_1_307

omit g in
@[reducible] noncomputable def ec27162_4222_1_681 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec27162_4222_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec27162_4222_1_48 ec27162_4222_1_475 ec27162_4222_1_268

omit g in
@[reducible] noncomputable def ec27162_4222_1_685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec27162_4222_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec27162_4222_1_16 ec27162_4222_1_475 ec27162_4222_1_276

omit g in
@[reducible] noncomputable def ec27162_4222_1_692 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762435980390300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) ec27162_4222_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762435980390300) ec27162_4222_1_13 ec27162_4222_1_475 ec27162_4222_1_281

omit g in
@[reducible] noncomputable def ec27162_4222_1_695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec27162_4222_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec27162_4222_1_36 ec27162_4222_1_475 ec27162_4222_1_332

omit g in
@[reducible] noncomputable def ec27162_4222_1_702 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_705 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) ec27162_4222_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) ec27162_4222_1_6 ec27162_4222_1_475 ec27162_4222_1_376

omit g in
@[reducible] noncomputable def ec27162_4222_1_709 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ ec27162_4222_1_198 (ec27162_4222_1_596 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_732 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_4222_1_66) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec27162_4222_1_66 (ec27162_4222_1_409 A) (ec27162_4222_1_442 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_734 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615

omit g in
@[reducible] noncomputable def ec27162_4222_1_736 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) ec27162_4222_1_85) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) ec27162_4222_1_85 (ec27162_4222_1_409 A) (ec27162_4222_1_440 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_740 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_769 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_787 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  ec27162_4222_1_12 ec27162_4222_1_703 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit g in
@[reducible] noncomputable def ec27162_4222_1_793 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec27162_4222_1_88 ec27162_4222_1_681

omit g in
@[reducible] noncomputable def ec27162_4222_1_797 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456324954741698926611005440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) ec27162_4222_1_147) :=
  fun (A B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456324954741698926611005440) ec27162_4222_1_147 (ec27162_4222_1_11 A) (ec27162_4222_1_627 A B)

omit g in
@[reducible] noncomputable def ec27162_4222_1_798 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_68) :=
  fun (A : Real) ↦ ec27162_4222_1_125 (ec27162_4222_1_435 A) (ec27162_4222_1_468 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_803 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676

omit g in
@[reducible] noncomputable def ec27162_4222_1_805 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_4222_1_159) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec27162_4222_1_159 ec27162_4222_1_61 ec27162_4222_1_610

omit g in
@[reducible] noncomputable def ec27162_4222_1_851 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_854 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_888 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ ec27162_4222_1_198 (ec27162_4222_1_798 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_901 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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

variable {B K H : ℝ}

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
@[reducible] noncomputable def ec48127_4474_1_37 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec48127_4474_1_6 B)

omit g in
@[reducible] noncomputable def ec48127_4474_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec48127_4474_1_26

omit g in
@[reducible] noncomputable def ec48127_4474_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec48127_4474_1_25

omit g in
@[reducible] noncomputable def ec48127_4474_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec48127_4474_1_27

omit g in
@[reducible] noncomputable def ec48127_4474_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_78

omit g in
@[reducible] noncomputable def ec48127_4474_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_68

omit g in
@[reducible] noncomputable def ec48127_4474_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_69

omit g in
theorem ec48127_4474_1_94 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

omit g in
@[reducible] noncomputable def ec48127_4474_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_73

omit g in
@[reducible] noncomputable def ec48127_4474_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_68

omit g in
@[reducible] noncomputable def ec48127_4474_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_69

omit g in
@[reducible] noncomputable def ec48127_4474_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_78

omit g in
@[reducible] noncomputable def ec48127_4474_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_73

omit g in
@[reducible] noncomputable def ec48127_4474_1_110 :
    Nat :=
  ec48127_4474_1_86 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_111 :
    Nat :=
  ec48127_4474_1_108 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_112 :
    Nat :=
  ec48127_4474_1_105 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_117 :
    Nat :=
  ec48127_4474_1_97 (nat_lit 1)

omit g in
theorem ec48127_4474_1_118 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec48127_4474_1_78), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 s ec48127_4474_1_78 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9012) ec48127_4474_1_78

omit g in
@[reducible] noncomputable def ec48127_4474_1_122 :
    Nat :=
  ec48127_4474_1_84 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_123 :
    Nat :=
  ec48127_4474_1_102 (nat_lit 1)

omit g in
theorem ec48127_4474_1_124 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec48127_4474_1_78) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9012) ec48127_4474_1_78

omit g in
theorem ec48127_4474_1_127 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec48127_4474_1_78) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec48127_4474_1_78 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9012) ec48127_4474_1_78

omit g in
@[reducible] noncomputable def ec48127_4474_1_130 :
    Nat :=
  ec48127_4474_1_99 (nat_lit 1)

omit g in
theorem ec48127_4474_1_133 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec48127_4474_1_78) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec48127_4474_1_78 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec48127_4474_1_78 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9012) ec48127_4474_1_78 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec48127_4474_1_78 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec48127_4474_1_78

omit g in
@[reducible] noncomputable def ec48127_4474_1_134 :
    Nat :=
  ec48127_4474_1_85 (nat_lit 1)

omit g in
theorem ec48127_4474_1_139 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec48127_4474_1_78) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec48127_4474_1_78 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec48127_4474_1_78 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9012) ec48127_4474_1_78

omit g in
@[reducible] noncomputable def ec48127_4474_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_121

omit g in
@[reducible] noncomputable def ec48127_4474_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_136

omit g in
@[reducible] noncomputable def ec48127_4474_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_4474_1_136

omit g in
@[reducible] noncomputable def ec48127_4474_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_4474_1_121

omit g in
@[reducible] noncomputable def ec48127_4474_1_146 :
    Nat :=
  ec48127_4474_1_144 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_147 :
    Nat :=
  ec48127_4474_1_105 ec48127_4474_1_0

omit g in
@[reducible] noncomputable def ec48127_4474_1_150 :
    Nat :=
  Nat.mul (nat_lit 2125) ec48127_4474_1_122

omit g in
@[reducible] noncomputable def ec48127_4474_1_158 :
    Nat :=
  ec48127_4474_1_142 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_159 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_4474_1_132

omit g in
@[reducible] noncomputable def ec48127_4474_1_160 :
    Nat :=
  ec48127_4474_1_143 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_163 :
    Nat :=
  ec48127_4474_1_141 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4474_1_164 :
    Nat :=
  Nat.mul (nat_lit 2125) ec48127_4474_1_130

omit g in
@[reducible] noncomputable def ec48127_4474_1_168 :
    Nat :=
  ec48127_4474_1_104 ec48127_4474_1_15

omit g in
@[reducible] noncomputable def ec48127_4474_1_169 :
    Nat :=
  ec48127_4474_1_86 ec48127_4474_1_2

omit g in
@[reducible] noncomputable def ec48127_4474_1_171 :
    Nat :=
  ec48127_4474_1_84 ec48127_4474_1_0

omit g in
@[reducible] noncomputable def ec48127_4474_1_174 :
    Nat :=
  Nat.mul (nat_lit 297) ec48127_4474_1_111

omit g in
@[reducible] noncomputable def ec48127_4474_1_175 :
    Nat :=
  ec48127_4474_1_102 ec48127_4474_1_2

omit g in
@[reducible] noncomputable def ec48127_4474_1_176 :
    Nat :=
  ec48127_4474_1_85 ec48127_4474_1_22

omit g in
@[reducible] noncomputable def ec48127_4474_1_177 :
    Nat :=
  ec48127_4474_1_99 ec48127_4474_1_22

omit g in
@[reducible] noncomputable def ec48127_4474_1_178 :
    Nat :=
  ec48127_4474_1_108 ec48127_4474_1_4

omit g in
@[reducible] noncomputable def ec48127_4474_1_181 :
    Nat :=
  Nat.mul (nat_lit 2125) ec48127_4474_1_112

omit g in
@[reducible] noncomputable def ec48127_4474_1_182 :
    Nat :=
  ec48127_4474_1_97 ec48127_4474_1_4

omit g in
@[reducible] noncomputable def ec48127_4474_1_186 :
    Nat → Nat :=
  Nat.add ec48127_4474_1_181

omit g in
@[reducible] noncomputable def ec48127_4474_1_187 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5479422)) ec48127_4474_1_119

omit g in
theorem ec48127_4474_1_192 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit g in
@[reducible] noncomputable def ec48127_4474_1_194 :
    Nat :=
  ec48127_4474_1_101 ec48127_4474_1_33

omit g in
@[reducible] noncomputable def ec48127_4474_1_196 :
    Nat :=
  ec48127_4474_1_108 ec48127_4474_1_46

omit g in
@[reducible] noncomputable def ec48127_4474_1_197 :
    Nat :=
  ec48127_4474_1_142 ec48127_4474_1_24

omit g in
@[reducible] noncomputable def ec48127_4474_1_198 :
    Nat :=
  ec48127_4474_1_102 ec48127_4474_1_51

omit g in
@[reducible] noncomputable def ec48127_4474_1_199 :
    Nat :=
  ec48127_4474_1_86 ec48127_4474_1_51

omit g in
@[reducible] noncomputable def ec48127_4474_1_202 :
    Nat :=
  Nat.mul (nat_lit 6375) ec48127_4474_1_163

omit g in
@[reducible] noncomputable def ec48127_4474_1_203 :
    Nat :=
  ec48127_4474_1_105 ec48127_4474_1_30

omit g in
@[reducible] noncomputable def ec48127_4474_1_204 :
    Nat :=
  Nat.mul (nat_lit 64) ec48127_4474_1_171

omit g in
@[reducible] noncomputable def ec48127_4474_1_205 :
    Nat :=
  ec48127_4474_1_144 ec48127_4474_1_23

omit g in
@[reducible] noncomputable def ec48127_4474_1_206 :
    Nat :=
  Nat.mul (nat_lit 594) ec48127_4474_1_175

omit g in
@[reducible] noncomputable def ec48127_4474_1_208 :
    Nat :=
  ec48127_4474_1_141 ec48127_4474_1_23

omit g in
@[reducible] noncomputable def ec48127_4474_1_209 :
    Nat :=
  ec48127_4474_1_97 ec48127_4474_1_46

omit g in
@[reducible] noncomputable def ec48127_4474_1_211 :
    Nat :=
  ec48127_4474_1_84 ec48127_4474_1_30

omit g in
@[reducible] noncomputable def ec48127_4474_1_212 :
    Nat :=
  ec48127_4474_1_99 ec48127_4474_1_52

omit g in
@[reducible] noncomputable def ec48127_4474_1_213 :
    Nat :=
  ec48127_4474_1_85 ec48127_4474_1_52

omit g in
@[reducible] noncomputable def ec48127_4474_1_214 :
    Nat :=
  Nat.mul (nat_lit 1485) ec48127_4474_1_160

omit g in
@[reducible] noncomputable def ec48127_4474_1_215 :
    Nat :=
  ec48127_4474_1_143 ec48127_4474_1_24

omit g in
@[reducible] noncomputable def ec48127_4474_1_217 :
    Nat :=
  Nat.mul (nat_lit 128) ec48127_4474_1_209

omit g in
@[reducible] noncomputable def ec48127_4474_1_218 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_4474_1_196

omit g in
@[reducible] noncomputable def ec48127_4474_1_219 :
    Nat :=
  Nat.mul (nat_lit 3) ec48127_4474_1_212

omit g in
@[reducible] noncomputable def ec48127_4474_1_220 :
    Nat :=
  ec48127_4474_1_142 ec48127_4474_1_45

omit g in
@[reducible] noncomputable def ec48127_4474_1_221 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_4474_1_194

omit g in
@[reducible] noncomputable def ec48127_4474_1_222 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_4474_1_199

omit g in
@[reducible] noncomputable def ec48127_4474_1_223 :
    Nat :=
  ec48127_4474_1_144 ec48127_4474_1_31

omit g in
@[reducible] noncomputable def ec48127_4474_1_225 :
    Nat :=
  ec48127_4474_1_141 ec48127_4474_1_31

omit g in
@[reducible] noncomputable def ec48127_4474_1_228 :
    Nat :=
  Nat.mul (nat_lit 64) ec48127_4474_1_213

omit g in
@[reducible] noncomputable def ec48127_4474_1_229 :
    Nat :=
  Nat.mul (nat_lit 64) ec48127_4474_1_211

omit g in
@[reducible] noncomputable def ec48127_4474_1_230 :
    Nat :=
  Nat.mul (nat_lit 64) ec48127_4474_1_201

omit g in
@[reducible] noncomputable def ec48127_4474_1_231 :
    Nat :=
  ec48127_4474_1_143 ec48127_4474_1_45

omit g in
@[reducible] noncomputable def ec48127_4474_1_233 :
    Nat :=
  ec48127_4474_1_142 ec48127_4474_1_67

omit g in
@[reducible] noncomputable def ec48127_4474_1_234 :
    Nat :=
  ec48127_4474_1_143 ec48127_4474_1_67

omit g in
@[reducible] noncomputable def ec48127_4474_1_235 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_4474_1_231

omit g in
@[reducible] noncomputable def ec48127_4474_1_236 :
    Nat :=
  ec48127_4474_1_144 ec48127_4474_1_75

omit g in
@[reducible] noncomputable def ec48127_4474_1_237 :
    Nat :=
  Nat.mul (nat_lit 64) ec48127_4474_1_223

omit g in
@[reducible] noncomputable def ec48127_4474_1_238 :
    Nat :=
  ec48127_4474_1_141 ec48127_4474_1_75

omit g in
@[reducible] noncomputable def ec48127_4474_1_241 :
    Nat :=
  Nat.mul (nat_lit 64) ec48127_4474_1_233

omit g in
@[reducible] noncomputable def ec48127_4474_1_242 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_4474_1_236

omit g in
@[reducible] noncomputable def ec48127_4474_1_254 :
    Nat :=
  Nat.add ec48127_4474_1_123 ec48127_4474_1_169

omit g in
theorem ec48127_4474_1_256 :
    ∀ (B K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_4474_1_240 B) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_4474_1_240 B) → @LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec48127_4474_1_240 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec48127_4474_1_240 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_4474_1_240 B) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_4474_1_240 B) → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_4474_1_240 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_4474_1_240 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_4474_1_240 B) → @LE.le.{0} Real Real.instLE (ec48127_4474_1_240 B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_240 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_4474_1_240 B) K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec48127_4474_1_240 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K))))))))))))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec48127_4474_1_240 B) K

omit g in
@[reducible] noncomputable def ec48127_4474_1_259 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_242

omit g in
@[reducible] noncomputable def ec48127_4474_1_260 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec48127_4474_1_250 B)

omit g in
@[reducible] noncomputable def ec48127_4474_1_261 :
    Nat :=
  Nat.add ec48127_4474_1_168 ec48127_4474_1_159

omit g in
@[reducible] noncomputable def ec48127_4474_1_271 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec48127_4474_1_254

omit g in
@[reducible] noncomputable def ec48127_4474_1_274 :
    Nat :=
  Nat.add ec48127_4474_1_203 ec48127_4474_1_171

omit g in
@[reducible] noncomputable def ec48127_4474_1_275 :
    Nat :=
  ec48127_4474_1_186 ec48127_4474_1_204

omit g in
@[reducible] noncomputable def ec48127_4474_1_277 :
    Nat :=
  Nat.add ec48127_4474_1_147 ec48127_4474_1_211

omit g in
@[reducible] noncomputable def ec48127_4474_1_281 :
    Nat :=
  Nat.add ec48127_4474_1_160 ec48127_4474_1_220

omit g in
@[reducible] noncomputable def ec48127_4474_1_282 :
    Nat :=
  Nat.add ec48127_4474_1_219 ec48127_4474_1_176

omit g in
@[reducible] noncomputable def ec48127_4474_1_284 :
    Nat :=
  Nat.add ec48127_4474_1_218 ec48127_4474_1_182

omit g in
@[reducible] noncomputable def ec48127_4474_1_285 :
    Nat :=
  ec48127_4474_1_186 ec48127_4474_1_229

omit g in
@[reducible] noncomputable def ec48127_4474_1_286 :
    Nat :=
  Nat.add ec48127_4474_1_164 ec48127_4474_1_228

omit g in
@[reducible] noncomputable def ec48127_4474_1_287 :
    Nat :=
  Nat.add ec48127_4474_1_174 ec48127_4474_1_217

omit g in
@[reducible] noncomputable def ec48127_4474_1_288 :
    Nat :=
  Nat.add ec48127_4474_1_170 ec48127_4474_1_230

omit g in
@[reducible] noncomputable def ec48127_4474_1_290 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_274

omit g in
@[reducible] noncomputable def ec48127_4474_1_292 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_277

omit g in
@[reducible] noncomputable def ec48127_4474_1_296 :
    Nat :=
  Nat.add ec48127_4474_1_206 ec48127_4474_1_222

omit g in
@[reducible] noncomputable def ec48127_4474_1_297 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_282

omit g in
@[reducible] noncomputable def ec48127_4474_1_298 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec48127_4474_1_289 B K)

omit g in
@[reducible] noncomputable def ec48127_4474_1_299 :
    Nat :=
  ec48127_4474_1_7 ec48127_4474_1_284

omit g in
@[reducible] noncomputable def ec48127_4474_1_300 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec48127_4474_1_286

omit g in
@[reducible] noncomputable def ec48127_4474_1_301 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec48127_4474_1_287

omit g in
@[reducible] noncomputable def ec48127_4474_1_302 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec48127_4474_1_288

omit g in
@[reducible] noncomputable def ec48127_4474_1_303 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec48127_4474_1_281

omit g in
@[reducible] noncomputable def ec48127_4474_1_306 :
    Nat :=
  Nat.add ec48127_4474_1_202 ec48127_4474_1_237

omit g in
@[reducible] noncomputable def ec48127_4474_1_312 :
    Nat :=
  Nat.add ec48127_4474_1_214 ec48127_4474_1_241

omit g in
@[reducible] noncomputable def ec48127_4474_1_316 :
    Nat :=
  Nat.add ec48127_4474_1_225 ec48127_4474_1_238

omit g in
@[reducible] noncomputable def ec48127_4474_1_319 :
    Nat :=
  Nat.add ec48127_4474_1_235 ec48127_4474_1_234

omit g in
@[reducible] noncomputable def ec48127_4474_1_339 :
    Nat :=
  Nat.add ec48127_4474_1_221 ec48127_4474_1_261

omit g in
@[reducible] noncomputable def ec48127_4474_1_346 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec48127_4474_1_337

omit g in
@[reducible] noncomputable def ec48127_4474_1_356 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_339

omit g in
@[reducible] noncomputable def ec48127_4474_1_369 :
    Nat :=
  Nat.add ec48127_4474_1_316 ec48127_4474_1_205

omit g in
@[reducible] noncomputable def ec48127_4474_1_373 :
    Nat :=
  Nat.add ec48127_4474_1_319 ec48127_4474_1_197

omit g in
@[reducible] noncomputable def ec48127_4474_1_374 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_369

omit g in
@[reducible] noncomputable def ec48127_4474_1_377 :
    Nat :=
  ec48127_4474_1_20 ec48127_4474_1_373

omit g in
theorem ec48127_4474_1_421 :
    @LE.le.{0} Real Real.instLE ec48127_4474_1_59 ec48127_4474_1_258 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48127_4474_1_258 ec48127_4474_1_59 ec48127_4474_1_311

omit g in
@[reducible] noncomputable def ec48127_4474_1_445 :
    Nat :=
  Nat.add ec48127_4474_1_259 ec48127_4474_1_374

omit g in
@[reducible] noncomputable def ec48127_4474_1_471 :
    Nat :=
  Nat.add ec48127_4474_1_312 ec48127_4474_1_377

omit g in
theorem ec48127_4810_1_11 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (Real.exp K))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (Real.exp K))) (Real.exp K)) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (Real.exp K)

omit g in
theorem ec48127_4810_1_22 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (Real.exp K))) (Real.exp K) :=
  fun (K : Real) ↦ (ec48127_4810_1_11 K).2

omit g in
theorem ec48127_4810_1_24 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_4810_1_9 K))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48127_4810_1_9 K))) (ec48127_4810_1_9 K)) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec48127_4810_1_9 K)

omit g in
theorem ec48127_4810_1_27 :
    ∀ (B K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false K B

omit g in
theorem ec48127_4810_1_28 :
    ∀ (K : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_4810_1_9 K)) :=
  fun (K : Real) ↦ (ec48127_4810_1_24 K).1

omit g in
theorem ec48127_4810_1_29 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48127_4810_1_9 K))) (ec48127_4810_1_9 K) :=
  fun (K : Real) ↦ (ec48127_4810_1_24 K).2

omit g in
theorem ec48127_4810_1_30 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit g in
@[reducible] noncomputable def ec48127_4810_1_50 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_4810_1_25 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_65 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_4810_1_40 K)

omit g in
theorem ec48127_4810_1_182 :
    ∀ (B K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_4810_1_109 B K) ec48127_4810_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4810_1_109 B K) ec48127_4810_1_53) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48127_4810_1_109 B K) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_204 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_4810_1_202

omit g in
@[reducible] noncomputable def ec48127_4810_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_4810_1_202

omit g in
@[reducible] noncomputable def ec48127_4810_1_210 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48127_4810_1_202

omit g in
@[reducible] noncomputable def ec48127_4810_1_212 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec48127_4810_1_202

omit g in
@[reducible] noncomputable def ec48127_4810_1_242 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48127_4810_1_76 ec48127_4810_1_212

omit g in
theorem ec48127_4810_1_349 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec48127_4810_1_259) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec48127_4810_1_53)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48127_4810_1_259 ec48127_4810_1_53 Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec48127_4810_1_192 ec48127_4810_1_38 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

omit g in
theorem ec48127_4810_1_417 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE ec48127_4810_1_88 (ec48127_4810_1_25 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4810_1_106 K (ec48127_4810_1_25 K) (ec48127_4810_1_106 B K (ec48127_4810_1_106 ec48127_4810_1_259 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48127_4810_1_259 ec48127_4810_1_88 ec48127_4810_1_349) (ec48127_4810_1_44 B K H g)) (ec48127_4810_1_35 B K H g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48127_4810_1_25 K) K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).2)

omit g in
theorem ec48127_4810_1_541 :
    ∀ (B K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_4810_1_109 B K) ec48127_4810_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4810_1_109 B K) ec48127_4810_1_53) :=
  fun (B K : Real) ↦ ec48127_4810_1_182 B K

omit g in
@[reducible] noncomputable def ec48127_4810_1_542 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_4810_1_216 B K

omit g in
theorem ec48127_4810_1_555 :
    ∀ (B K : Real), Not (@LE.le.{0} Real Real.instLE (ec48127_4810_1_203 B K) (ec48127_4810_1_23 K)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4810_1_529 B K) :=
  fun (B K : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec48127_4810_1_203 B K) (ec48127_4810_1_23 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4810_1_23 K) (ec48127_4810_1_529 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4810_1_23 K) (ec48127_4810_1_28 K)) (ec48127_4810_1_553 B K h)

omit g in
theorem ec48127_5092_1_34 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (Real.exp K))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (Real.exp K))) (Real.exp K)) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (Real.exp K)

omit g in
theorem ec48127_5092_1_35 :
    ∀ (K : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (Real.exp K)) :=
  fun (K : Real) ↦ (ec48127_5092_1_34 K).1

omit g in
theorem ec48127_5092_1_36 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (Real.exp K))) (Real.exp K) :=
  fun (K : Real) ↦ (ec48127_5092_1_34 K).2

omit g in
theorem ec48127_5092_1_43 :
    ∀ (B K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false K B

omit g in
theorem ec48127_5092_1_67 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit g in
theorem ec48127_5092_1_96 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec48127_5092_1_67 (nat_lit 1)

omit g in
theorem ec48127_5092_1_160 :
    ∀ (K : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_5092_1_30 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_5092_1_30 K) (ec48127_5092_1_35 K)

omit g in
theorem ec48127_5092_1_351 :
    ∀ (B K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_5092_1_198 B K) ec48127_5092_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_198 B K) ec48127_5092_1_84) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48127_5092_1_198 B K) ec48127_5092_1_84

omit g in
theorem ec48127_5092_1_782 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE ec48127_5092_1_154 (ec48127_5092_1_38 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_210 K (ec48127_5092_1_38 K) (ec48127_5092_1_210 B K (ec48127_5092_1_210 ec48127_5092_1_477 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48127_5092_1_477 ec48127_5092_1_154 ec48127_5092_1_675) (ec48127_5092_1_58 B K H g)) (ec48127_5092_1_51 B K H g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48127_5092_1_38 K) K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).2)

/-! ## Target -/

/-! ## Lift -/

omit g in
theorem ec48127_8529_1_46 :
    ∀ (B K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE B (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false K B

omit g in
theorem ec48127_8529_1_60 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit g in
theorem ec48127_8529_1_79 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp K) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp K) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp K) → @LE.le.{0} Real Real.instLE (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))))))))))))) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (Real.exp K) J

omit g in
theorem ec48127_8529_1_83 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec48127_8529_1_60 (nat_lit 1)

omit g in
theorem ec48127_8529_1_262 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_8529_1_207 K J))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48127_8529_1_207 K J))) (ec48127_8529_1_207 K J)) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec48127_8529_1_207 K J)

omit g in
theorem ec48127_8529_1_270 :
    ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48127_8529_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J) :=
  fun (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec48127_8529_1_91 J hJ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec48127_8529_1_278 :
    ∀ (K J : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48127_8529_1_207 K J))) (ec48127_8529_1_207 K J) :=
  fun (K J : Real) ↦ (ec48127_8529_1_262 K J).2

omit g in
theorem ec48127_8529_1_279 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_8529_1_207 K J)) :=
  fun (K J : Real) ↦ (ec48127_8529_1_262 K J).1

omit g in
theorem ec48127_8529_1_286 :
    @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_146 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48127_8529_1_146 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit g in
theorem ec48127_8529_1_353 :
    ∀ (B K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_8529_1_200 B K) ec48127_8529_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_200 B K) ec48127_8529_1_91) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48127_8529_1_200 B K) ec48127_8529_1_91

omit g in
theorem ec48127_8529_1_384 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (ec48127_8529_1_79 K J).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).1 (ec48127_8529_1_234 J hJ)

omit g in
theorem ec48127_8529_1_392 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_372 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_372 K) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec48127_8529_1_372 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec48127_8529_1_372 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_372 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_372 K) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_8529_1_372 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_8529_1_372 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_8529_1_372 K) → @LE.le.{0} Real Real.instLE (ec48127_8529_1_372 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_372 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_8529_1_372 K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_372 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))))))))))))) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48127_8529_1_372 K) J

omit g in
theorem ec48127_8529_1_436 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_8529_1_426 K J))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48127_8529_1_426 K J))) (ec48127_8529_1_426 K J)) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec48127_8529_1_426 K J)

omit g in
theorem ec48127_8529_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec48127_8529_1_377 ec48127_8529_1_63) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec48127_8529_1_63) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec48127_8529_1_63) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec48127_8529_1_377 ec48127_8529_1_63 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit g in
theorem ec48127_8529_1_453 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J)) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (ec48127_8529_1_79 K J).2.2.2.2.2.2.2.2.2.2.1 (ec48127_8529_1_384 K J hJ)

omit g in
theorem ec48127_8529_1_802 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec48127_8529_1_497) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec48127_8529_1_91)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48127_8529_1_497 ec48127_8529_1_91 Bool.false (nat_lit 10000000000) (nat_lit 0) ec48127_8529_1_447

omit g in
theorem ec48127_8529_1_1572 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_8529_1_207 K J)) :=
  fun (K J : Real) ↦ ec48127_8529_1_279 K J

omit g in
theorem ec48127_9062_1_10 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (Real.exp K))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (Real.exp K))) (Real.exp K)) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (Real.exp K)

omit g in
theorem ec48127_9062_1_36 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (Real.exp K))) (Real.exp K) :=
  fun (K : Real) ↦ (ec48127_9062_1_10 K).2

omit g in
theorem ec48127_9062_1_62 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit g in
theorem ec48127_9062_1_67 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp K) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp K) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp K) → @LE.le.{0} Real Real.instLE (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))))))))))))) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (Real.exp K) J

omit g in
theorem ec48127_9062_1_80 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_14 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_14 K) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec48127_9062_1_14 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec48127_9062_1_14 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_14 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_14 K) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_9062_1_14 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_9062_1_14 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_14 K) → @LE.le.{0} Real Real.instLE (ec48127_9062_1_14 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_14 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_14 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))))))))))))) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48127_9062_1_14 K) J

omit g in
theorem ec48127_9062_1_83 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  ec48127_9062_1_62 (nat_lit 8)

omit g in
theorem ec48127_9062_1_218 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_9062_1_177 K J))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48127_9062_1_177 K J))) (ec48127_9062_1_177 K J)) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec48127_9062_1_177 K J)

omit g in
theorem ec48127_9062_1_233 :
    ∀ (K J : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48127_9062_1_177 K J))) (ec48127_9062_1_177 K J) :=
  fun (K J : Real) ↦ (ec48127_9062_1_218 K J).2

omit g in
theorem ec48127_9062_1_235 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_9062_1_177 K J)) :=
  fun (K J : Real) ↦ (ec48127_9062_1_218 K J).1

omit g in
theorem ec48127_9062_1_242 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_9062_1_189 K J))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48127_9062_1_189 K J))) (ec48127_9062_1_189 K J)) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec48127_9062_1_189 K J)

omit g in
theorem ec48127_9062_1_243 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_9062_1_189 K J)) :=
  fun (K J : Real) ↦ (ec48127_9062_1_242 K J).1

omit g in
theorem ec48127_9062_1_336 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (ec48127_9062_1_67 K J).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).1 (ec48127_9062_1_204 J hJ)

omit g in
@[reducible] noncomputable def ec48127_9062_1_359 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec48127_9062_1_51))))

omit g in
theorem ec48127_9062_1_361 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (ec48127_9062_1_80 K J).1 (ec48127_9062_1_10 K).1 (ec48127_9062_1_204 J hJ)

omit g in
theorem ec48127_9062_1_365 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_328 K) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_328 K) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec48127_9062_1_328 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec48127_9062_1_328 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_328 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_328 K) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_9062_1_328 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_9062_1_328 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_328 K) → @LE.le.{0} Real Real.instLE (ec48127_9062_1_328 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_328 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_328 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))))))))))))) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48127_9062_1_328 K) J

omit g in
@[reducible] noncomputable def ec48127_9062_1_368 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_9062_1_359

omit g in
@[reducible] noncomputable def ec48127_9062_1_370 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec48127_9062_1_359

omit g in
@[reducible] noncomputable def ec48127_9062_1_372 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec48127_9062_1_359

omit g in
@[reducible] noncomputable def ec48127_9062_1_375 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_9062_1_359

omit g in
@[reducible] noncomputable def ec48127_9062_1_376 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48127_9062_1_359

omit g in
theorem ec48127_9062_1_377 :
    ∀ (K J : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_328 K) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_328 K) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_9062_1_328 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec48127_9062_1_328 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec48127_9062_1_328 K) → @LE.le.{0} Real Real.instLE (ec48127_9062_1_328 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) J → @LE.le.{0} Real Real.instLE J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_328 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_328 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J))))))))) :=
  fun (K J : Real) ↦ (ec48127_9062_1_365 K J).2.2.2.2

omit g in
theorem ec48127_9062_1_400 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_9062_1_399 K J))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48127_9062_1_399 K J))) (ec48127_9062_1_399 K J)) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec48127_9062_1_399 K J)

omit g in
theorem ec48127_9062_1_427 :
    ∀ (K J y : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_9062_1_413 K J) y) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_413 K J) y) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48127_9062_1_413 K J)

omit g in
theorem ec48127_9062_1_433 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec48127_9062_1_344 ec48127_9062_1_55) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec48127_9062_1_55) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec48127_9062_1_55) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec48127_9062_1_344 ec48127_9062_1_55 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit g in
theorem ec48127_9062_1_439 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J)) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (ec48127_9062_1_67 K J).2.2.2.2.2.2.2.2.2.2.1 (ec48127_9062_1_336 K J hJ)

omit g in
@[reducible] noncomputable def ec48127_9062_1_462 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48127_9062_1_131 ec48127_9062_1_370

omit g in
theorem ec48127_9062_1_463 :
    ∀ (K J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_14 K) J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_14 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J)) :=
  fun (K J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ (ec48127_9062_1_80 K J).2.2.2.2.2.2.2.2.2.2.1 (ec48127_9062_1_361 K J hJ)

omit g in
@[reducible] noncomputable def ec48127_9062_1_497 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_238 K J) ec48127_9062_1_372

omit g in
@[reducible] noncomputable def ec48127_9062_1_499 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_269 K J) ec48127_9062_1_376

omit g in
theorem ec48127_9062_1_516 :
    ∀ (K J : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_9062_1_413 K J) (ec48127_9062_1_203 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_413 K J) (ec48127_9062_1_203 K J)) :=
  fun (K J : Real) ↦ ec48127_9062_1_427 K J (ec48127_9062_1_203 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_579 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_425 K J) ec48127_9062_1_372

omit g in
theorem ec48127_9062_1_672 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec48127_9062_1_493) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec48127_9062_1_78)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec48127_9062_1_493 ec48127_9062_1_78 Bool.false (nat_lit 10000000000) (nat_lit 0) ec48127_9062_1_433

omit g in
theorem ec48127_9062_1_1139 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_9062_1_177 K J)) :=
  fun (K J : Real) ↦ ec48127_9062_1_235 K J

omit g in
theorem ec48127_9062_1_1154 :
    ∀ (K J : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_9062_1_413 K J) (ec48127_9062_1_203 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_413 K J) (ec48127_9062_1_203 K J)) :=
  fun (K J : Real) ↦ ec48127_9062_1_516 K J

omit g in
theorem ec48127_9062_1_1155 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_9062_1_189 K J)) :=
  fun (K J : Real) ↦ ec48127_9062_1_243 K J

omit g in
theorem ec48127_9062_1_1164 :
    ∀ (K J : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec48127_9062_1_399 K J))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48127_9062_1_399 K J))) (ec48127_9062_1_399 K J)) :=
  fun (K J : Real) ↦ ec48127_9062_1_400 K J

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetSplitting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree and energy bounds for division by a base power

Divide by the `L`-th power of `basePower` in the digit base coordinate.
The degree away from the base ignores this coordinate. Together with the
energy bound, it controls the degree of the remainder because high powers
in the base slot have been removed.

We adjust the term at the threshold to make the remainder vanish at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {s p : ℕ} {ι : Type} {D E D' E' : ℝ}

/-- Joint degree and energy bounds in units of `lastWeight`. -/
structure DegreeEnergyBounds (D E : ℝ) (f : WP ι s (ZMod p)) : Prop where
  deg : Deg (wt p) (D * lastWeight p s) f
  en : Deg (energy p) (E * lastWeight p s) f

namespace DegreeEnergyBounds

section

variable {f g : WP ι s (ZMod p)}

lemma mono (h : DegreeEnergyBounds D E f) (hd : D ≤ D') (he : E ≤ E') : DegreeEnergyBounds D' E' f :=
  ⟨h.deg.mono (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)),
    h.en.mono (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))⟩

lemma add (h : DegreeEnergyBounds D E f) (k : DegreeEnergyBounds D E g) : DegreeEnergyBounds D E (f + g) :=
  ⟨h.deg.add k.deg, h.en.add k.en⟩

lemma sub (h : DegreeEnergyBounds D E f) (k : DegreeEnergyBounds D E g) : DegreeEnergyBounds D E (f - g) :=
  ⟨h.deg.sub k.deg, h.en.sub k.en⟩

lemma mul (h : DegreeEnergyBounds D E f) (k : DegreeEnergyBounds D' E' g) : DegreeEnergyBounds (D + D') (E + E') (f * g) :=
  ⟨by rw [add_mul]; exact h.deg.mul k.deg,
    by rw [add_mul]; exact h.en.mul k.en⟩

lemma sum {α : Type} [Fintype α] {F : α → WP ι s (ZMod p)}
    (h : ∀ i, DegreeEnergyBounds D E (F i)) : DegreeEnergyBounds D E (∑ i, F i) :=
  ⟨Deg.sum fun i _ => (h i).deg, Deg.sum fun i _ => (h i).en⟩

end

/-! ## Splitting -/

variable [NeZero s]

lemma compare (p : ℕ) (m : Option ι × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m ≤ m (none, 0) +
      (Finsupp.weight (scaledWt p away) m + Finsupp.weight (energy p) m) := by
  classical
  have h : (m (none, 0) : ℝ) = Finsupp.weight (Pi.single (none, 0) 1) m := by
    rw [Finsupp.weight_single_index, nsmul_eq_mul, mul_one]
  rw [h, ← weight_add, ← weight_add]
  apply weight_mono
  rintro ⟨_ | i, k⟩
  · by_cases h : k = 0
    · simp [h, wt, energy, scaledWt, away]
    · have hk : k.val ≠ 0 := by simpa
      simpa [h, energy, scaledWt, away] using
        le_mul_of_one_le_left (wt_nonneg p ((none : Option ι), k))
          (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk))
  · simp [scaledWt, away, energy_nonneg]

local notation "R" => WP (Option ι) s (ZMod p)
local notation "θ" => basePower p s (ι := Option ι) none

lemma divide {f : R} (h : DegreeEnergyBounds D E f)
    (ha : Deg (scaledWt p away) (E * lastWeight p s) f) (L : ℕ) :
    ∃ r q : R, DegreeEnergyBounds (L + (E + E)) E r ∧ DegreeEnergyBounds D E q ∧ f = r + θ ^ L * q := by
  let v := Finsupp.single ((none : Option ι), (0 : Fin s)) (lastWeight p s * L)
  refine ⟨modMonomial f v, divMonomial f v, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro m hm
    obtain ⟨hm', low⟩ := support_rem hm
    rw [add_mul, add_mul, mul_comm (L : ℝ)]
    exact (compare p m).trans
      (add_le_add (by exact_mod_cast low) (add_le_add (ha m hm') (h.en m hm')))
  · exact fun m hm => h.en m (support_rem hm).1
  · exact (h.deg.divMonomial _).mono (sub_le_self _
      (weight_nonneg (wt_nonneg p) _))
  · exact (h.en.divMonomial _).mono (sub_le_self _
      (weight_nonneg (energy_nonneg p) _))
  · rw [basePower, ← pow_mul, X_pow_eq_monomial]
    exact (modMonomial_add_divMonomial f v).symm

end DegreeEnergyBounds
end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_JetAgreement
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Agreement of jets with a gain in degree

Under the contradiction hypothesis, gluing yields an integer vector `z₀` of
bounded height. For every prime outside a controlled set, some allowed vector
of much smaller height is congruent to `z₀` modulo a prescribed prime power.

The first Witt polynomial `F` has small degree and is nonzero at `z₀`.
The second polynomial `U`, multiplied by a power of the prescribed base
multiplier `m₀`, agrees with `F` to high order at every selected vector.
The absolute value of the multiplier at `z₀` is too large relative to the
degree of `F`. The theorem `no_jet_agreement` rules out these data.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- Degree and energy per unit `P`. The low-degree first representative can be much larger
in degree than in energy; it is important that its energy bound *does not involve* `K`. -/
def HasAgreement {σ : Type} {s p : ℕ} [NeZero s] [Fact p.Prime]
    (C d K : ℝ) (m₀ : MvPolynomial σ ℤ) (z₀ : σ → ℤ) (Z : Finset (σ → ℤ))
    (F U : WP σ s (ZMod p)) : Prop :=
  let P := p ^ (s - 1)
  let base : WP σ s (ZMod p) := aeval (fun i ↦ X (i, 0)) m₀
  Deg (wt p) ((d - 1 / C) * K * P) F ∧
    Deg (energy p) (C * P) F ∧
    Deg (wt p) (C * K * P) U ∧
    Deg (energy p) (C * P) U ∧
    waeval (fun i ↦ (z₀ i : W p s (ZMod p))) F ≠ 0 ∧
    (∀ z ∈ Z, Jet (fun i ↦ (z i : W p s (ZMod p))) ((P : ℝ) / 2) F (base ^ P * U))

/-- Putative glued data at a *single* point of high height `H`. -/
structure JetAgreement where
  C : ℝ
  d : ℝ
  K : ℝ
  H : ℝ
  hC : 10 ^ 10 ≤ C
  hd : 1 / C ≤ d
  hd' : d ≤ C
  hK : exp^[20] C ≤ K
  hH : exp^[30] K ≤ H
  s : ℕ
  [nz : NeZero s]
  hs : 10 ^ 6 ≤ s
  hs' : s ≤ C
  σ : Type
  [fin : Fintype σ]
  [ne : Nonempty σ]
  card : (Fintype.card σ : ℝ) ≤ exp^[2] K
  label : (σ → ℤ) → Prop
  z₀ : σ → ℤ
  good : label z₀
  small : ∀ i, |(z₀ i : ℝ)| ≤ 2 * exp (H / K)
  e : ℤ
  e_ne : e ≠ 0
  e_le : |(e : ℝ)| ≤ exp (C * H)
  lift : ∀ (ℓ : ℕ), ℓ.Prime → ¬ (ℓ : ℤ) ∣ e →
    ∃ z, label z ∧
      (∀ i, (ℓ : ℤ) ^ s ∣ z i - z₀ i) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (exp^[2] K * (log ℓ + H / exp^[30] K))
  m₀ : MvPolynomial σ ℤ
  degree : (m₀.totalDegree : ℝ) ≤ C * K
  norm : ‖m₀‖ ≤ exp (exp^[2] K)
  nonvanishing : eval z₀ m₀ ≠ 0
  value : log |(eval z₀ m₀ : ℝ)| = d * H
  agree : ∀ (Z : Finset (σ → ℤ)), (∀ z ∈ Z, label z) →
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (F U : WP σ s (ZMod p)),
      HasAgreement C d K m₀ z₀ Z F U

attribute [instance] JetAgreement.fin JetAgreement.ne JetAgreement.nz

/-- One-target obstruction, phrased directly against gluing input. -/
def NoJetAgreement : Prop := JetAgreement → False

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

theorem ec99356_1262_1_425 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_423 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99356_1262_1_423

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

@[reducible] noncomputable def ec74239_1292_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec74239_1292_1_3

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


