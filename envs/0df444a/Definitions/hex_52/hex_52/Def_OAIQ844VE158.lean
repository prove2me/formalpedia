-- Prove2me | Definitions.hex_52.hex_52.Def_OAIQ844VE158
-- name    : OAIQ844VE158
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:51:01.995857+00:00
-- url     : https://prove2.me/theorems/52523ff9-ca99-5a3a-9887-8059f8aab58e
-- title:
--   Definitions bundle OAIQ844VE158 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 887 declarations of OpenAI's Lean: 564 definitions, 1 inductive type or structure and 322 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec26791_1900_1_154` and 525 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE130`, `OAIQ844VE132`, `OAIQ844VE137` and `OAIQ844VE138` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE173`, `OAIQ844VE175`, `OAIQ844VE176`, `OAIQ844VE178`, `OAIQ844VE179` and `OAIQ844VE181`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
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
import Definitions.hex_43.hex_8a.Def_OAIQ844VE130
import Definitions.hex_d2.hex_21.Def_OAIQ844VE132
import Definitions.hex_1a.hex_7f.Def_OAIQ844VE137
import Definitions.hex_32.hex_8f.Def_OAIQ844VE138

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
theorem ec73929_3569_1_34 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.s B K H a)) B :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.hs' B K H a

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

@[reducible] noncomputable def ec26791_1900_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_22

@[reducible] noncomputable def ec26791_1900_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_22

@[reducible] noncomputable def ec26791_1900_1_47 :
    Nat :=
  ec26791_1900_1_44 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_50 :
    Nat :=
  ec26791_1900_1_34 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_58

@[reducible] noncomputable def ec26791_1900_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_60

@[reducible] noncomputable def ec26791_1900_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_54

@[reducible] noncomputable def ec26791_1900_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_49

@[reducible] noncomputable def ec26791_1900_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_55

@[reducible] noncomputable def ec26791_1900_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_51

@[reducible] noncomputable def ec26791_1900_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_52

@[reducible] noncomputable def ec26791_1900_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_55

@[reducible] noncomputable def ec26791_1900_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_58

@[reducible] noncomputable def ec26791_1900_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_51

@[reducible] noncomputable def ec26791_1900_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_60

@[reducible] noncomputable def ec26791_1900_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_57

@[reducible] noncomputable def ec26791_1900_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_57

@[reducible] noncomputable def ec26791_1900_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_52

@[reducible] noncomputable def ec26791_1900_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_54

@[reducible] noncomputable def ec26791_1900_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_49

theorem ec26791_1900_1_85 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1900_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1900_1_57 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9012) ec26791_1900_1_57

theorem ec26791_1900_1_86 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1900_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18044) ec26791_1900_1_54

@[reducible] noncomputable def ec26791_1900_1_87 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_1900_1_50

theorem ec26791_1900_1_88 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1900_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1900_1_54 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18044) ec26791_1900_1_54

@[reducible] noncomputable def ec26791_1900_1_90 :
    Nat :=
  ec26791_1900_1_66 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_91 :
    Nat :=
  ec26791_1900_1_80 (nat_lit 1)

theorem ec26791_1900_1_92 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1900_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9012) ec26791_1900_1_57

@[reducible] noncomputable def ec26791_1900_1_93 :
    Nat :=
  ec26791_1900_1_34 ec26791_1900_1_3

@[reducible] noncomputable def ec26791_1900_1_94 :
    Nat :=
  ec26791_1900_1_78 (nat_lit 1)

theorem ec26791_1900_1_95 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1900_1_54), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 s ec26791_1900_1_54 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18044) ec26791_1900_1_54

@[reducible] noncomputable def ec26791_1900_1_96 :
    Nat :=
  ec26791_1900_1_64 (nat_lit 1)

theorem ec26791_1900_1_97 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1900_1_57) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1900_1_57 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9012) ec26791_1900_1_57

@[reducible] noncomputable def ec26791_1900_1_98 :
    Nat :=
  ec26791_1900_1_68 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_100 :
    Nat :=
  ec26791_1900_1_61 (nat_lit 1)

theorem ec26791_1900_1_101 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) ec26791_1900_1_54) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1900_1_54 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_54 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18044) ec26791_1900_1_54

@[reducible] noncomputable def ec26791_1900_1_102 :
    Nat :=
  ec26791_1900_1_72 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_103 :
    Nat :=
  ec26791_1900_1_75 (nat_lit 1)

theorem ec26791_1900_1_104 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1900_1_57) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1900_1_57 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1900_1_57 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9012) ec26791_1900_1_57 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1900_1_57 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec26791_1900_1_57

@[reducible] noncomputable def ec26791_1900_1_106 :
    Nat :=
  ec26791_1900_1_84 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_107 :
    Nat :=
  ec26791_1900_1_63 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_108 :
    Nat :=
  ec26791_1900_1_62 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_109 :
    Nat :=
  ec26791_1900_1_83 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_110 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_1900_1_47

@[reducible] noncomputable def ec26791_1900_1_111 :
    Nat :=
  ec26791_1900_1_76 (nat_lit 1)

theorem ec26791_1900_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec26791_1900_1_57), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 s ec26791_1900_1_57 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9012) ec26791_1900_1_57

@[reducible] noncomputable def ec26791_1900_1_114 :
    Nat :=
  ec26791_1900_1_82 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_115 :
    Nat :=
  ec26791_1900_1_74 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_116 :
    Nat :=
  ec26791_1900_1_65 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_112

@[reducible] noncomputable def ec26791_1900_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_99

@[reducible] noncomputable def ec26791_1900_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_99

@[reducible] noncomputable def ec26791_1900_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_112

@[reducible] noncomputable def ec26791_1900_1_121 :
    Nat :=
  ec26791_1900_1_72 ec26791_1900_1_9

@[reducible] noncomputable def ec26791_1900_1_122 :
    Nat :=
  ec26791_1900_1_118 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_124 :
    Nat :=
  ec26791_1900_1_119 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_125 :
    Nat :=
  Nat.mul (nat_lit 595) ec26791_1900_1_98

@[reducible] noncomputable def ec26791_1900_1_127 :
    Nat :=
  ec26791_1900_1_82 ec26791_1900_1_0

@[reducible] noncomputable def ec26791_1900_1_128 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_1900_1_116

@[reducible] noncomputable def ec26791_1900_1_130 :
    Nat :=
  ec26791_1900_1_117 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_132 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_1900_1_115

@[reducible] noncomputable def ec26791_1900_1_134 :
    Nat :=
  Nat.mul (nat_lit 297) ec26791_1900_1_106

@[reducible] noncomputable def ec26791_1900_1_136 :
    Nat :=
  ec26791_1900_1_64 ec26791_1900_1_2

@[reducible] noncomputable def ec26791_1900_1_137 :
    Nat :=
  ec26791_1900_1_78 ec26791_1900_1_11

@[reducible] noncomputable def ec26791_1900_1_138 :
    Nat :=
  ec26791_1900_1_74 ec26791_1900_1_5

@[reducible] noncomputable def ec26791_1900_1_140 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_1900_1_115

@[reducible] noncomputable def ec26791_1900_1_142 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_1900_1_91

@[reducible] noncomputable def ec26791_1900_1_143 :
    Nat :=
  ec26791_1900_1_80 ec26791_1900_1_11

@[reducible] noncomputable def ec26791_1900_1_145 :
    Nat :=
  ec26791_1900_1_84 ec26791_1900_1_2

@[reducible] noncomputable def ec26791_1900_1_147 :
    Nat :=
  ec26791_1900_1_65 ec26791_1900_1_9

@[reducible] noncomputable def ec26791_1900_1_148 :
    Nat :=
  ec26791_1900_1_76 ec26791_1900_1_13

@[reducible] noncomputable def ec26791_1900_1_149 :
    Nat :=
  ec26791_1900_1_62 ec26791_1900_1_13

@[reducible] noncomputable def ec26791_1900_1_150 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_1900_1_109

@[reducible] noncomputable def ec26791_1900_1_151 :
    Nat :=
  ec26791_1900_1_75 ec26791_1900_1_6

@[reducible] noncomputable def ec26791_1900_1_152 :
    Nat :=
  ec26791_1900_1_66 ec26791_1900_1_6

@[reducible] noncomputable def ec26791_1900_1_154 :
    Nat :=
  Nat.mul (nat_lit 4255) ec26791_1900_1_107

@[reducible] noncomputable def ec26791_1900_1_155 :
    Nat :=
  ec26791_1900_1_120 (nat_lit 1)

@[reducible] noncomputable def ec26791_1900_1_157 :
    Nat :=
  ec26791_1900_1_83 ec26791_1900_1_4

@[reducible] noncomputable def ec26791_1900_1_158 :
    Nat :=
  Nat.mul (nat_lit 53125) ec26791_1900_1_100

@[reducible] noncomputable def ec26791_1900_1_159 :
    Nat :=
  ec26791_1900_1_68 ec26791_1900_1_0

@[reducible] noncomputable def ec26791_1900_1_160 :
    Nat :=
  Nat.mul (nat_lit 2125) ec26791_1900_1_94

@[reducible] noncomputable def ec26791_1900_1_161 :
    Nat :=
  ec26791_1900_1_61 ec26791_1900_1_5

@[reducible] noncomputable def ec26791_1900_1_162 :
    Nat :=
  ec26791_1900_1_63 ec26791_1900_1_4

@[reducible] noncomputable def ec26791_1900_1_163 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec26791_1900_1_87

theorem ec26791_1900_1_167 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1900_1_20)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1900_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec26791_1900_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1900_1_20) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1900_1_20 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec26791_1900_1_168 :
    Nat :=
  ec26791_1900_1_64 ec26791_1900_1_33

@[reducible] noncomputable def ec26791_1900_1_169 :
    Nat :=
  ec26791_1900_1_65 ec26791_1900_1_26

@[reducible] noncomputable def ec26791_1900_1_170 :
    Nat :=
  ec26791_1900_1_83 ec26791_1900_1_21

@[reducible] noncomputable def ec26791_1900_1_171 :
    Nat :=
  Nat.mul (nat_lit 595) ec26791_1900_1_151

@[reducible] noncomputable def ec26791_1900_1_172 :
    Nat :=
  ec26791_1900_1_61 ec26791_1900_1_29

@[reducible] noncomputable def ec26791_1900_1_173 :
    Nat :=
  ec26791_1900_1_80 ec26791_1900_1_31

@[reducible] noncomputable def ec26791_1900_1_174 :
    Nat :=
  ec26791_1900_1_82 ec26791_1900_1_24

@[reducible] noncomputable def ec26791_1900_1_175 :
    Nat :=
  ec26791_1900_1_74 ec26791_1900_1_29

@[reducible] noncomputable def ec26791_1900_1_176 :
    Nat :=
  ec26791_1900_1_120 ec26791_1900_1_7

@[reducible] noncomputable def ec26791_1900_1_177 :
    Nat :=
  ec26791_1900_1_66 ec26791_1900_1_28

@[reducible] noncomputable def ec26791_1900_1_178 :
    Nat :=
  Nat.mul (nat_lit 1485) ec26791_1900_1_122

@[reducible] noncomputable def ec26791_1900_1_179 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_1900_1_137

@[reducible] noncomputable def ec26791_1900_1_180 :
    Nat :=
  ec26791_1900_1_119 ec26791_1900_1_12

@[reducible] noncomputable def ec26791_1900_1_181 :
    Nat :=
  ec26791_1900_1_84 ec26791_1900_1_33

@[reducible] noncomputable def ec26791_1900_1_182 :
    Nat :=
  ec26791_1900_1_118 ec26791_1900_1_12

@[reducible] noncomputable def ec26791_1900_1_183 :
    Nat :=
  ec26791_1900_1_76 ec26791_1900_1_25

@[reducible] noncomputable def ec26791_1900_1_184 :
    Nat :=
  ec26791_1900_1_62 ec26791_1900_1_25

@[reducible] noncomputable def ec26791_1900_1_185 :
    Nat :=
  Nat.mul (nat_lit 2975) ec26791_1900_1_155

@[reducible] noncomputable def ec26791_1900_1_186 :
    Nat :=
  Nat.mul (nat_lit 594) ec26791_1900_1_149

@[reducible] noncomputable def ec26791_1900_1_187 :
    Nat :=
  Nat.mul (nat_lit 16) ec26791_1900_1_138

@[reducible] noncomputable def ec26791_1900_1_188 :
    Nat :=
  ec26791_1900_1_72 ec26791_1900_1_26

@[reducible] noncomputable def ec26791_1900_1_189 :
    Nat :=
  ec26791_1900_1_117 ec26791_1900_1_7

@[reducible] noncomputable def ec26791_1900_1_190 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_1900_1_157

@[reducible] noncomputable def ec26791_1900_1_191 :
    Nat :=
  ec26791_1900_1_75 ec26791_1900_1_28

@[reducible] noncomputable def ec26791_1900_1_192 :
    Nat :=
  ec26791_1900_1_68 ec26791_1900_1_24

@[reducible] noncomputable def ec26791_1900_1_193 :
    Nat :=
  ec26791_1900_1_63 ec26791_1900_1_21

@[reducible] noncomputable def ec26791_1900_1_194 :
    Nat :=
  ec26791_1900_1_78 ec26791_1900_1_31

@[reducible] noncomputable def ec26791_1900_1_195 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6731919)) ec26791_1900_1_140

@[reducible] noncomputable def ec26791_1900_1_196 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_1900_1_172

@[reducible] noncomputable def ec26791_1900_1_197 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_1900_1_168

@[reducible] noncomputable def ec26791_1900_1_198 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_1900_1_173

@[reducible] noncomputable def ec26791_1900_1_199 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_1900_1_188

@[reducible] noncomputable def ec26791_1900_1_200 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_1900_1_192

@[reducible] noncomputable def ec26791_1900_1_201 :
    Nat :=
  ec26791_1900_1_118 ec26791_1900_1_27

@[reducible] noncomputable def ec26791_1900_1_202 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_1900_1_183

@[reducible] noncomputable def ec26791_1900_1_203 :
    Nat :=
  ec26791_1900_1_117 ec26791_1900_1_32

@[reducible] noncomputable def ec26791_1900_1_204 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_1900_1_169

@[reducible] noncomputable def ec26791_1900_1_205 :
    Nat :=
  ec26791_1900_1_119 ec26791_1900_1_27

@[reducible] noncomputable def ec26791_1900_1_206 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_1900_1_170

@[reducible] noncomputable def ec26791_1900_1_207 :
    Nat :=
  ec26791_1900_1_120 ec26791_1900_1_32

@[reducible] noncomputable def ec26791_1900_1_208 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_1900_1_177

@[reducible] noncomputable def ec26791_1900_1_209 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_1900_1_174

@[reducible] noncomputable def ec26791_1900_1_210 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_1900_1_181

@[reducible] noncomputable def ec26791_1900_1_211 :
    Nat :=
  ec26791_1900_1_118 ec26791_1900_1_56

@[reducible] noncomputable def ec26791_1900_1_212 :
    Nat :=
  ec26791_1900_1_119 ec26791_1900_1_56

@[reducible] noncomputable def ec26791_1900_1_213 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_1900_1_201

@[reducible] noncomputable def ec26791_1900_1_214 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_1900_1_207

@[reducible] noncomputable def ec26791_1900_1_215 :
    Nat :=
  ec26791_1900_1_120 ec26791_1900_1_48

@[reducible] noncomputable def ec26791_1900_1_216 :
    Nat :=
  ec26791_1900_1_117 ec26791_1900_1_48

@[reducible] noncomputable def ec26791_1900_1_217 :
    Nat :=
  Nat.mul (nat_lit 64) ec26791_1900_1_212

@[reducible] noncomputable def ec26791_1900_1_218 :
    Nat :=
  Nat.add ec26791_1900_1_110 ec26791_1900_1_93

@[reducible] noncomputable def ec26791_1900_1_220 :
    Nat :=
  Nat.mul (nat_lit 128) ec26791_1900_1_216

@[reducible] noncomputable def ec26791_1900_1_228 :
    Nat :=
  Nat.add ec26791_1900_1_108 ec26791_1900_1_148

@[reducible] noncomputable def ec26791_1900_1_230 :
    Nat :=
  Nat.add ec26791_1900_1_152 ec26791_1900_1_103

@[reducible] noncomputable def ec26791_1900_1_232 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec26791_1900_1_228

@[reducible] noncomputable def ec26791_1900_1_233 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec26791_1900_1_230

@[reducible] noncomputable def ec26791_1900_1_234 :
    Nat :=
  Nat.add ec26791_1900_1_158 ec26791_1900_1_187

@[reducible] noncomputable def ec26791_1900_1_235 :
    Nat :=
  Nat.add ec26791_1900_1_170 ec26791_1900_1_162

@[reducible] noncomputable def ec26791_1900_1_236 :
    Nat :=
  Nat.add ec26791_1900_1_157 ec26791_1900_1_193

@[reducible] noncomputable def ec26791_1900_1_237 :
    Nat :=
  Nat.add ec26791_1900_1_161 ec26791_1900_1_175

@[reducible] noncomputable def ec26791_1900_1_238 :
    Nat :=
  Nat.add ec26791_1900_1_194 ec26791_1900_1_143

@[reducible] noncomputable def ec26791_1900_1_239 :
    Nat :=
  Nat.add ec26791_1900_1_190 ec26791_1900_1_154

@[reducible] noncomputable def ec26791_1900_1_240 :
    Nat :=
  Nat.add ec26791_1900_1_210 ec26791_1900_1_136

@[reducible] noncomputable def ec26791_1900_1_241 :
    Nat :=
  Nat.add ec26791_1900_1_122 ec26791_1900_1_205

@[reducible] noncomputable def ec26791_1900_1_242 :
    Nat :=
  Nat.add ec26791_1900_1_206 ec26791_1900_1_154

@[reducible] noncomputable def ec26791_1900_1_243 :
    Nat :=
  Nat.add ec26791_1900_1_134 ec26791_1900_1_197

@[reducible] noncomputable def ec26791_1900_1_244 :
    Nat :=
  Nat.add ec26791_1900_1_209 ec26791_1900_1_125

@[reducible] noncomputable def ec26791_1900_1_245 :
    Nat :=
  Nat.add ec26791_1900_1_203 ec26791_1900_1_155

@[reducible] noncomputable def ec26791_1900_1_246 :
    Nat :=
  Nat.add ec26791_1900_1_127 ec26791_1900_1_200

@[reducible] noncomputable def ec26791_1900_1_247 :
    Nat :=
  Nat.add ec26791_1900_1_128 ec26791_1900_1_199

@[reducible] noncomputable def ec26791_1900_1_248 :
    Nat :=
  Nat.add ec26791_1900_1_160 ec26791_1900_1_198

@[reducible] noncomputable def ec26791_1900_1_249 :
    Nat :=
  Nat.add ec26791_1900_1_204 ec26791_1900_1_121

@[reducible] noncomputable def ec26791_1900_1_250 :
    Nat :=
  Nat.add ec26791_1900_1_196 ec26791_1900_1_132

@[reducible] noncomputable def ec26791_1900_1_251 :
    Nat :=
  ec26791_1900_1_1 ec26791_1900_1_236

@[reducible] noncomputable def ec26791_1900_1_252 :
    Nat :=
  ec26791_1900_1_10 ec26791_1900_1_238

@[reducible] noncomputable def ec26791_1900_1_253 :
    Nat :=
  ec26791_1900_1_1 ec26791_1900_1_234

@[reducible] noncomputable def ec26791_1900_1_254 :
    Nat :=
  ec26791_1900_1_1 ec26791_1900_1_235

@[reducible] noncomputable def ec26791_1900_1_255 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec26791_1900_1_237

@[reducible] noncomputable def ec26791_1900_1_257 :
    Nat :=
  Nat.add ec26791_1900_1_186 ec26791_1900_1_202

@[reducible] noncomputable def ec26791_1900_1_258 :
    Nat :=
  Nat.add ec26791_1900_1_208 ec26791_1900_1_171

@[reducible] noncomputable def ec26791_1900_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec26791_1900_1_241

@[reducible] noncomputable def ec26791_1900_1_260 :
    Nat :=
  ec26791_1900_1_8 ec26791_1900_1_244

@[reducible] noncomputable def ec26791_1900_1_261 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec26791_1900_1_245

@[reducible] noncomputable def ec26791_1900_1_262 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec26791_1900_1_247

@[reducible] noncomputable def ec26791_1900_1_263 :
    Nat :=
  ec26791_1900_1_8 ec26791_1900_1_243

@[reducible] noncomputable def ec26791_1900_1_264 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec26791_1900_1_250

@[reducible] noncomputable def ec26791_1900_1_265 :
    Nat :=
  ec26791_1900_1_1 ec26791_1900_1_240

@[reducible] noncomputable def ec26791_1900_1_266 :
    Nat :=
  ec26791_1900_1_10 ec26791_1900_1_249

@[reducible] noncomputable def ec26791_1900_1_267 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec26791_1900_1_246

@[reducible] noncomputable def ec26791_1900_1_273 :
    Nat :=
  Nat.add ec26791_1900_1_178 ec26791_1900_1_217

@[reducible] noncomputable def ec26791_1900_1_274 :
    Nat :=
  Nat.add ec26791_1900_1_220 ec26791_1900_1_185

@[reducible] noncomputable def ec26791_1900_1_275 :
    Nat :=
  Nat.add ec26791_1900_1_213 ec26791_1900_1_211

@[reducible] noncomputable def ec26791_1900_1_276 :
    Nat :=
  Nat.add ec26791_1900_1_214 ec26791_1900_1_215

theorem ec26791_1900_1_283 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271

theorem ec26791_1900_1_284 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271

theorem ec26791_1900_1_285 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271 ec26791_1900_1_52 ec26791_1900_1_271 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271

theorem ec26791_1900_1_286 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_52 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271

theorem ec26791_1900_1_288 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270

theorem ec26791_1900_1_291 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270 ec26791_1900_1_49 ec26791_1900_1_270 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270

theorem ec26791_1900_1_292 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270

theorem ec26791_1900_1_294 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270

theorem ec26791_1900_1_295 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_293 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_293 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1900_1_293

theorem ec26791_1900_1_296 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_287 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_287 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1900_1_287

theorem ec26791_1900_1_297 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_293 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1900_1_293

theorem ec26791_1900_1_298 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_287 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1900_1_287

theorem ec26791_1900_1_299 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_293 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1900_1_293

theorem ec26791_1900_1_300 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1900_1_287

@[reducible] noncomputable def ec26791_1900_1_301 :
    Nat :=
  Nat.add ec26791_1900_1_195 ec26791_1900_1_255

@[reducible] noncomputable def ec26791_1900_1_308 :
    Nat :=
  Nat.add ec26791_1900_1_275 ec26791_1900_1_180

@[reducible] noncomputable def ec26791_1900_1_309 :
    Nat :=
  Nat.add ec26791_1900_1_189 ec26791_1900_1_276

@[reducible] noncomputable def ec26791_1900_1_310 :
    Nat :=
  ec26791_1900_1_10 ec26791_1900_1_308

@[reducible] noncomputable def ec26791_1900_1_311 :
    Nat :=
  ec26791_1900_1_1 ec26791_1900_1_309

theorem ec26791_1900_1_315 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302

theorem ec26791_1900_1_316 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302 ec26791_1900_1_112 ec26791_1900_1_302 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302

theorem ec26791_1900_1_318 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303 ec26791_1900_1_99 ec26791_1900_1_303 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303

theorem ec26791_1900_1_319 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303

theorem ec26791_1900_1_320 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302

theorem ec26791_1900_1_321 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303

theorem ec26791_1900_1_322 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303

theorem ec26791_1900_1_324 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302

theorem ec26791_1900_1_325 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_317 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_317 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1900_1_317

theorem ec26791_1900_1_326 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_323 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_323 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1900_1_323

theorem ec26791_1900_1_327 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_323 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_323 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1900_1_323

theorem ec26791_1900_1_328 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_323 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_323 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_323 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1900_1_323

theorem ec26791_1900_1_329 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_317 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1900_1_317

theorem ec26791_1900_1_330 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1900_1_317

theorem ec26791_1900_1_331 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_323 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1900_1_323

theorem ec26791_1900_1_332 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_317 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_317 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_317 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1900_1_317

theorem ec26791_1900_1_333 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_323 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1900_1_323

@[reducible] noncomputable def ec26791_1900_1_334 :
    Nat :=
  Nat.add ec26791_1900_1_248 ec26791_1900_1_252

theorem ec26791_1900_1_335 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_317 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_317 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1900_1_317

theorem ec26791_1900_1_337 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_58 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g)

theorem ec26791_1900_1_338 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305 ec26791_1900_1_51 ec26791_1900_1_305 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305

theorem ec26791_1900_1_340 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307

theorem ec26791_1900_1_341 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g)

theorem ec26791_1900_1_342 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_55 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g)

theorem ec26791_1900_1_343 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307

theorem ec26791_1900_1_344 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g)

theorem ec26791_1900_1_345 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_55 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g)

theorem ec26791_1900_1_346 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27216384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27216384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27216384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_58 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g)

theorem ec26791_1900_1_347 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307 ec26791_1900_1_60 ec26791_1900_1_307 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307

theorem ec26791_1900_1_348 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_60 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307

theorem ec26791_1900_1_349 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305

theorem ec26791_1900_1_351 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_51 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305

theorem ec26791_1900_1_352 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g) ec26791_1900_1_55 (ec26791_1900_1_304 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g)

theorem ec26791_1900_1_353 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g) ec26791_1900_1_58 (ec26791_1900_1_306 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g)

theorem ec26791_1900_1_355 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_51 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305

theorem ec26791_1900_1_356 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_336 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_336 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1900_1_336

theorem ec26791_1900_1_357 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_336 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1900_1_336

theorem ec26791_1900_1_358 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_354 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_354 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_1900_1_354 g)

theorem ec26791_1900_1_359 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_354 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_354 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_1900_1_354 g)

theorem ec26791_1900_1_360 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_339 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_339 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_1900_1_339 g)

theorem ec26791_1900_1_361 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_350 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_350 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_350 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1900_1_350

theorem ec26791_1900_1_362 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_339 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_339 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_1900_1_339 g)

theorem ec26791_1900_1_363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_354 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_354 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_354 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_1900_1_354 g)

theorem ec26791_1900_1_364 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_339 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_339 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_1900_1_339 g)

theorem ec26791_1900_1_365 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_350 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_350 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1900_1_350

theorem ec26791_1900_1_366 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1900_1_336

theorem ec26791_1900_1_367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_354 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_1900_1_354 g)

theorem ec26791_1900_1_368 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_354 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_354 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_1900_1_354 g)

theorem ec26791_1900_1_369 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_1900_1_354 g)

theorem ec26791_1900_1_370 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_350 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_350 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1900_1_350

@[reducible] noncomputable def ec26791_1900_1_371 :
    Nat :=
  Nat.add ec26791_1900_1_264 ec26791_1900_1_253

theorem ec26791_1900_1_372 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312

theorem ec26791_1900_1_373 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312

theorem ec26791_1900_1_374 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312 ec26791_1900_1_22 ec26791_1900_1_312 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312

theorem ec26791_1900_1_383 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 ec26791_1900_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1900_1_57 ec26791_1900_1_381) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_57 d) :=
  ec26791_1900_1_85 ec26791_1900_1_381

theorem ec26791_1900_1_384 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 (ec26791_1900_1_379 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 (ec26791_1900_1_379 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_92 (ec26791_1900_1_379 g)

theorem ec26791_1900_1_385 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 ec26791_1900_1_378 ec26791_1900_1_54 ec26791_1900_1_378 :=
  ec26791_1900_1_95 ec26791_1900_1_378

theorem ec26791_1900_1_386 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 (ec26791_1900_1_379 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1900_1_57 (ec26791_1900_1_379 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_57 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_97 (ec26791_1900_1_379 g)

theorem ec26791_1900_1_387 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 (ec26791_1900_1_380 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1900_1_54 (ec26791_1900_1_380 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_54 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_88 (ec26791_1900_1_380 g)

theorem ec26791_1900_1_390 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 (ec26791_1900_1_380 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 (ec26791_1900_1_380 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_86 (ec26791_1900_1_380 g)

theorem ec26791_1900_1_391 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 ec26791_1900_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1900_1_54 ec26791_1900_1_378) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_54 d) :=
  ec26791_1900_1_88 ec26791_1900_1_378

theorem ec26791_1900_1_392 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 ec26791_1900_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1900_1_54 ec26791_1900_1_378) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_54 d) :=
  ec26791_1900_1_101 ec26791_1900_1_378

theorem ec26791_1900_1_393 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 ec26791_1900_1_381 ec26791_1900_1_57 ec26791_1900_1_381 :=
  ec26791_1900_1_113 ec26791_1900_1_381

theorem ec26791_1900_1_394 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 (ec26791_1900_1_380 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec26791_1900_1_54 (ec26791_1900_1_380 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_54 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_101 (ec26791_1900_1_380 g)

theorem ec26791_1900_1_396 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 ec26791_1900_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1900_1_57 ec26791_1900_1_381) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_57 d) :=
  ec26791_1900_1_97 ec26791_1900_1_381

theorem ec26791_1900_1_397 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 (ec26791_1900_1_379 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec26791_1900_1_57 (ec26791_1900_1_379 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_57 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_85 (ec26791_1900_1_379 g)

theorem ec26791_1900_1_399 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 (ec26791_1900_1_380 g) ec26791_1900_1_54 (ec26791_1900_1_380 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_95 (ec26791_1900_1_380 g)

theorem ec26791_1900_1_400 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 ec26791_1900_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 ec26791_1900_1_378 d t :=
  ec26791_1900_1_86 ec26791_1900_1_378

theorem ec26791_1900_1_401 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 ec26791_1900_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 ec26791_1900_1_381 d t :=
  ec26791_1900_1_92 ec26791_1900_1_381

theorem ec26791_1900_1_402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 (ec26791_1900_1_379 g) ec26791_1900_1_57 (ec26791_1900_1_379 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_113 (ec26791_1900_1_379 g)

theorem ec26791_1900_1_403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_389 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_389 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_1900_1_389 g)

theorem ec26791_1900_1_404 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_388 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_388 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1900_1_388

theorem ec26791_1900_1_405 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1900_1_398

theorem ec26791_1900_1_406 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_395 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_395 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_1900_1_395 g)

theorem ec26791_1900_1_407 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_395 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_395 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_1900_1_395 g)

theorem ec26791_1900_1_408 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_389 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_389 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_389 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_1900_1_389 g)

theorem ec26791_1900_1_409 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_388 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_388 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1900_1_388

theorem ec26791_1900_1_410 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_389 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1900_1_389 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_1900_1_389 g)

theorem ec26791_1900_1_411 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_398 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_1900_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_1900_1_398

@[reducible] noncomputable def ec26791_1900_1_412 :
    Nat :=
  Nat.add ec26791_1900_1_273 ec26791_1900_1_310

@[reducible] noncomputable def ec26791_1900_1_413 :
    Nat :=
  Nat.add ec26791_1900_1_274 ec26791_1900_1_311

theorem ec26791_1900_1_414 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271 ec26791_1900_1_24 ec26791_1900_1_226 :=
  ec26791_1900_1_284 ec26791_1900_1_24 ec26791_1900_1_18 ec26791_1900_1_226 ec26791_1900_1_285

theorem ec26791_1900_1_415 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270 ec26791_1900_1_33 ec26791_1900_1_225 :=
  ec26791_1900_1_288 ec26791_1900_1_33 ec26791_1900_1_18 ec26791_1900_1_225 ec26791_1900_1_291

theorem ec26791_1900_1_416 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303 ec26791_1900_1_56 ec26791_1900_1_268 :=
  ec26791_1900_1_319 ec26791_1900_1_56 ec26791_1900_1_14 ec26791_1900_1_268 ec26791_1900_1_318

theorem ec26791_1900_1_417 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302 ec26791_1900_1_48 ec26791_1900_1_269 :=
  ec26791_1900_1_324 ec26791_1900_1_48 ec26791_1900_1_14 ec26791_1900_1_269 ec26791_1900_1_316

theorem ec26791_1900_1_418 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305 ec26791_1900_1_28 ec26791_1900_1_280 :=
  ec26791_1900_1_349 ec26791_1900_1_28 ec26791_1900_1_18 ec26791_1900_1_280 ec26791_1900_1_338

theorem ec26791_1900_1_419 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307 ec26791_1900_1_25 ec26791_1900_1_278 :=
  ec26791_1900_1_343 ec26791_1900_1_25 ec26791_1900_1_18 ec26791_1900_1_278 ec26791_1900_1_347

theorem ec26791_1900_1_420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g) ec26791_1900_1_26 (ec26791_1900_1_281 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_344 g ec26791_1900_1_26 (ec26791_1900_1_16 g) (ec26791_1900_1_281 g) (ec26791_1900_1_352 g)

theorem ec26791_1900_1_421 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g) ec26791_1900_1_29 (ec26791_1900_1_279 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_341 g ec26791_1900_1_29 (ec26791_1900_1_19 g) (ec26791_1900_1_279 g) (ec26791_1900_1_353 g)

theorem ec26791_1900_1_422 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271 ec26791_1900_1_0 ec26791_1900_1_141 :=
  ec26791_1900_1_284 ec26791_1900_1_0 ec26791_1900_1_14 ec26791_1900_1_141 ec26791_1900_1_414

theorem ec26791_1900_1_423 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec26791_1900_1_49 ec26791_1900_1_270 ec26791_1900_1_2 ec26791_1900_1_146 :=
  ec26791_1900_1_288 ec26791_1900_1_2 ec26791_1900_1_14 ec26791_1900_1_146 ec26791_1900_1_415

theorem ec26791_1900_1_424 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312 ec26791_1900_1_3 ec26791_1900_1_131 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312 ec26791_1900_1_3 ec26791_1900_1_277 ec26791_1900_1_131 ec26791_1900_1_374

theorem ec26791_1900_1_425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 (ec26791_1900_1_380 g) ec26791_1900_1_21 ec26791_1900_1_313 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_390 g ec26791_1900_1_21 (ec26791_1900_1_19 g) ec26791_1900_1_313 (ec26791_1900_1_399 g)

theorem ec26791_1900_1_426 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 ec26791_1900_1_381 ec26791_1900_1_31 ec26791_1900_1_314 :=
  ec26791_1900_1_401 ec26791_1900_1_31 ec26791_1900_1_17 ec26791_1900_1_314 ec26791_1900_1_393

theorem ec26791_1900_1_427 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 ec26791_1900_1_378 ec26791_1900_1_21 ec26791_1900_1_313 :=
  ec26791_1900_1_400 ec26791_1900_1_21 ec26791_1900_1_17 ec26791_1900_1_313 ec26791_1900_1_385

theorem ec26791_1900_1_428 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 (ec26791_1900_1_379 g) ec26791_1900_1_31 (ec26791_1900_1_223 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_384 g ec26791_1900_1_31 ec26791_1900_1_282 (ec26791_1900_1_223 g) (ec26791_1900_1_402 g)

theorem ec26791_1900_1_429 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303 ec26791_1900_1_27 ec26791_1900_1_222 :=
  ec26791_1900_1_319 ec26791_1900_1_27 ec26791_1900_1_15 ec26791_1900_1_222 ec26791_1900_1_416

theorem ec26791_1900_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302 ec26791_1900_1_32 ec26791_1900_1_224 :=
  ec26791_1900_1_324 ec26791_1900_1_32 ec26791_1900_1_15 ec26791_1900_1_224 ec26791_1900_1_417

theorem ec26791_1900_1_431 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 875856) ec26791_1900_1_55 (ec26791_1900_1_304 g) ec26791_1900_1_9 ec26791_1900_1_129 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_344 g ec26791_1900_1_9 (ec26791_1900_1_227 g) ec26791_1900_1_129 (ec26791_1900_1_420 g)

theorem ec26791_1900_1_432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec26791_1900_1_60 ec26791_1900_1_307 ec26791_1900_1_13 ec26791_1900_1_156 :=
  ec26791_1900_1_343 ec26791_1900_1_13 ec26791_1900_1_229 ec26791_1900_1_156 ec26791_1900_1_419

theorem ec26791_1900_1_433 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305 ec26791_1900_1_6 ec26791_1900_1_153 :=
  ec26791_1900_1_349 ec26791_1900_1_6 ec26791_1900_1_229 ec26791_1900_1_153 ec26791_1900_1_418

theorem ec26791_1900_1_434 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g) ec26791_1900_1_5 ec26791_1900_1_133 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_341 g ec26791_1900_1_5 (ec26791_1900_1_227 g) ec26791_1900_1_133 (ec26791_1900_1_421 g)

theorem ec26791_1900_1_435 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 (ec26791_1900_1_379 g) ec26791_1900_1_11 ec26791_1900_1_144 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_384 g ec26791_1900_1_11 (ec26791_1900_1_16 g) ec26791_1900_1_144 (ec26791_1900_1_428 g)

theorem ec26791_1900_1_436 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303 ec26791_1900_1_12 ec26791_1900_1_135 :=
  ec26791_1900_1_319 ec26791_1900_1_12 ec26791_1900_1_17 ec26791_1900_1_135 ec26791_1900_1_429

theorem ec26791_1900_1_437 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302 ec26791_1900_1_7 ec26791_1900_1_123 :=
  ec26791_1900_1_324 ec26791_1900_1_7 ec26791_1900_1_17 ec26791_1900_1_123 ec26791_1900_1_430

theorem ec26791_1900_1_438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27216384) ec26791_1900_1_58 (ec26791_1900_1_306 g)) ec26791_1900_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_58 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_337 g (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27216384)) (ec26791_1900_1_434 g)

theorem ec26791_1900_1_439 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 (ec26791_1900_1_380 g) ec26791_1900_1_4 ec26791_1900_1_126 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1900_1_390 g ec26791_1900_1_4 ec26791_1900_1_282 ec26791_1900_1_126 (ec26791_1900_1_425 g)

theorem ec26791_1900_1_440 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18044) ec26791_1900_1_54 ec26791_1900_1_378 ec26791_1900_1_4 ec26791_1900_1_126 :=
  ec26791_1900_1_400 ec26791_1900_1_4 ec26791_1900_1_282 ec26791_1900_1_126 ec26791_1900_1_427

theorem ec26791_1900_1_441 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec26791_1900_1_57 ec26791_1900_1_381 ec26791_1900_1_11 ec26791_1900_1_144 :=
  ec26791_1900_1_401 ec26791_1900_1_11 ec26791_1900_1_282 ec26791_1900_1_144 ec26791_1900_1_426

theorem ec26791_1900_1_442 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302) ec26791_1900_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1900_1_112 (nat_lit 1)) :=
  ec26791_1900_1_320 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164)) ec26791_1900_1_437

theorem ec26791_1900_1_443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec26791_1900_1_99 ec26791_1900_1_303) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_1900_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1900_1_99 (nat_lit 1)) :=
  ec26791_1900_1_322 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec26791_1900_1_436

theorem ec26791_1900_1_444 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1900_1_277 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_1900_1_22 ec26791_1900_1_312 (Nat.add ec26791_1900_1_163 ec26791_1900_1_218) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1900_1_277 (nat_lit 0) (ec26791_1900_1_44 ec26791_1900_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_1900_1_375) (ec26791_1900_1_373 ec26791_1900_1_3 ec26791_1900_1_277 ec26791_1900_1_131 ec26791_1900_1_374) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1900_1_375 ec26791_1900_1_163 ec26791_1900_1_218 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1900_1_375 ec26791_1900_1_87 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_1900_1_375 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1900_1_38 (nat_lit 0) ec26791_1900_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_1900_1_375) (ec26791_1900_1_372 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_1900_1_424) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_1900_1_375 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec26791_1900_1_38) ec26791_1900_1_277 ec26791_1900_1_110 ec26791_1900_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_1900_1_375 ec26791_1900_1_38 ec26791_1900_1_47 (nat_lit 10000000000) (ec26791_1900_1_373 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_1900_1_424)) (ec26791_1900_1_372 ec26791_1900_1_3 ec26791_1900_1_277 ec26791_1900_1_131 ec26791_1900_1_374) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_1900_1_277 ec26791_1900_1_38 Bool.false (nat_lit 10000000000) (nat_lit 0) ec26791_1900_1_256)))

theorem ec26791_1900_1_445 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1900_1_20) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec26791_1900_1_167 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_1900_1_277 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_1900_1_444 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g))

theorem ec26791_1900_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec26791_1900_1_388 (Nat.add ec26791_1900_1_242 ec26791_1900_1_251) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1900_1_388 ec26791_1900_1_242 ec26791_1900_1_251 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1900_1_388 ec26791_1900_1_41 ec26791_1900_1_73 ec26791_1900_1_206 ec26791_1900_1_154 (ec26791_1900_1_404 ec26791_1900_1_17 ec26791_1900_1_170 (nat_lit 128) (ec26791_1900_1_392 ec26791_1900_1_21 ec26791_1900_1_17 ec26791_1900_1_313 ec26791_1900_1_385)) (ec26791_1900_1_409 ec26791_1900_1_38 ec26791_1900_1_107 (nat_lit 4255) (ec26791_1900_1_391 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) ec26791_1900_1_440)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 23164) ec26791_1900_1_112 ec26791_1900_1_302 (Nat.add ec26791_1900_1_261 ec26791_1900_1_413) ec26791_1900_1_41 ec26791_1900_1_73 (Nat.mul (nat_lit 128) ec26791_1900_1_176) (Nat.mul (nat_lit 4255) ec26791_1900_1_130) (ec26791_1900_1_329 ec26791_1900_1_17 ec26791_1900_1_176 (nat_lit 128) (ec26791_1900_1_320 ec26791_1900_1_7 ec26791_1900_1_17 ec26791_1900_1_123 ec26791_1900_1_430)) (ec26791_1900_1_330 ec26791_1900_1_38 ec26791_1900_1_130 (nat_lit 4255) (ec26791_1900_1_315 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164)) ec26791_1900_1_437)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec26791_1900_1_332 ec26791_1900_1_261 ec26791_1900_1_413 Bool.false Bool.false (ec26791_1900_1_325 ec26791_1900_1_245 Bool.false (nat_lit 1279) (ec26791_1900_1_335 ec26791_1900_1_15 ec26791_1900_1_38 ec26791_1900_1_203 ec26791_1900_1_155 (ec26791_1900_1_315 ec26791_1900_1_32 ec26791_1900_1_15 ec26791_1900_1_224 ec26791_1900_1_417) ec26791_1900_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec26791_1900_1_15 ec26791_1900_1_229 ec26791_1900_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec26791_1900_1_15 ec26791_1900_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)) ec26791_1900_1_377))) (ec26791_1900_1_332 ec26791_1900_1_274 ec26791_1900_1_311 Bool.false Bool.false (ec26791_1900_1_335 ec26791_1900_1_46 ec26791_1900_1_71 ec26791_1900_1_220 ec26791_1900_1_185 (ec26791_1900_1_330 ec26791_1900_1_14 ec26791_1900_1_216 (nat_lit 128) (ec26791_1900_1_315 ec26791_1900_1_48 ec26791_1900_1_14 ec26791_1900_1_269 ec26791_1900_1_316)) (ec26791_1900_1_329 ec26791_1900_1_38 ec26791_1900_1_155 (nat_lit 2975) ec26791_1900_1_442) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 35064) ec26791_1900_1_52 ec26791_1900_1_271 (Nat.add ec26791_1900_1_260 ec26791_1900_1_267) ec26791_1900_1_46 ec26791_1900_1_71 (Nat.mul (nat_lit 128) ec26791_1900_1_159) (Nat.mul (nat_lit 2975) ec26791_1900_1_114) (ec26791_1900_1_298 ec26791_1900_1_14 ec26791_1900_1_159 (nat_lit 128) (ec26791_1900_1_283 ec26791_1900_1_0 ec26791_1900_1_14 ec26791_1900_1_141 ec26791_1900_1_414)) (ec26791_1900_1_300 ec26791_1900_1_38 ec26791_1900_1_114 (nat_lit 2975) (ec26791_1900_1_286 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064)) ec26791_1900_1_422)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1900_1_287 ec26791_1900_1_260 ec26791_1900_1_267 Bool.false Bool.false (ec26791_1900_1_296 ec26791_1900_1_244 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec26791_1900_1_287 ec26791_1900_1_35 ec26791_1900_1_81 ec26791_1900_1_209 ec26791_1900_1_125 (ec26791_1900_1_300 ec26791_1900_1_18 ec26791_1900_1_174 (nat_lit 256) (ec26791_1900_1_286 ec26791_1900_1_24 ec26791_1900_1_18 ec26791_1900_1_226 ec26791_1900_1_285)) (ec26791_1900_1_298 ec26791_1900_1_38 ec26791_1900_1_98 (nat_lit 595) (ec26791_1900_1_283 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064)) ec26791_1900_1_422)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5784) ec26791_1900_1_51 ec26791_1900_1_305 (Nat.add ec26791_1900_1_233 ec26791_1900_1_258) ec26791_1900_1_35 ec26791_1900_1_81 (Nat.mul (nat_lit 256) ec26791_1900_1_191) (Nat.mul (nat_lit 595) ec26791_1900_1_90) (ec26791_1900_1_370 ec26791_1900_1_18 ec26791_1900_1_191 (nat_lit 256) (ec26791_1900_1_355 ec26791_1900_1_28 ec26791_1900_1_18 ec26791_1900_1_280 ec26791_1900_1_338)) (ec26791_1900_1_365 ec26791_1900_1_38 ec26791_1900_1_90 (nat_lit 595) (ec26791_1900_1_351 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec26791_1900_1_433)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_1900_1_350 ec26791_1900_1_233 ec26791_1900_1_258 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1900_1_350 ec26791_1900_1_230 Bool.false (nat_lit 594) (ec26791_1900_1_361 ec26791_1900_1_229 ec26791_1900_1_38 ec26791_1900_1_152 ec26791_1900_1_103 (ec26791_1900_1_351 ec26791_1900_1_6 ec26791_1900_1_229 ec26791_1900_1_153 ec26791_1900_1_418) (ec26791_1900_1_355 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec26791_1900_1_433) ec26791_1900_1_377)) (ec26791_1900_1_361 ec26791_1900_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_1900_1_229) ec26791_1900_1_208 ec26791_1900_1_171 (ec26791_1900_1_365 ec26791_1900_1_18 ec26791_1900_1_177 (nat_lit 256) (ec26791_1900_1_351 ec26791_1900_1_28 ec26791_1900_1_18 ec26791_1900_1_280 ec26791_1900_1_338)) (ec26791_1900_1_370 ec26791_1900_1_229 ec26791_1900_1_151 (nat_lit 595) (ec26791_1900_1_355 ec26791_1900_1_6 ec26791_1900_1_229 ec26791_1900_1_153 ec26791_1900_1_418)) ec26791_1900_1_165.2))))) (ec26791_1900_1_296 ec26791_1900_1_246 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_1900_1_287 ec26791_1900_1_14 ec26791_1900_1_40 ec26791_1900_1_127 ec26791_1900_1_200 (ec26791_1900_1_286 ec26791_1900_1_0 ec26791_1900_1_14 ec26791_1900_1_141 ec26791_1900_1_414) (ec26791_1900_1_298 ec26791_1900_1_18 ec26791_1900_1_192 (nat_lit 10) (ec26791_1900_1_283 ec26791_1900_1_24 ec26791_1900_1_18 ec26791_1900_1_226 ec26791_1900_1_285)) ec26791_1900_1_77))))) (ec26791_1900_1_325 ec26791_1900_1_309 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_1900_1_317 ec26791_1900_1_17 ec26791_1900_1_139 ec26791_1900_1_189 ec26791_1900_1_276 (ec26791_1900_1_315 ec26791_1900_1_7 ec26791_1900_1_17 ec26791_1900_1_123 ec26791_1900_1_430) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec26791_1900_1_317 ec26791_1900_1_43 ec26791_1900_1_14 ec26791_1900_1_214 ec26791_1900_1_215 (ec26791_1900_1_329 ec26791_1900_1_15 ec26791_1900_1_207 (nat_lit 10) (ec26791_1900_1_320 ec26791_1900_1_32 ec26791_1900_1_15 ec26791_1900_1_224 ec26791_1900_1_417)) (ec26791_1900_1_320 ec26791_1900_1_48 ec26791_1900_1_14 ec26791_1900_1_269 ec26791_1900_1_316)) ec26791_1900_1_164)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_1900_1_388 ec26791_1900_1_236 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec26791_1900_1_388 ec26791_1900_1_282 ec26791_1900_1_17 ec26791_1900_1_157 ec26791_1900_1_193 (ec26791_1900_1_392 ec26791_1900_1_4 ec26791_1900_1_282 ec26791_1900_1_126 ec26791_1900_1_427) (ec26791_1900_1_391 ec26791_1900_1_21 ec26791_1900_1_17 ec26791_1900_1_313 ec26791_1900_1_385) ec26791_1900_1_382))

theorem ec26791_1900_1_448 :
    @LE.le.{0} Real Real.instLE ec26791_1900_1_289 ec26791_1900_1_73 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 18044) ec26791_1900_1_54 ec26791_1900_1_378 (Nat.add ec26791_1900_1_242 ec26791_1900_1_251) ec26791_1900_1_289 ec26791_1900_1_73 (Nat.mul (nat_lit 128) ec26791_1900_1_162) ec26791_1900_1_150 (ec26791_1900_1_409 ec26791_1900_1_282 ec26791_1900_1_162 (nat_lit 128) (ec26791_1900_1_391 ec26791_1900_1_4 ec26791_1900_1_282 ec26791_1900_1_126 ec26791_1900_1_427)) (ec26791_1900_1_404 ec26791_1900_1_38 ec26791_1900_1_109 (nat_lit 4255) (ec26791_1900_1_392 (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) ec26791_1900_1_440)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec26791_1900_1_447

theorem ec26791_1900_1_452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_395 g) (Nat.add ec26791_1900_1_190 ec26791_1900_1_154) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_1900_1_395 g) ec26791_1900_1_289 ec26791_1900_1_73 ec26791_1900_1_190 ec26791_1900_1_154 (ec26791_1900_1_406 g ec26791_1900_1_282 ec26791_1900_1_157 (nat_lit 128) (ec26791_1900_1_394 g ec26791_1900_1_4 ec26791_1900_1_282 ec26791_1900_1_126 (ec26791_1900_1_425 g))) (ec26791_1900_1_407 g ec26791_1900_1_38 ec26791_1900_1_107 (nat_lit 4255) (ec26791_1900_1_387 g (nat_lit 1) ec26791_1900_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) (ec26791_1900_1_439 g))) ec26791_1900_1_448

theorem ec26791_1900_1_453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_395 g) ec26791_1900_1_254 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1900_1_395 g) (Nat.add ec26791_1900_1_239 ec26791_1900_1_254) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_1900_1_395 g) ec26791_1900_1_239 ec26791_1900_1_254 Bool.false Bool.true (ec26791_1900_1_452 g)

@[reducible] noncomputable def ec26791_1964_1_14 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1964_1_13

@[reducible] noncomputable def ec26791_1964_1_16 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1964_1_13

@[reducible] noncomputable def ec26791_1964_1_18 :
    Nat :=
  ec26791_1964_1_14 (nat_lit 1)

@[reducible] noncomputable def ec26791_1964_1_20 :
    Nat :=
  ec26791_1964_1_16 (nat_lit 1)

@[reducible] noncomputable def ec26791_1964_1_23 :
    Nat :=
  ec26791_1964_1_14 ec26791_1964_1_4

@[reducible] noncomputable def ec26791_1964_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1964_1_34

@[reducible] noncomputable def ec26791_1964_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1964_1_34

@[reducible] noncomputable def ec26791_1964_1_37 :
    Nat :=
  ec26791_1964_1_36 (nat_lit 1)

@[reducible] noncomputable def ec26791_1964_1_40 :
    Nat :=
  ec26791_1964_1_35 (nat_lit 1)

@[reducible] noncomputable def ec26791_1964_1_43 :
    Nat :=
  ec26791_1964_1_35 ec26791_1964_1_3

@[reducible] noncomputable def ec26791_1964_1_44 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec26791_1964_1_37

@[reducible] noncomputable def ec26791_1964_1_45 :
    Nat :=
  ec26791_1964_1_36 ec26791_1964_1_3

@[reducible] noncomputable def ec26791_1964_1_46 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_1964_1_37

@[reducible] noncomputable def ec26791_1964_1_47 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_1964_1_40

@[reducible] noncomputable def ec26791_1964_1_48 :
    Nat :=
  ec26791_1964_1_35 ec26791_1964_1_12

@[reducible] noncomputable def ec26791_1964_1_49 :
    Nat :=
  ec26791_1964_1_36 ec26791_1964_1_12

@[reducible] noncomputable def ec26791_1964_1_50 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10737417972793916415)) ec26791_1964_1_46

@[reducible] noncomputable def ec26791_1964_1_51 :
    Nat :=
  ec26791_1964_1_36 ec26791_1964_1_19

@[reducible] noncomputable def ec26791_1964_1_52 :
    Nat :=
  ec26791_1964_1_35 ec26791_1964_1_19

@[reducible] noncomputable def ec26791_1964_1_53 :
    Nat :=
  ec26791_1964_1_36 ec26791_1964_1_24

@[reducible] noncomputable def ec26791_1964_1_54 :
    Nat :=
  ec26791_1964_1_35 ec26791_1964_1_24

@[reducible] noncomputable def ec26791_1964_1_55 :
    Nat :=
  ec26791_1964_1_36 ec26791_1964_1_27

@[reducible] noncomputable def ec26791_1964_1_56 :
    Nat :=
  ec26791_1964_1_35 ec26791_1964_1_27

@[reducible] noncomputable def ec26791_1964_1_57 :
    Nat :=
  ec26791_1964_1_36 ec26791_1964_1_32

@[reducible] noncomputable def ec26791_1964_1_58 :
    Nat :=
  ec26791_1964_1_35 ec26791_1964_1_32

@[reducible] noncomputable def ec26791_1964_1_59 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_1964_1_57

@[reducible] noncomputable def ec26791_1964_1_60 :
    Nat :=
  ec26791_1964_1_35 ec26791_1964_1_33

@[reducible] noncomputable def ec26791_1964_1_61 :
    Nat :=
  Nat.mul (nat_lit 65536) ec26791_1964_1_58

@[reducible] noncomputable def ec26791_1964_1_62 :
    Nat :=
  ec26791_1964_1_36 ec26791_1964_1_33

@[reducible] noncomputable def ec26791_1964_1_63 :
    Nat :=
  Nat.mul (nat_lit 65536) ec26791_1964_1_60

@[reducible] noncomputable def ec26791_1964_1_65 :
    Nat :=
  Nat.add ec26791_1964_1_47 ec26791_1964_1_45

@[reducible] noncomputable def ec26791_1964_1_66 :
    Nat :=
  Nat.add ec26791_1964_1_49 ec26791_1964_1_44

@[reducible] noncomputable def ec26791_1964_1_67 :
    Nat :=
  Nat.add ec26791_1964_1_43 ec26791_1964_1_49

@[reducible] noncomputable def ec26791_1964_1_68 :
    Nat :=
  ec26791_1964_1_0 ec26791_1964_1_65

@[reducible] noncomputable def ec26791_1964_1_69 :
    Nat :=
  ec26791_1964_1_0 ec26791_1964_1_67

@[reducible] noncomputable def ec26791_1964_1_70 :
    Nat :=
  Nat.add ec26791_1964_1_53 ec26791_1964_1_44

@[reducible] noncomputable def ec26791_1964_1_73 :
    Nat :=
  Nat.add ec26791_1964_1_54 ec26791_1964_1_51

@[reducible] noncomputable def ec26791_1964_1_74 :
    Nat :=
  Nat.add ec26791_1964_1_52 ec26791_1964_1_55

@[reducible] noncomputable def ec26791_1964_1_75 :
    Nat :=
  ec26791_1964_1_1 ec26791_1964_1_73

@[reducible] noncomputable def ec26791_1964_1_76 :
    Nat :=
  Nat.add ec26791_1964_1_48 ec26791_1964_1_62

@[reducible] noncomputable def ec26791_1964_1_77 :
    Nat :=
  ec26791_1964_1_1 ec26791_1964_1_74

theorem ec26791_1964_1_81 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71 ec26791_1964_1_13 ec26791_1964_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71

@[reducible] noncomputable def ec26791_1964_1_82 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1073741823)) ec26791_1964_1_76

@[reducible] noncomputable def ec26791_1964_1_84 :
    Nat :=
  Nat.add ec26791_1964_1_56 ec26791_1964_1_59

@[reducible] noncomputable def ec26791_1964_1_85 :
    Nat :=
  ec26791_1964_1_1 ec26791_1964_1_84

@[reducible] noncomputable def ec26791_1964_1_88 :
    Nat :=
  Nat.add ec26791_1964_1_61 ec26791_1964_1_66

@[reducible] noncomputable def ec26791_1964_1_89 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec26791_1964_1_88

@[reducible] noncomputable def ec26791_1964_1_90 :
    Nat :=
  Nat.add ec26791_1964_1_63 ec26791_1964_1_70

@[reducible] noncomputable def ec26791_1964_1_91 :
    Nat :=
  ec26791_1964_1_1 ec26791_1964_1_90

@[reducible] noncomputable def ec26791_1964_1_93 :
    Nat :=
  Nat.add ec26791_1964_1_69 ec26791_1964_1_68

@[reducible] noncomputable def ec26791_1964_1_94 :
    Nat :=
  Nat.add ec26791_1964_1_89 ec26791_1964_1_50

@[reducible] noncomputable def ec26791_1964_1_95 :
    Nat :=
  Nat.add ec26791_1964_1_75 ec26791_1964_1_85

@[reducible] noncomputable def ec26791_1964_1_98 :
    Nat :=
  Nat.add ec26791_1964_1_77 ec26791_1964_1_91

theorem ec26791_1964_1_100 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71 ec26791_1964_1_4 ec26791_1964_1_28 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_1964_1_13 ec26791_1964_1_71 ec26791_1964_1_4 ec26791_1964_1_64 ec26791_1964_1_28 ec26791_1964_1_81

theorem ec26791_1964_1_102 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1964_1_34 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g)

theorem ec26791_1964_1_103 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g)

theorem ec26791_1964_1_104 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42949671972891651996) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42949671972891651996) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42949671972891651996) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_1964_1_34 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g)

theorem ec26791_1964_1_105 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) ec26791_1964_1_34 (ec26791_1964_1_99 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g)

theorem ec26791_1964_1_106 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec26791_1964_1_101 g)

theorem ec26791_1964_1_107 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_1964_1_101 g)

theorem ec26791_1964_1_108 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_1964_1_101 g)

theorem ec26791_1964_1_109 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec26791_1964_1_101 g)

theorem ec26791_1964_1_110 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_1964_1_101 g)

theorem ec26791_1964_1_111 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_1964_1_101 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_1964_1_101 g)

theorem ec26791_1964_1_112 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_1964_1_101 g)

@[reducible] noncomputable def ec26791_1964_1_113 :
    Nat :=
  Nat.add ec26791_1964_1_94 ec26791_1964_1_93

@[reducible] noncomputable def ec26791_1964_1_114 :
    Nat :=
  Nat.add ec26791_1964_1_82 ec26791_1964_1_98

@[reducible] noncomputable def ec26791_1964_1_115 :
    Nat :=
  Nat.add ec26791_1964_1_95 ec26791_1964_1_114

theorem ec26791_1964_1_116 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) ec26791_1964_1_33 (ec26791_1964_1_97 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_103 g ec26791_1964_1_33 (ec26791_1964_1_11 g) (ec26791_1964_1_97 g) (ec26791_1964_1_105 g)

theorem ec26791_1964_1_117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) ec26791_1964_1_32 (ec26791_1964_1_96 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_103 g ec26791_1964_1_32 (ec26791_1964_1_7 g) (ec26791_1964_1_96 g) (ec26791_1964_1_116 g)

theorem ec26791_1964_1_118 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) ec26791_1964_1_27 (ec26791_1964_1_92 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_103 g ec26791_1964_1_27 (ec26791_1964_1_42 g) (ec26791_1964_1_92 g) (ec26791_1964_1_117 g)

theorem ec26791_1964_1_119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) ec26791_1964_1_24 (ec26791_1964_1_87 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_103 g ec26791_1964_1_24 (ec26791_1964_1_2 g) (ec26791_1964_1_87 g) (ec26791_1964_1_118 g)

theorem ec26791_1964_1_120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) ec26791_1964_1_19 (ec26791_1964_1_83 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_103 g ec26791_1964_1_19 (ec26791_1964_1_15 g) (ec26791_1964_1_83 g) (ec26791_1964_1_119 g)

theorem ec26791_1964_1_121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1964_1_34 ec26791_1964_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_102 g ec26791_1964_1_12 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_1964_1_72 (ec26791_1964_1_120 g)

theorem ec26791_1964_1_122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) ec26791_1964_1_12 ec26791_1964_1_72 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_103 g ec26791_1964_1_12 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_1964_1_72 (ec26791_1964_1_120 g)

theorem ec26791_1964_1_123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g) ec26791_1964_1_3 ec26791_1964_1_29 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_103 g ec26791_1964_1_3 ec26791_1964_1_64 ec26791_1964_1_29 (ec26791_1964_1_122 g)

theorem ec26791_1964_1_124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42949671972891651996) ec26791_1964_1_34 (ec26791_1964_1_99 g)) ec26791_1964_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_1964_1_34 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_102 g (nat_lit 1) ec26791_1964_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42949671972891651996)) (ec26791_1964_1_123 g)

theorem ec26791_1964_1_125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_1964_1_101 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec26791_1964_1_17) (Nat.mul (nat_lit 1048576) ec26791_1964_1_37) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_1964_1_112 g ec26791_1964_1_17 ec26791_1964_1_37 (nat_lit 1048576) (ec26791_1964_1_124 g)

theorem ec26791_2786_1_6 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

theorem ec26791_2786_1_17 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)))) (And (@LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max.{0} Real Real.instMax (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

theorem ec26791_2786_1_21 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec26791_2786_1_6 g).1

theorem ec26791_2786_1_33 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec26791_2786_1_3 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec26791_2786_1_3 g))) (ec26791_2786_1_3 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec26791_2786_1_3 g)

theorem ec26791_2786_1_37 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec26791_2786_1_3 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec26791_2786_1_33 g).1

@[reducible] noncomputable def ec26791_2786_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_47

@[reducible] noncomputable def ec26791_2786_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_43

@[reducible] noncomputable def ec26791_2786_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_43

@[reducible] noncomputable def ec26791_2786_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_47

@[reducible] noncomputable def ec26791_2786_1_62 :
    Nat :=
  ec26791_2786_1_54 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_66 :
    Nat :=
  ec26791_2786_1_53 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_67 :
    Nat :=
  ec26791_2786_1_56 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_69 :
    Nat :=
  ec26791_2786_1_60 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_79 :
    Nat :=
  ec26791_2786_1_53 ec26791_2786_1_2

@[reducible] noncomputable def ec26791_2786_1_81 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2786_1_66

@[reducible] noncomputable def ec26791_2786_1_82 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec26791_2786_1_69

@[reducible] noncomputable def ec26791_2786_1_83 :
    Nat :=
  Nat.mul (nat_lit 70) ec26791_2786_1_67

@[reducible] noncomputable def ec26791_2786_1_88 :
    Nat :=
  ec26791_2786_1_56 ec26791_2786_1_18

@[reducible] noncomputable def ec26791_2786_1_90 :
    Nat :=
  ec26791_2786_1_54 ec26791_2786_1_18

@[reducible] noncomputable def ec26791_2786_1_103 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_2786_1_90

@[reducible] noncomputable def ec26791_2786_1_107 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec26791_2786_1_81

theorem ec26791_2786_1_123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_119 g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_2786_1_119 g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec26791_2786_1_119 g)

theorem ec26791_2786_1_125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat) (x y : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_2786_1_119 g) x) y → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_2786_1_119 g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) x)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) y) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec26791_2786_1_119 g)

theorem ec26791_2786_1_127 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (y a b c : Real), @Eq.{1} Real (ec26791_2786_1_119 g) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_2786_1_119 g) y) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec26791_2786_1_119 g)

@[reducible] noncomputable def ec26791_2786_1_144 :
    Nat :=
  Nat.add ec26791_2786_1_82 ec26791_2786_1_79

theorem ec26791_2786_1_172 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_2786_1_167 g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec26791_2786_1_167 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec26791_2786_1_167 g)

theorem ec26791_2786_1_227 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209 ec26791_2786_1_43 ec26791_2786_1_209 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209

theorem ec26791_2786_1_228 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209

theorem ec26791_2786_1_231 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209

theorem ec26791_2786_1_232 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2786_1_229 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2786_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec26791_2786_1_229

theorem ec26791_2786_1_235 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2786_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec26791_2786_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2786_1_229

@[reducible] noncomputable def ec26791_2786_1_241 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237

@[reducible] noncomputable def ec26791_2786_1_243 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237

@[reducible] noncomputable def ec26791_2786_1_245 :
    Nat :=
  ec26791_2786_1_241 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_247 :
    Nat :=
  ec26791_2786_1_243 (nat_lit 1)

@[reducible] noncomputable def ec26791_2786_1_251 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_8

@[reducible] noncomputable def ec26791_2786_1_252 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_8

@[reducible] noncomputable def ec26791_2786_1_256 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec26791_2786_1_252

@[reducible] noncomputable def ec26791_2786_1_257 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_44

@[reducible] noncomputable def ec26791_2786_1_258 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec26791_2786_1_251

@[reducible] noncomputable def ec26791_2786_1_259 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_44

@[reducible] noncomputable def ec26791_2786_1_260 :
    Nat :=
  Nat.mul (nat_lit 70) ec26791_2786_1_251

@[reducible] noncomputable def ec26791_2786_1_261 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_2786_1_251

@[reducible] noncomputable def ec26791_2786_1_263 :
    Nat :=
  Nat.mul (nat_lit 595) ec26791_2786_1_259

@[reducible] noncomputable def ec26791_2786_1_265 :
    Nat :=
  Nat.mul (nat_lit 100) ec26791_2786_1_257

@[reducible] noncomputable def ec26791_2786_1_266 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_68

@[reducible] noncomputable def ec26791_2786_1_268 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_68

@[reducible] noncomputable def ec26791_2786_1_269 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12379133634487744221319790591)) ec26791_2786_1_261

@[reducible] noncomputable def ec26791_2786_1_270 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_89

@[reducible] noncomputable def ec26791_2786_1_271 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_89

@[reducible] noncomputable def ec26791_2786_1_272 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_101

theorem ec26791_2786_1_273 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254

theorem ec26791_2786_1_274 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254 ec26791_2786_1_47 ec26791_2786_1_254 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254

@[reducible] noncomputable def ec26791_2786_1_275 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_101

theorem ec26791_2786_1_278 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254

@[reducible] noncomputable def ec26791_2786_1_279 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_115

@[reducible] noncomputable def ec26791_2786_1_280 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_115

@[reducible] noncomputable def ec26791_2786_1_281 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_126

@[reducible] noncomputable def ec26791_2786_1_282 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_126

@[reducible] noncomputable def ec26791_2786_1_283 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_133

@[reducible] noncomputable def ec26791_2786_1_284 :
    Nat :=
  Nat.mul (nat_lit 5) ec26791_2786_1_282

@[reducible] noncomputable def ec26791_2786_1_285 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_133

@[reducible] noncomputable def ec26791_2786_1_288 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_139

@[reducible] noncomputable def ec26791_2786_1_289 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_139

@[reducible] noncomputable def ec26791_2786_1_292 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_153

@[reducible] noncomputable def ec26791_2786_1_293 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_153

@[reducible] noncomputable def ec26791_2786_1_296 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_158

@[reducible] noncomputable def ec26791_2786_1_297 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_158

@[reducible] noncomputable def ec26791_2786_1_299 :
    Nat :=
  Nat.mul (nat_lit 5) ec26791_2786_1_296

@[reducible] noncomputable def ec26791_2786_1_300 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_164

@[reducible] noncomputable def ec26791_2786_1_301 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_164

@[reducible] noncomputable def ec26791_2786_1_302 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_2786_1_297

@[reducible] noncomputable def ec26791_2786_1_304 :
    Nat :=
  Nat.mul (nat_lit 65536) ec26791_2786_1_301

@[reducible] noncomputable def ec26791_2786_1_305 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_170

@[reducible] noncomputable def ec26791_2786_1_307 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_170

@[reducible] noncomputable def ec26791_2786_1_309 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_177

@[reducible] noncomputable def ec26791_2786_1_310 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_177

@[reducible] noncomputable def ec26791_2786_1_324 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_187

@[reducible] noncomputable def ec26791_2786_1_325 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_187

@[reducible] noncomputable def ec26791_2786_1_327 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_191

@[reducible] noncomputable def ec26791_2786_1_328 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_191

@[reducible] noncomputable def ec26791_2786_1_329 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_202

@[reducible] noncomputable def ec26791_2786_1_330 :
    Nat :=
  Nat.mul (nat_lit 200) ec26791_2786_1_327

@[reducible] noncomputable def ec26791_2786_1_331 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_202

@[reducible] noncomputable def ec26791_2786_1_333 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_211

@[reducible] noncomputable def ec26791_2786_1_334 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_211

@[reducible] noncomputable def ec26791_2786_1_337 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_217

@[reducible] noncomputable def ec26791_2786_1_338 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_217

@[reducible] noncomputable def ec26791_2786_1_339 :
    Nat :=
  Nat.mul (nat_lit 2) ec26791_2786_1_333

@[reducible] noncomputable def ec26791_2786_1_341 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_219

@[reducible] noncomputable def ec26791_2786_1_343 :
    Nat :=
  Nat.mul (nat_lit 4) ec26791_2786_1_337

@[reducible] noncomputable def ec26791_2786_1_344 :
    Nat :=
  Nat.mul (nat_lit 65536) ec26791_2786_1_338

@[reducible] noncomputable def ec26791_2786_1_345 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_219

@[reducible] noncomputable def ec26791_2786_1_346 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_223

@[reducible] noncomputable def ec26791_2786_1_347 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_223

@[reducible] noncomputable def ec26791_2786_1_352 :
    Nat :=
  ec26791_2786_1_241 ec26791_2786_1_234

@[reducible] noncomputable def ec26791_2786_1_353 :
    Nat :=
  ec26791_2786_1_243 ec26791_2786_1_234

@[reducible] noncomputable def ec26791_2786_1_357 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_2786_1_346

@[reducible] noncomputable def ec26791_2786_1_360 :
    Nat :=
  Nat.mul (nat_lit 7) ec26791_2786_1_352

@[reducible] noncomputable def ec26791_2786_1_364 :
    Nat :=
  Nat.add ec26791_2786_1_245 ec26791_2786_1_251

@[reducible] noncomputable def ec26791_2786_1_366 :
    Nat :=
  Nat.add ec26791_2786_1_265 ec26791_2786_1_260

@[reducible] noncomputable def ec26791_2786_1_367 :
    Nat :=
  Nat.add ec26791_2786_1_247 ec26791_2786_1_272

@[reducible] noncomputable def ec26791_2786_1_368 :
    Nat :=
  Nat.add ec26791_2786_1_271 ec26791_2786_1_258

@[reducible] noncomputable def ec26791_2786_1_369 :
    Nat :=
  ec26791_2786_1_7 ec26791_2786_1_367

@[reducible] noncomputable def ec26791_2786_1_370 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 111542271)) ec26791_2786_1_366

@[reducible] noncomputable def ec26791_2786_1_371 :
    Nat :=
  Nat.add ec26791_2786_1_270 ec26791_2786_1_272

@[reducible] noncomputable def ec26791_2786_1_372 :
    Nat :=
  Nat.add ec26791_2786_1_281 ec26791_2786_1_259

@[reducible] noncomputable def ec26791_2786_1_373 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3355443199)) ec26791_2786_1_372

@[reducible] noncomputable def ec26791_2786_1_374 :
    Nat :=
  ec26791_2786_1_1 ec26791_2786_1_371

@[reducible] noncomputable def ec26791_2786_1_375 :
    Nat :=
  Nat.add ec26791_2786_1_285 ec26791_2786_1_266

@[reducible] noncomputable def ec26791_2786_1_376 :
    Nat :=
  Nat.add ec26791_2786_1_289 ec26791_2786_1_258

@[reducible] noncomputable def ec26791_2786_1_377 :
    Nat :=
  Nat.add ec26791_2786_1_256 ec26791_2786_1_289

theorem ec26791_2786_1_378 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209 ec26791_2786_1_18 ec26791_2786_1_98 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209 ec26791_2786_1_18 ec26791_2786_1_149 ec26791_2786_1_98 ec26791_2786_1_227

@[reducible] noncomputable def ec26791_2786_1_379 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 671074178)) ec26791_2786_1_377

@[reducible] noncomputable def ec26791_2786_1_380 :
    Nat :=
  ec26791_2786_1_19 ec26791_2786_1_375

@[reducible] noncomputable def ec26791_2786_1_382 :
    Nat :=
  Nat.add ec26791_2786_1_302 ec26791_2786_1_263

@[reducible] noncomputable def ec26791_2786_1_383 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199)) ec26791_2786_1_382

@[reducible] noncomputable def ec26791_2786_1_384 :
    Nat :=
  Nat.add ec26791_2786_1_275 ec26791_2786_1_300

@[reducible] noncomputable def ec26791_2786_1_385 :
    Nat :=
  Nat.add ec26791_2786_1_288 ec26791_2786_1_283

@[reducible] noncomputable def ec26791_2786_1_387 :
    Nat :=
  Nat.add ec26791_2786_1_284 ec26791_2786_1_292

@[reducible] noncomputable def ec26791_2786_1_389 :
    Nat :=
  ec26791_2786_1_19 ec26791_2786_1_385

@[reducible] noncomputable def ec26791_2786_1_390 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 947716095)) ec26791_2786_1_384

@[reducible] noncomputable def ec26791_2786_1_391 :
    Nat :=
  Nat.add ec26791_2786_1_307 ec26791_2786_1_280

@[reducible] noncomputable def ec26791_2786_1_393 :
    Nat :=
  Nat.add ec26791_2786_1_293 ec26791_2786_1_299

@[reducible] noncomputable def ec26791_2786_1_394 :
    Nat :=
  ec26791_2786_1_19 ec26791_2786_1_393

@[reducible] noncomputable def ec26791_2786_1_397 :
    Nat :=
  Nat.add ec26791_2786_1_310 ec26791_2786_1_324

theorem ec26791_2786_1_398 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec26791_2786_1_206 (ec26791_2786_1_349 g)) (ec26791_2786_1_349 g) Bool.false (nat_lit 100000) (nat_lit 1) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec26791_2786_1_206 (ec26791_2786_1_349 g) Bool.false (nat_lit 100000) (nat_lit 1) (ec26791_2786_1_147 ec26791_2786_1_38 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

@[reducible] noncomputable def ec26791_2786_1_399 :
    Nat :=
  Nat.add ec26791_2786_1_309 ec26791_2786_1_331

@[reducible] noncomputable def ec26791_2786_1_400 :
    Nat :=
  Nat.add ec26791_2786_1_325 ec26791_2786_1_330

@[reducible] noncomputable def ec26791_2786_1_401 :
    Nat :=
  ec26791_2786_1_19 ec26791_2786_1_399

@[reducible] noncomputable def ec26791_2786_1_402 :
    Nat :=
  ec26791_2786_1_19 ec26791_2786_1_400

theorem ec26791_2786_1_403 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254 ec26791_2786_1_2 ec26791_2786_1_104 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254 ec26791_2786_1_2 ec26791_2786_1_205 ec26791_2786_1_104 ec26791_2786_1_274

@[reducible] noncomputable def ec26791_2786_1_404 :
    Nat :=
  Nat.add ec26791_2786_1_269 ec26791_2786_1_370

@[reducible] noncomputable def ec26791_2786_1_405 :
    Nat :=
  Nat.add ec26791_2786_1_328 ec26791_2786_1_343

@[reducible] noncomputable def ec26791_2786_1_406 :
    Nat :=
  Nat.add ec26791_2786_1_329 ec26791_2786_1_339

@[reducible] noncomputable def ec26791_2786_1_409 :
    Nat :=
  ec26791_2786_1_19 ec26791_2786_1_406

@[reducible] noncomputable def ec26791_2786_1_410 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 134217727999)) ec26791_2786_1_405

@[reducible] noncomputable def ec26791_2786_1_411 :
    Nat :=
  Nat.add ec26791_2786_1_334 ec26791_2786_1_345

@[reducible] noncomputable def ec26791_2786_1_412 :
    Nat :=
  ec26791_2786_1_4 ec26791_2786_1_411

@[reducible] noncomputable def ec26791_2786_1_413 :
    Nat :=
  Nat.add ec26791_2786_1_341 ec26791_2786_1_347

@[reducible] noncomputable def ec26791_2786_1_414 :
    Nat :=
  ec26791_2786_1_4 ec26791_2786_1_413

@[reducible] noncomputable def ec26791_2786_1_416 :
    Nat :=
  Nat.add ec26791_2786_1_357 ec26791_2786_1_360

@[reducible] noncomputable def ec26791_2786_1_418 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 134217727)) ec26791_2786_1_416

@[reducible] noncomputable def ec26791_2786_1_419 :
    Nat :=
  Nat.add ec26791_2786_1_268 ec26791_2786_1_391

@[reducible] noncomputable def ec26791_2786_1_420 :
    Nat :=
  Nat.add ec26791_2786_1_353 ec26791_2786_1_364

@[reducible] noncomputable def ec26791_2786_1_421 :
    Nat :=
  ec26791_2786_1_19 ec26791_2786_1_419

@[reducible] noncomputable def ec26791_2786_1_422 :
    Nat :=
  Nat.add ec26791_2786_1_304 ec26791_2786_1_376

@[reducible] noncomputable def ec26791_2786_1_423 :
    Nat :=
  Nat.add ec26791_2786_1_279 ec26791_2786_1_387

@[reducible] noncomputable def ec26791_2786_1_424 :
    Nat :=
  ec26791_2786_1_7 ec26791_2786_1_420

@[reducible] noncomputable def ec26791_2786_1_426 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14460)) ec26791_2786_1_422

@[reducible] noncomputable def ec26791_2786_1_428 :
    Nat :=
  ec26791_2786_1_19 ec26791_2786_1_423

@[reducible] noncomputable def ec26791_2786_1_429 :
    Nat :=
  Nat.add ec26791_2786_1_344 ec26791_2786_1_368

@[reducible] noncomputable def ec26791_2786_1_430 :
    Nat :=
  ec26791_2786_1_1 ec26791_2786_1_429

@[reducible] noncomputable def ec26791_2786_1_435 :
    Nat :=
  Nat.add ec26791_2786_1_305 ec26791_2786_1_397

@[reducible] noncomputable def ec26791_2786_1_437 :
    Nat :=
  ec26791_2786_1_19 ec26791_2786_1_435

@[reducible] noncomputable def ec26791_2786_1_444 :
    Nat :=
  Nat.add ec26791_2786_1_383 ec26791_2786_1_380

@[reducible] noncomputable def ec26791_2786_1_447 :
    Nat :=
  Nat.add ec26791_2786_1_389 ec26791_2786_1_390

@[reducible] noncomputable def ec26791_2786_1_449 :
    Nat :=
  Nat.add ec26791_2786_1_369 ec26791_2786_1_404

theorem ec26791_2786_1_451 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec26791_2786_1_119 g) ec26791_2786_1_149) (ec26791_2786_1_267 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_127 g ec26791_2786_1_149 (ec26791_2786_1_167 g) (ec26791_2786_1_174 ec26791_2786_1_55) (ec26791_2786_1_267 g) (ec26791_2786_1_123 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec26791_2786_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec26791_2786_1_149 (ec26791_2786_1_167 g) ec26791_2786_1_55 (ec26791_2786_1_167 g) (ec26791_2786_1_172 g))

@[reducible] noncomputable def ec26791_2786_1_454 :
    Nat :=
  Nat.add ec26791_2786_1_379 ec26791_2786_1_418

@[reducible] noncomputable def ec26791_2786_1_455 :
    Nat :=
  Nat.add ec26791_2786_1_428 ec26791_2786_1_373

@[reducible] noncomputable def ec26791_2786_1_467 :
    Nat :=
  Nat.add ec26791_2786_1_402 ec26791_2786_1_409

@[reducible] noncomputable def ec26791_2786_1_471 :
    Nat :=
  Nat.add ec26791_2786_1_412 ec26791_2786_1_414

@[reducible] noncomputable def ec26791_2786_1_473 :
    Nat :=
  Nat.add ec26791_2786_1_374 ec26791_2786_1_447

@[reducible] noncomputable def ec26791_2786_1_474 :
    Nat :=
  Nat.add ec26791_2786_1_394 ec26791_2786_1_444

@[reducible] noncomputable def ec26791_2786_1_476 :
    Nat :=
  Nat.add ec26791_2786_1_430 ec26791_2786_1_437

@[reducible] noncomputable def ec26791_2786_1_479 :
    Nat :=
  Nat.add ec26791_2786_1_401 ec26791_2786_1_467

@[reducible] noncomputable def ec26791_2786_1_480 :
    Nat :=
  Nat.add ec26791_2786_1_421 ec26791_2786_1_454

@[reducible] noncomputable def ec26791_2786_1_481 :
    Nat :=
  Nat.add ec26791_2786_1_424 ec26791_2786_1_455

@[reducible] noncomputable def ec26791_2786_1_484 :
    Nat :=
  Nat.add ec26791_2786_1_410 ec26791_2786_1_471

@[reducible] noncomputable def ec26791_2786_1_487 :
    Nat :=
  Nat.add ec26791_2786_1_426 ec26791_2786_1_476

@[reducible] noncomputable def ec26791_2786_1_488 :
    Nat :=
  Nat.add ec26791_2786_1_449 ec26791_2786_1_473

@[reducible] noncomputable def ec26791_2786_1_494 :
    Nat :=
  Nat.add ec26791_2786_1_481 ec26791_2786_1_474

@[reducible] noncomputable def ec26791_2786_1_498 :
    Nat :=
  Nat.add ec26791_2786_1_479 ec26791_2786_1_484

theorem ec26791_2786_1_499 :
    @LT.lt.{0} Real Real.instLT ec26791_2786_1_159 ec26791_2786_1_76 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec26791_2786_1_43 ec26791_2786_1_209 (Nat.add ec26791_2786_1_103 ec26791_2786_1_83) ec26791_2786_1_159 ec26791_2786_1_76 (Nat.mul (nat_lit 10) ec26791_2786_1_88) (Nat.mul (nat_lit 7) ec26791_2786_1_62) (ec26791_2786_1_232 ec26791_2786_1_149 ec26791_2786_1_88 (nat_lit 10) (ec26791_2786_1_231 ec26791_2786_1_18 ec26791_2786_1_149 ec26791_2786_1_98 ec26791_2786_1_227)) (ec26791_2786_1_235 ec26791_2786_1_55 ec26791_2786_1_62 (nat_lit 7) (ec26791_2786_1_228 (nat_lit 1) ec26791_2786_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec26791_2786_1_378)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_2786_1_229 ec26791_2786_1_157 ec26791_2786_1_74 ec26791_2786_1_103 ec26791_2786_1_83 (ec26791_2786_1_235 ec26791_2786_1_149 ec26791_2786_1_90 (nat_lit 100) (ec26791_2786_1_228 ec26791_2786_1_18 ec26791_2786_1_149 ec26791_2786_1_98 ec26791_2786_1_227)) (ec26791_2786_1_232 ec26791_2786_1_55 ec26791_2786_1_67 (nat_lit 70) (ec26791_2786_1_231 (nat_lit 1) ec26791_2786_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec26791_2786_1_378)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

@[reducible] noncomputable def ec26791_2786_1_502 :
    Nat :=
  Nat.add ec26791_2786_1_487 ec26791_2786_1_480

theorem ec26791_2786_1_504 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_237 (ec26791_2786_1_501 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)

theorem ec26791_2786_1_505 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)

theorem ec26791_2786_1_506 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)

theorem ec26791_2786_1_507 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49516534537951014151872315392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49516534537951014151872315392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49516534537951014151872315392) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)

theorem ec26791_2786_1_508 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec26791_2786_1_503 g)

theorem ec26791_2786_1_509 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_2786_1_503 g)

theorem ec26791_2786_1_510 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_2786_1_503 g)

theorem ec26791_2786_1_511 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec26791_2786_1_503 g)

theorem ec26791_2786_1_512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec26791_2786_1_503 g)

theorem ec26791_2786_1_514 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_2786_1_503 g)

theorem ec26791_2786_1_515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec26791_2786_1_503 g)

theorem ec26791_2786_1_516 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec26791_2786_1_503 g)

theorem ec26791_2786_1_517 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) ec26791_2786_1_55 ec26791_2786_1_251 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec26791_2786_1_55) (Nat.mul n ec26791_2786_1_251) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_511 g ec26791_2786_1_55 ec26791_2786_1_251

theorem ec26791_2786_1_519 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2786_1_205 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec26791_2786_1_47 ec26791_2786_1_254 (Nat.add ec26791_2786_1_107 ec26791_2786_1_144) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2786_1_205 (nat_lit 0) (ec26791_2786_1_60 ec26791_2786_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec26791_2786_1_277) (ec26791_2786_1_278 ec26791_2786_1_2 ec26791_2786_1_205 ec26791_2786_1_104 ec26791_2786_1_274) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec26791_2786_1_277 ec26791_2786_1_107 ec26791_2786_1_144 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec26791_2786_1_277 ec26791_2786_1_81 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec26791_2786_1_277 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2786_1_55 (nat_lit 0) ec26791_2786_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec26791_2786_1_277) (ec26791_2786_1_273 (nat_lit 1) ec26791_2786_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_2786_1_403) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec26791_2786_1_277 ec26791_2786_1_78 ec26791_2786_1_205 ec26791_2786_1_82 ec26791_2786_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec26791_2786_1_277 ec26791_2786_1_55 ec26791_2786_1_69 (nat_lit 10000000000) (ec26791_2786_1_278 (nat_lit 1) ec26791_2786_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec26791_2786_1_403)) (ec26791_2786_1_273 ec26791_2786_1_2 ec26791_2786_1_205 ec26791_2786_1_104 ec26791_2786_1_274) ec26791_2786_1_308))

theorem ec26791_2786_1_520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec26791_2786_1_205 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_519 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

@[reducible] noncomputable def ec26791_2786_1_523 :
    Nat :=
  Nat.add ec26791_2786_1_488 ec26791_2786_1_498

@[reducible] noncomputable def ec26791_2786_1_524 :
    Nat :=
  Nat.add ec26791_2786_1_494 ec26791_2786_1_502

theorem ec26791_2786_1_529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_234 (ec26791_2786_1_500 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_234 (ec26791_2786_1_119 g) (ec26791_2786_1_500 g) (ec26791_2786_1_504 g)

theorem ec26791_2786_1_537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_223 (ec26791_2786_1_497 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_223 (ec26791_2786_1_184 g) (ec26791_2786_1_497 g) (ec26791_2786_1_529 g)

theorem ec26791_2786_1_538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_219 (ec26791_2786_1_495 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_219 (ec26791_2786_1_194 g) (ec26791_2786_1_495 g) (ec26791_2786_1_537 g)

theorem ec26791_2786_1_540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_217 (ec26791_2786_1_493 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_217 (ec26791_2786_1_31 g) (ec26791_2786_1_493 g) (ec26791_2786_1_538 g)

theorem ec26791_2786_1_541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_31 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_217) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_217 (ec26791_2786_1_31 g) (ec26791_2786_1_493 g) (ec26791_2786_1_538 g)

theorem ec26791_2786_1_550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2786_1_31 g))) (Nat.mul (nat_lit 65536) ec26791_2786_1_338) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_512 g (ec26791_2786_1_31 g) ec26791_2786_1_338 (nat_lit 65536) (ec26791_2786_1_541 g)

theorem ec26791_2786_1_551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_211 (ec26791_2786_1_492 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_211 (ec26791_2786_1_197 g) (ec26791_2786_1_492 g) (ec26791_2786_1_540 g)

theorem ec26791_2786_1_554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_75) ec26791_2786_1_368 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2786_1_31 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_75) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_344 ec26791_2786_1_368) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_514 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2786_1_31 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_75) ec26791_2786_1_344 ec26791_2786_1_368 (ec26791_2786_1_550 g)

theorem ec26791_2786_1_555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec26791_2786_1_195 g) (ec26791_2786_1_130 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_357 ec26791_2786_1_360) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_514 g (ec26791_2786_1_195 g) (ec26791_2786_1_130 g) ec26791_2786_1_357 ec26791_2786_1_360 (ec26791_2786_1_512 g (ec26791_2786_1_184 g) ec26791_2786_1_346 (nat_lit 10) (ec26791_2786_1_506 g ec26791_2786_1_223 (ec26791_2786_1_184 g) (ec26791_2786_1_497 g) (ec26791_2786_1_529 g))) (ec26791_2786_1_511 g (ec26791_2786_1_119 g) ec26791_2786_1_352 (nat_lit 7) (ec26791_2786_1_507 g ec26791_2786_1_234 (ec26791_2786_1_119 g) (ec26791_2786_1_500 g) (ec26791_2786_1_504 g)))

theorem ec26791_2786_1_560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_202 (ec26791_2786_1_491 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_202 (ec26791_2786_1_250 g) (ec26791_2786_1_491 g) (ec26791_2786_1_551 g)

theorem ec26791_2786_1_568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_191 (ec26791_2786_1_489 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_191 (ec26791_2786_1_150 g) (ec26791_2786_1_489 g) (ec26791_2786_1_560 g)

theorem ec26791_2786_1_578 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_213 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_187) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_187 (ec26791_2786_1_213 g) (ec26791_2786_1_486 g) (ec26791_2786_1_568 g)

theorem ec26791_2786_1_579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_187 (ec26791_2786_1_486 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_187 (ec26791_2786_1_213 g) (ec26791_2786_1_486 g) (ec26791_2786_1_568 g)

theorem ec26791_2786_1_583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_177 (ec26791_2786_1_482 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_177 (ec26791_2786_1_249 g) (ec26791_2786_1_482 g) (ec26791_2786_1_579 g)

theorem ec26791_2786_1_584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_249 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_177) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_177 (ec26791_2786_1_249 g) (ec26791_2786_1_482 g) (ec26791_2786_1_579 g)

theorem ec26791_2786_1_587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (ec26791_2786_1_213 g) ec26791_2786_1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_249 g) (ec26791_2786_1_213 g)) (Nat.add ec26791_2786_1_310 ec26791_2786_1_324) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_515 g (ec26791_2786_1_249 g) (ec26791_2786_1_213 g) ec26791_2786_1_310 ec26791_2786_1_324 (ec26791_2786_1_584 g)

theorem ec26791_2786_1_589 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_170) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_170 (ec26791_2786_1_354 g) (ec26791_2786_1_475 g) (ec26791_2786_1_583 g)

theorem ec26791_2786_1_590 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_354 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_170) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_170 (ec26791_2786_1_354 g) (ec26791_2786_1_475 g) (ec26791_2786_1_583 g)

theorem ec26791_2786_1_591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_170 (ec26791_2786_1_475 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_170 (ec26791_2786_1_354 g) (ec26791_2786_1_475 g) (ec26791_2786_1_583 g)

theorem ec26791_2786_1_594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) ec26791_2786_1_35 ec26791_2786_1_280 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_354 g) ec26791_2786_1_35) (Nat.add ec26791_2786_1_307 ec26791_2786_1_280) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_515 g (ec26791_2786_1_354 g) ec26791_2786_1_35 ec26791_2786_1_307 ec26791_2786_1_280 (ec26791_2786_1_589 g)

theorem ec26791_2786_1_597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_48 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_164) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_164 (ec26791_2786_1_48 g) (ec26791_2786_1_472 g) (ec26791_2786_1_591 g)

theorem ec26791_2786_1_598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_164 (ec26791_2786_1_472 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_164 (ec26791_2786_1_48 g) (ec26791_2786_1_472 g) (ec26791_2786_1_591 g)

theorem ec26791_2786_1_599 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_249 g) (ec26791_2786_1_213 g)) ec26791_2786_1_397 → @Eq.{1} Real (ec26791_2786_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_249 g) (ec26791_2786_1_213 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_305 ec26791_2786_1_397) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g (ec26791_2786_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_249 g) (ec26791_2786_1_213 g)) ec26791_2786_1_305 ec26791_2786_1_397 (ec26791_2786_1_590 g)

theorem ec26791_2786_1_601 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2786_1_48 g))) (Nat.mul (nat_lit 65536) ec26791_2786_1_301) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_512 g (ec26791_2786_1_48 g) ec26791_2786_1_301 (nat_lit 65536) (ec26791_2786_1_597 g)

theorem ec26791_2786_1_603 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_158 (ec26791_2786_1_468 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_158 ec26791_2786_1_30 (ec26791_2786_1_468 g) (ec26791_2786_1_598 g)

theorem ec26791_2786_1_604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) ec26791_2786_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_158) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_158 ec26791_2786_1_30 (ec26791_2786_1_468 g) (ec26791_2786_1_598 g)

theorem ec26791_2786_1_605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_2786_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_158) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_158 ec26791_2786_1_30 (ec26791_2786_1_468 g) (ec26791_2786_1_598 g)

theorem ec26791_2786_1_606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_3 g) ec26791_2786_1_75) ec26791_2786_1_376 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2786_1_48 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_3 g) ec26791_2786_1_75) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_304 ec26791_2786_1_376) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_514 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2786_1_48 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_3 g) ec26791_2786_1_75) ec26791_2786_1_304 ec26791_2786_1_376 (ec26791_2786_1_601 g)

theorem ec26791_2786_1_607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec26791_2786_1_30) (Nat.mul (nat_lit 5) ec26791_2786_1_296) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_511 g ec26791_2786_1_30 ec26791_2786_1_296 (nat_lit 5) (ec26791_2786_1_604 g)

theorem ec26791_2786_1_608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_2786_1_30)) (Nat.mul (nat_lit 256) ec26791_2786_1_297) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_512 g ec26791_2786_1_30 ec26791_2786_1_297 (nat_lit 256) (ec26791_2786_1_605 g)

theorem ec26791_2786_1_609 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_153 (ec26791_2786_1_453 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_153 ec26791_2786_1_36 (ec26791_2786_1_453 g) (ec26791_2786_1_603 g)

theorem ec26791_2786_1_610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_2786_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_153) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_153 ec26791_2786_1_36 (ec26791_2786_1_453 g) (ec26791_2786_1_603 g)

theorem ec26791_2786_1_611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) ec26791_2786_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_153) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_153 ec26791_2786_1_36 (ec26791_2786_1_453 g) (ec26791_2786_1_603 g)

theorem ec26791_2786_1_612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_2786_1_149) ec26791_2786_1_263 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_2786_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_2786_1_149) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_302 ec26791_2786_1_263) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_516 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_2786_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_2786_1_149) ec26791_2786_1_302 ec26791_2786_1_263 (ec26791_2786_1_608 g)

theorem ec26791_2786_1_613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec26791_2786_1_30) ec26791_2786_1_299 → @Eq.{1} Real ec26791_2786_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec26791_2786_1_30) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_293 ec26791_2786_1_299) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g ec26791_2786_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec26791_2786_1_30) ec26791_2786_1_293 ec26791_2786_1_299 (ec26791_2786_1_610 g)

theorem ec26791_2786_1_615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_3 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_139) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_139 (ec26791_2786_1_3 g) (ec26791_2786_1_450 g) (ec26791_2786_1_609 g)

theorem ec26791_2786_1_616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_139 (ec26791_2786_1_450 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_139 (ec26791_2786_1_3 g) (ec26791_2786_1_450 g) (ec26791_2786_1_609 g)

theorem ec26791_2786_1_619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) ec26791_2786_1_75 ec26791_2786_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_3 g) ec26791_2786_1_75) (Nat.add ec26791_2786_1_289 ec26791_2786_1_258) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_515 g (ec26791_2786_1_3 g) ec26791_2786_1_75 ec26791_2786_1_289 ec26791_2786_1_258 (ec26791_2786_1_615 g)

theorem ec26791_2786_1_622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_57 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_133) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_133 (ec26791_2786_1_57 g) (ec26791_2786_1_446 g) (ec26791_2786_1_616 g)

theorem ec26791_2786_1_623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_133 (ec26791_2786_1_446 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_133 (ec26791_2786_1_57 g) (ec26791_2786_1_446 g) (ec26791_2786_1_616 g)

theorem ec26791_2786_1_628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (ec26791_2786_1_388 g) ec26791_2786_1_266 → @LT.lt.{0} Real Real.instLT (ec26791_2786_1_57 g) (ec26791_2786_1_388 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_285 ec26791_2786_1_266) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_514 g (ec26791_2786_1_57 g) (ec26791_2786_1_388 g) ec26791_2786_1_285 ec26791_2786_1_266 (ec26791_2786_1_622 g)

theorem ec26791_2786_1_629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_2786_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_126) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_126 ec26791_2786_1_28 (ec26791_2786_1_443 g) (ec26791_2786_1_623 g)

theorem ec26791_2786_1_630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) ec26791_2786_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_126) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_126 ec26791_2786_1_28 (ec26791_2786_1_443 g) (ec26791_2786_1_623 g)

theorem ec26791_2786_1_631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_126 (ec26791_2786_1_443 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_126 ec26791_2786_1_28 (ec26791_2786_1_443 g) (ec26791_2786_1_623 g)

theorem ec26791_2786_1_632 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec26791_2786_1_28) (Nat.mul (nat_lit 5) ec26791_2786_1_282) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_511 g ec26791_2786_1_28 ec26791_2786_1_282 (nat_lit 5) (ec26791_2786_1_630 g)

theorem ec26791_2786_1_633 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) ec26791_2786_1_149 ec26791_2786_1_259 → @Eq.{1} Real ec26791_2786_1_28 ec26791_2786_1_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_281 ec26791_2786_1_259) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g ec26791_2786_1_28 ec26791_2786_1_149 ec26791_2786_1_281 ec26791_2786_1_259 (ec26791_2786_1_629 g)

theorem ec26791_2786_1_635 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) ec26791_2786_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_115) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_115 ec26791_2786_1_35 (ec26791_2786_1_434 g) (ec26791_2786_1_631 g)

theorem ec26791_2786_1_636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec26791_2786_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_115) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_115 ec26791_2786_1_35 (ec26791_2786_1_434 g) (ec26791_2786_1_631 g)

theorem ec26791_2786_1_637 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_115 (ec26791_2786_1_434 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_115 ec26791_2786_1_35 (ec26791_2786_1_434 g) (ec26791_2786_1_631 g)

theorem ec26791_2786_1_639 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) ec26791_2786_1_36 ec26791_2786_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_51 ec26791_2786_1_36) (Nat.add ec26791_2786_1_284 ec26791_2786_1_292) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_515 g ec26791_2786_1_51 ec26791_2786_1_36 ec26791_2786_1_284 ec26791_2786_1_292 (ec26791_2786_1_632 g)

theorem ec26791_2786_1_640 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_51 ec26791_2786_1_36) ec26791_2786_1_387 → @Eq.{1} Real ec26791_2786_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_51 ec26791_2786_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_279 ec26791_2786_1_387) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g ec26791_2786_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_51 ec26791_2786_1_36) ec26791_2786_1_279 ec26791_2786_1_387 (ec26791_2786_1_636 g)

theorem ec26791_2786_1_642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_101 (ec26791_2786_1_431 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_101 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec26791_2786_1_431 g) (ec26791_2786_1_637 g)

theorem ec26791_2786_1_645 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_89 (ec26791_2786_1_427 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_89 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec26791_2786_1_427 g) (ec26791_2786_1_642 g)

theorem ec26791_2786_1_646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_89) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_89 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec26791_2786_1_427 g) (ec26791_2786_1_642 g)

theorem ec26791_2786_1_651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) ec26791_2786_1_75 ec26791_2786_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_75) (Nat.add ec26791_2786_1_271 ec26791_2786_1_258) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_515 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_75 ec26791_2786_1_271 ec26791_2786_1_258 (ec26791_2786_1_646 g)

theorem ec26791_2786_1_652 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_68 (ec26791_2786_1_264 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_68 (ec26791_2786_1_388 g) (ec26791_2786_1_264 g) (ec26791_2786_1_645 g)

theorem ec26791_2786_1_653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_388 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_68) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_68 (ec26791_2786_1_388 g) (ec26791_2786_1_264 g) (ec26791_2786_1_645 g)

theorem ec26791_2786_1_654 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec26791_2786_1_388 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_2786_1_237 ec26791_2786_1_68) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_506 g ec26791_2786_1_68 (ec26791_2786_1_388 g) (ec26791_2786_1_264 g) (ec26791_2786_1_645 g)

theorem ec26791_2786_1_658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_44 (ec26791_2786_1_169 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_44 ec26791_2786_1_149 (ec26791_2786_1_169 g) (ec26791_2786_1_652 g)

theorem ec26791_2786_1_660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) ec26791_2786_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_44) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_44 ec26791_2786_1_149 (ec26791_2786_1_169 g) (ec26791_2786_1_652 g)

theorem ec26791_2786_1_661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_354 g) ec26791_2786_1_35) ec26791_2786_1_391 → @Eq.{1} Real (ec26791_2786_1_388 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_354 g) ec26791_2786_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_268 ec26791_2786_1_391) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_508 g (ec26791_2786_1_388 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_354 g) ec26791_2786_1_35) ec26791_2786_1_268 ec26791_2786_1_391 (ec26791_2786_1_654 g)

theorem ec26791_2786_1_666 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g) ec26791_2786_1_8 (ec26791_2786_1_128 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_505 g ec26791_2786_1_8 ec26791_2786_1_55 (ec26791_2786_1_128 g) (ec26791_2786_1_658 g)

theorem ec26791_2786_1_667 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) ec26791_2786_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 ec26791_2786_1_8) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g ec26791_2786_1_8 ec26791_2786_1_55 (ec26791_2786_1_128 g) (ec26791_2786_1_658 g)

theorem ec26791_2786_1_669 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_2786_1_149) (Nat.mul (nat_lit 595) ec26791_2786_1_259) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_511 g ec26791_2786_1_149 ec26791_2786_1_259 (nat_lit 595) (ec26791_2786_1_660 g)

theorem ec26791_2786_1_670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_249 g) (ec26791_2786_1_213 g)) (Nat.add ec26791_2786_1_310 ec26791_2786_1_324) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_587 g (ec26791_2786_1_578 g)

theorem ec26791_2786_1_673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49516534537951014151872315392) ec26791_2786_1_237 (ec26791_2786_1_501 g)) (ec26791_2786_1_102 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_2786_1_237 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_507 g (nat_lit 1) (ec26791_2786_1_102 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49516534537951014151872315392)) (ec26791_2786_1_666 g)

theorem ec26791_2786_1_677 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec26791_2786_1_55) (Nat.mul (nat_lit 1048576) ec26791_2786_1_251) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_517 g (nat_lit 1048576) (ec26791_2786_1_667 g)

theorem ec26791_2786_1_681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) ec26791_2786_1_55 ec26791_2786_1_251 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_102 g) ec26791_2786_1_55) (Nat.add ec26791_2786_1_245 ec26791_2786_1_251) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_515 g (ec26791_2786_1_102 g) ec26791_2786_1_55 ec26791_2786_1_245 ec26791_2786_1_251 (ec26791_2786_1_673 g)

theorem ec26791_2786_1_687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec26791_2786_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec26791_2786_1_30) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_293 ec26791_2786_1_299) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_613 g (ec26791_2786_1_607 g)

theorem ec26791_2786_1_688 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_293 ec26791_2786_1_299) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_687 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 3125) (nat_lit 5) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

theorem ec26791_2786_1_689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 671088639)) ec26791_2786_1_393) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_393 Bool.false (nat_lit 671088639) (ec26791_2786_1_688 g)

theorem ec26791_2786_1_690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_354 g) ec26791_2786_1_35) (Nat.add ec26791_2786_1_307 ec26791_2786_1_280) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_594 g (ec26791_2786_1_635 g)

theorem ec26791_2786_1_691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_444 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_394 ec26791_2786_1_444) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_394 ec26791_2786_1_444 Bool.false Bool.true (ec26791_2786_1_689 g)

theorem ec26791_2786_1_697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_51 ec26791_2786_1_36) (Nat.add ec26791_2786_1_284 ec26791_2786_1_292) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_639 g (ec26791_2786_1_611 g)

theorem ec26791_2786_1_700 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_354 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_249 g) (ec26791_2786_1_213 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_305 ec26791_2786_1_397) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_599 g (ec26791_2786_1_670 g)

theorem ec26791_2786_1_701 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec26791_2786_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec26791_2786_1_149) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_302 ec26791_2786_1_263) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_612 g (ec26791_2786_1_669 g)

theorem ec26791_2786_1_702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_302 ec26791_2786_1_263) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_701 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).2

theorem ec26791_2786_1_703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec26791_2786_1_57 g) (ec26791_2786_1_388 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_285 ec26791_2786_1_266) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_628 g (ec26791_2786_1_653 g)

theorem ec26791_2786_1_704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 13107199)) ec26791_2786_1_382) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_382 Bool.false (nat_lit 13107199) (ec26791_2786_1_702 g)

theorem ec26791_2786_1_705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_380 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_383 ec26791_2786_1_380) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_383 ec26791_2786_1_380 Bool.false Bool.true (ec26791_2786_1_704 g)

theorem ec26791_2786_1_707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_3 g) ec26791_2786_1_75) (Nat.add ec26791_2786_1_289 ec26791_2786_1_258) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_619 g (ec26791_2786_1_677 g)

theorem ec26791_2786_1_708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec26791_2786_1_28 ec26791_2786_1_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_281 ec26791_2786_1_259) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_633 g (ec26791_2786_1_660 g)

theorem ec26791_2786_1_709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_281 ec26791_2786_1_259) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_708 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec26791_2786_1_712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 3355443199)) ec26791_2786_1_372) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_372 Bool.false (nat_lit 3355443199) (ec26791_2786_1_709 g)

theorem ec26791_2786_1_716 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_75) (Nat.add ec26791_2786_1_271 ec26791_2786_1_258) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_651 g (ec26791_2786_1_677 g)

theorem ec26791_2786_1_717 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_2786_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_102 g) ec26791_2786_1_55) (Nat.add ec26791_2786_1_245 ec26791_2786_1_251) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_681 g (ec26791_2786_1_667 g)

theorem ec26791_2786_1_721 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec26791_2786_1_119 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_102 g) ec26791_2786_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_353 ec26791_2786_1_364) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_514 g (ec26791_2786_1_119 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_102 g) ec26791_2786_1_55) ec26791_2786_1_353 ec26791_2786_1_364 (ec26791_2786_1_506 g ec26791_2786_1_234 (ec26791_2786_1_119 g) (ec26791_2786_1_500 g) (ec26791_2786_1_504 g)) (ec26791_2786_1_717 g)

theorem ec26791_2786_1_722 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_353 ec26791_2786_1_364) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_721 g (ec26791_2786_1_17 g).2.1

theorem ec26791_2786_1_723 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 939524095)) ec26791_2786_1_420) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_420 Bool.true (nat_lit 939524095) (ec26791_2786_1_722 g)

theorem ec26791_2786_1_724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_455 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_424 ec26791_2786_1_455) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_424 ec26791_2786_1_455 Bool.true Bool.false (ec26791_2786_1_723 g)

theorem ec26791_2786_1_725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2786_1_31 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_2786_1_75) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_344 ec26791_2786_1_368) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_554 g (ec26791_2786_1_716 g)

theorem ec26791_2786_1_726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_344 ec26791_2786_1_368) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_725 g ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec26791_2786_1_520 g)))

theorem ec26791_2786_1_727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 8191999)) ec26791_2786_1_429) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_429 Bool.true (nat_lit 8191999) (ec26791_2786_1_726 g)

theorem ec26791_2786_1_728 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec26791_2786_1_388 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_354 g) ec26791_2786_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_268 ec26791_2786_1_391) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_661 g (ec26791_2786_1_690 g)

theorem ec26791_2786_1_729 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec26791_2786_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec26791_2786_1_51 ec26791_2786_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_279 ec26791_2786_1_387) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_640 g (ec26791_2786_1_697 g)

theorem ec26791_2786_1_730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_279 ec26791_2786_1_387) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_729 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 100000) (nat_lit 5) (nat_lit 2) (nat_lit 3125) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec26791_2786_1_731 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_437 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_430 ec26791_2786_1_437) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_430 ec26791_2786_1_437 Bool.true Bool.false (ec26791_2786_1_727 g)

theorem ec26791_2786_1_732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 671088639)) ec26791_2786_1_423) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_423 Bool.false (nat_lit 671088639) (ec26791_2786_1_730 g)

theorem ec26791_2786_1_733 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec26791_2786_1_48 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec26791_2786_1_3 g) ec26791_2786_1_75) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_304 ec26791_2786_1_376) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_606 g (ec26791_2786_1_707 g)

theorem ec26791_2786_1_734 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_304 ec26791_2786_1_376) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_733 g ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec26791_2786_1_3 g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec26791_2786_1_3 g) (ec26791_2786_1_21 g)))

theorem ec26791_2786_1_735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_373 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_428 ec26791_2786_1_373) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_428 ec26791_2786_1_373 Bool.false Bool.false (ec26791_2786_1_732 g)

theorem ec26791_2786_1_736 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.mul (Nat.succ (nat_lit 14460)) ec26791_2786_1_422) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_510 g ec26791_2786_1_422 Bool.true (nat_lit 14460) (ec26791_2786_1_734 g)

theorem ec26791_2786_1_737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_476 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_426 ec26791_2786_1_476) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_426 ec26791_2786_1_476 Bool.true Bool.true (ec26791_2786_1_736 g)

theorem ec26791_2786_1_764 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_428 ec26791_2786_1_373) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_735 g (ec26791_2786_1_712 g)

theorem ec26791_2786_1_775 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_424 ec26791_2786_1_455) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_724 g (ec26791_2786_1_764 g)

theorem ec26791_2786_1_776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) ec26791_2786_1_474 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_2786_1_503 g) (Nat.add ec26791_2786_1_481 ec26791_2786_1_474) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_2786_1_509 g ec26791_2786_1_481 ec26791_2786_1_474 Bool.true Bool.true (ec26791_2786_1_775 g)

@[reducible] noncomputable def ec26791_3356_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_3356_1_52

@[reducible] noncomputable def ec26791_3356_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_3356_1_52

@[reducible] noncomputable def ec26791_3356_1_55 :
    Nat :=
  ec26791_3356_1_53 (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_56 :
    Nat :=
  ec26791_3356_1_54 (nat_lit 1)

@[reducible] noncomputable def ec26791_3356_1_60 :
    Nat :=
  Nat.add (nat_lit 0) ec26791_3356_1_56

@[reducible] noncomputable def ec26791_3356_1_61 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_0

@[reducible] noncomputable def ec26791_3356_1_62 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_0

@[reducible] noncomputable def ec26791_3356_1_64 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_13

@[reducible] noncomputable def ec26791_3356_1_65 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_13

@[reducible] noncomputable def ec26791_3356_1_67 :
    Nat :=
  ec26791_3356_1_1 ec26791_3356_1_60

@[reducible] noncomputable def ec26791_3356_1_68 :
    Nat :=
  Nat.mul (nat_lit 594) ec26791_3356_1_64

@[reducible] noncomputable def ec26791_3356_1_69 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_26

@[reducible] noncomputable def ec26791_3356_1_70 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_26

@[reducible] noncomputable def ec26791_3356_1_71 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_31

@[reducible] noncomputable def ec26791_3356_1_72 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_31

@[reducible] noncomputable def ec26791_3356_1_75 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_37

@[reducible] noncomputable def ec26791_3356_1_76 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_37

@[reducible] noncomputable def ec26791_3356_1_79 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_41

@[reducible] noncomputable def ec26791_3356_1_80 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_3356_1_76

@[reducible] noncomputable def ec26791_3356_1_81 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_41

@[reducible] noncomputable def ec26791_3356_1_83 :
    Nat :=
  Nat.mul (nat_lit 256) ec26791_3356_1_75

@[reducible] noncomputable def ec26791_3356_1_85 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_42

@[reducible] noncomputable def ec26791_3356_1_86 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_42

@[reducible] noncomputable def ec26791_3356_1_87 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_43

@[reducible] noncomputable def ec26791_3356_1_88 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_43

@[reducible] noncomputable def ec26791_3356_1_89 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_48

@[reducible] noncomputable def ec26791_3356_1_90 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_48

@[reducible] noncomputable def ec26791_3356_1_94 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_49

@[reducible] noncomputable def ec26791_3356_1_96 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_49

@[reducible] noncomputable def ec26791_3356_1_97 :
    Nat :=
  ec26791_3356_1_54 ec26791_3356_1_51

@[reducible] noncomputable def ec26791_3356_1_98 :
    Nat :=
  ec26791_3356_1_53 ec26791_3356_1_51

@[reducible] noncomputable def ec26791_3356_1_99 :
    Nat :=
  Nat.mul (nat_lit 2) ec26791_3356_1_98

@[reducible] noncomputable def ec26791_3356_1_100 :
    Nat :=
  Nat.mul (nat_lit 10) ec26791_3356_1_98

@[reducible] noncomputable def ec26791_3356_1_106 :
    Nat :=
  Nat.add ec26791_3356_1_55 ec26791_3356_1_65

@[reducible] noncomputable def ec26791_3356_1_108 :
    Nat :=
  ec26791_3356_1_1 ec26791_3356_1_106

@[reducible] noncomputable def ec26791_3356_1_109 :
    Nat :=
  Nat.add ec26791_3356_1_70 ec26791_3356_1_61

@[reducible] noncomputable def ec26791_3356_1_110 :
    Nat :=
  ec26791_3356_1_3 ec26791_3356_1_109

@[reducible] noncomputable def ec26791_3356_1_111 :
    Nat :=
  Nat.add ec26791_3356_1_68 ec26791_3356_1_83

@[reducible] noncomputable def ec26791_3356_1_112 :
    Nat :=
  Nat.add ec26791_3356_1_62 ec26791_3356_1_90

@[reducible] noncomputable def ec26791_3356_1_113 :
    Nat :=
  Nat.add ec26791_3356_1_80 ec26791_3356_1_71

@[reducible] noncomputable def ec26791_3356_1_114 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec26791_3356_1_111

@[reducible] noncomputable def ec26791_3356_1_115 :
    Nat :=
  ec26791_3356_1_3 ec26791_3356_1_112

@[reducible] noncomputable def ec26791_3356_1_116 :
    Nat :=
  ec26791_3356_1_3 ec26791_3356_1_113

@[reducible] noncomputable def ec26791_3356_1_117 :
    Nat :=
  Nat.add ec26791_3356_1_64 ec26791_3356_1_97

@[reducible] noncomputable def ec26791_3356_1_119 :
    Nat :=
  Nat.add ec26791_3356_1_81 ec26791_3356_1_88

@[reducible] noncomputable def ec26791_3356_1_120 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1535)) ec26791_3356_1_117

@[reducible] noncomputable def ec26791_3356_1_121 :
    Nat :=
  Nat.add ec26791_3356_1_85 ec26791_3356_1_87

@[reducible] noncomputable def ec26791_3356_1_122 :
    Nat :=
  ec26791_3356_1_3 ec26791_3356_1_119

@[reducible] noncomputable def ec26791_3356_1_123 :
    Nat :=
  Nat.add ec26791_3356_1_100 ec26791_3356_1_72

@[reducible] noncomputable def ec26791_3356_1_124 :
    Nat :=
  Nat.add ec26791_3356_1_89 ec26791_3356_1_94

@[reducible] noncomputable def ec26791_3356_1_126 :
    Nat :=
  Nat.add ec26791_3356_1_67 ec26791_3356_1_108

@[reducible] noncomputable def ec26791_3356_1_127 :
    Nat :=
  Nat.add ec26791_3356_1_99 ec26791_3356_1_96

@[reducible] noncomputable def ec26791_3356_1_128 :
    Nat :=
  ec26791_3356_1_3 ec26791_3356_1_127

@[reducible] noncomputable def ec26791_3356_1_130 :
    Nat :=
  Nat.add ec26791_3356_1_123 ec26791_3356_1_69

@[reducible] noncomputable def ec26791_3356_1_131 :
    Nat :=
  ec26791_3356_1_3 ec26791_3356_1_130

@[reducible] noncomputable def ec26791_3356_1_132 :
    Nat :=
  Nat.add ec26791_3356_1_121 ec26791_3356_1_79

@[reducible] noncomputable def ec26791_3356_1_134 :
    Nat :=
  ec26791_3356_1_3 ec26791_3356_1_132

@[reducible] noncomputable def ec26791_3356_1_136 :
    Nat :=
  Nat.add ec26791_3356_1_124 ec26791_3356_1_86

@[reducible] noncomputable def ec26791_3356_1_137 :
    Nat :=
  ec26791_3356_1_3 ec26791_3356_1_136

@[reducible] noncomputable def ec26791_3356_1_138 :
    Nat :=
  Nat.add ec26791_3356_1_120 ec26791_3356_1_110

@[reducible] noncomputable def ec26791_3356_1_139 :
    Nat :=
  Nat.add ec26791_3356_1_116 ec26791_3356_1_114

@[reducible] noncomputable def ec26791_3356_1_142 :
    Nat :=
  Nat.add ec26791_3356_1_122 ec26791_3356_1_126

@[reducible] noncomputable def ec26791_3356_1_145 :
    Nat :=
  Nat.add ec26791_3356_1_128 ec26791_3356_1_138

@[reducible] noncomputable def ec26791_3356_1_146 :
    Nat :=
  Nat.add ec26791_3356_1_137 ec26791_3356_1_134

@[reducible] noncomputable def ec26791_3356_1_148 :
    Nat :=
  Nat.add ec26791_3356_1_131 ec26791_3356_1_139

@[reducible] noncomputable def ec26791_3356_1_151 :
    Nat :=
  Nat.add ec26791_3356_1_115 ec26791_3356_1_146

theorem ec26791_3356_1_152 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_52 (ec26791_3356_1_150 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g)

theorem ec26791_3356_1_153 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g)

theorem ec26791_3356_1_154 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec26791_3356_1_52 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g)

theorem ec26791_3356_1_156 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51408) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec26791_3356_1_52 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g)

theorem ec26791_3356_1_157 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec26791_3356_1_155 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec26791_3356_1_155 g)

theorem ec26791_3356_1_159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec26791_3356_1_155 g)

theorem ec26791_3356_1_162 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec26791_3356_1_155 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec26791_3356_1_155 g)

@[reducible] noncomputable def ec26791_3356_1_165 :
    Nat :=
  Nat.add ec26791_3356_1_142 ec26791_3356_1_145

@[reducible] noncomputable def ec26791_3356_1_166 :
    Nat :=
  Nat.add ec26791_3356_1_148 ec26791_3356_1_151

theorem ec26791_3356_1_168 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_51 (ec26791_3356_1_149 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_51 ec26791_3356_1_10 (ec26791_3356_1_149 g) (ec26791_3356_1_152 g)

theorem ec26791_3356_1_171 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_49 (ec26791_3356_1_147 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_49 ec26791_3356_1_11 (ec26791_3356_1_147 g) (ec26791_3356_1_168 g)

theorem ec26791_3356_1_172 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_48 (ec26791_3356_1_144 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_48 (ec26791_3356_1_9 g) (ec26791_3356_1_144 g) (ec26791_3356_1_171 g)

theorem ec26791_3356_1_173 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_43 (ec26791_3356_1_143 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_43 (ec26791_3356_1_7 g) (ec26791_3356_1_143 g) (ec26791_3356_1_172 g)

theorem ec26791_3356_1_174 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 51408) ec26791_3356_1_52 (ec26791_3356_1_150 g) ec26791_3356_1_42 (ec26791_3356_1_141 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_3356_1_153 g ec26791_3356_1_42 (ec26791_3356_1_63 g) (ec26791_3356_1_141 g) (ec26791_3356_1_173 g)

@[reducible] noncomputable def ec26791_4046_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_4046_1_8 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec26791_4046_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec26791_4046_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_4046_1_1

@[reducible] noncomputable def ec26791_4046_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_3

@[reducible] noncomputable def ec26791_4046_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_14

@[reducible] noncomputable def ec26791_4046_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_19

@[reducible] noncomputable def ec26791_4046_1_26 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) (nat_lit 1) ec26791_4046_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584048))

@[reducible] noncomputable def ec26791_4046_1_27 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_4046_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_4046_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_25

@[reducible] noncomputable def ec26791_4046_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_28

@[reducible] noncomputable def ec26791_4046_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_32

@[reducible] noncomputable def ec26791_4046_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_33

@[reducible] noncomputable def ec26791_4046_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_34

@[reducible] noncomputable def ec26791_4046_1_38 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4046_1_29 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec26791_4046_1_13

@[reducible] noncomputable def ec26791_4046_1_39 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_4046_1_38 g)

@[reducible] noncomputable def ec26791_4046_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_35

@[reducible] noncomputable def ec26791_4046_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4046_1_3 ec26791_4046_1_40 ec26791_4046_1_26

@[reducible] noncomputable def ec26791_4046_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_4046_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_4046_1_1 ec26791_4046_1_63 ec26791_4046_1_27

@[reducible] noncomputable def ec26791_4046_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_4046_1_11 ec26791_4046_1_77

@[reducible] noncomputable def ec26791_4046_1_90 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_14) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4046_1_14 (ec26791_4046_1_39 g) ec26791_4046_1_65

@[reducible] noncomputable def ec26791_4046_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_19) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4046_1_19 (ec26791_4046_1_9 g) (ec26791_4046_1_90 g)

@[reducible] noncomputable def ec26791_4046_1_104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_25) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4046_1_25 ec26791_4046_1_67 (ec26791_4046_1_97 g)

@[reducible] noncomputable def ec26791_4046_1_107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_28) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4046_1_28 (ec26791_4046_1_8 g) (ec26791_4046_1_104 g)

@[reducible] noncomputable def ec26791_4046_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_32) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4046_1_32 ec26791_4046_1_6 (ec26791_4046_1_107 g)

@[reducible] noncomputable def ec26791_4046_1_111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4046_1_33 ec26791_4046_1_10 (ec26791_4046_1_109 g)

@[reducible] noncomputable def ec26791_4046_1_114 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_34) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4046_1_34 ec26791_4046_1_7 (ec26791_4046_1_111 g)

@[reducible] noncomputable def ec26791_4046_1_115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4046_1_35) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4046_1_35 ec26791_4046_1_5 (ec26791_4046_1_114 g)

@[reducible] noncomputable def ec26791_4046_1_116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4046_1_41 (ec26791_4046_1_115 g)

@[reducible] noncomputable def ec26791_4107_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_4107_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) (nat_lit 1)

@[reducible] noncomputable def ec26791_4107_1_8 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec26791_4107_1_10 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec26791_4107_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_4107_1_2

@[reducible] noncomputable def ec26791_4107_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_3

@[reducible] noncomputable def ec26791_4107_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_14

@[reducible] noncomputable def ec26791_4107_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_19

@[reducible] noncomputable def ec26791_4107_1_26 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) (nat_lit 1) ec26791_4107_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584048))

@[reducible] noncomputable def ec26791_4107_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_23

@[reducible] noncomputable def ec26791_4107_1_28 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_4107_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_4107_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_27

@[reducible] noncomputable def ec26791_4107_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_32

@[reducible] noncomputable def ec26791_4107_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_33

@[reducible] noncomputable def ec26791_4107_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_34

@[reducible] noncomputable def ec26791_4107_1_37 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4107_1_29 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4107_1_13

@[reducible] noncomputable def ec26791_4107_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_4107_1_37 g)

@[reducible] noncomputable def ec26791_4107_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_35

@[reducible] noncomputable def ec26791_4107_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4107_1_3 ec26791_4107_1_39 ec26791_4107_1_26

@[reducible] noncomputable def ec26791_4107_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_4107_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_4107_1_2 ec26791_4107_1_63 ec26791_4107_1_28

@[reducible] noncomputable def ec26791_4107_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_4107_1_11 ec26791_4107_1_77

@[reducible] noncomputable def ec26791_4107_1_90 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_14) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4107_1_14 (ec26791_4107_1_40 g) ec26791_4107_1_66

@[reducible] noncomputable def ec26791_4107_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_19) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4107_1_19 (ec26791_4107_1_8 g) (ec26791_4107_1_90 g)

@[reducible] noncomputable def ec26791_4107_1_104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_23) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4107_1_23 ec26791_4107_1_67 (ec26791_4107_1_97 g)

@[reducible] noncomputable def ec26791_4107_1_107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_27) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4107_1_27 (ec26791_4107_1_10 g) (ec26791_4107_1_104 g)

@[reducible] noncomputable def ec26791_4107_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_32) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4107_1_32 ec26791_4107_1_5 (ec26791_4107_1_107 g)

@[reducible] noncomputable def ec26791_4107_1_111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4107_1_33 ec26791_4107_1_6 (ec26791_4107_1_109 g)

@[reducible] noncomputable def ec26791_4107_1_114 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_34) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4107_1_34 ec26791_4107_1_7 (ec26791_4107_1_111 g)

@[reducible] noncomputable def ec26791_4107_1_115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4107_1_35) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4107_1_35 ec26791_4107_1_9 (ec26791_4107_1_114 g)

@[reducible] noncomputable def ec26791_4107_1_117 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4107_1_41 (ec26791_4107_1_115 g)

@[reducible] noncomputable def ec26791_4174_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec26791_4174_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) (nat_lit 1)

@[reducible] noncomputable def ec26791_4174_1_9 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec26791_4174_1_10 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec26791_4174_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_4174_1_1

@[reducible] noncomputable def ec26791_4174_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_3

@[reducible] noncomputable def ec26791_4174_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_14

@[reducible] noncomputable def ec26791_4174_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_20

@[reducible] noncomputable def ec26791_4174_1_26 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) (nat_lit 1) ec26791_4174_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584048))

@[reducible] noncomputable def ec26791_4174_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_25

@[reducible] noncomputable def ec26791_4174_1_28 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec26791_4174_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec26791_4174_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_27

@[reducible] noncomputable def ec26791_4174_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_32

@[reducible] noncomputable def ec26791_4174_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_33

@[reducible] noncomputable def ec26791_4174_1_35 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec26791_4174_1_29 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec26791_4174_1_12

@[reducible] noncomputable def ec26791_4174_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_34

@[reducible] noncomputable def ec26791_4174_1_39 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec26791_4174_1_35 g)

@[reducible] noncomputable def ec26791_4174_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_36

@[reducible] noncomputable def ec26791_4174_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4174_1_3 ec26791_4174_1_40 ec26791_4174_1_26

@[reducible] noncomputable def ec26791_4174_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec26791_4174_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec26791_4174_1_1 ec26791_4174_1_63 ec26791_4174_1_28

@[reducible] noncomputable def ec26791_4174_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec26791_4174_1_13 ec26791_4174_1_76

@[reducible] noncomputable def ec26791_4174_1_90 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_14) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4174_1_14 (ec26791_4174_1_39 g) ec26791_4174_1_65

@[reducible] noncomputable def ec26791_4174_1_97 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_20) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4174_1_20 (ec26791_4174_1_9 g) (ec26791_4174_1_90 g)

@[reducible] noncomputable def ec26791_4174_1_104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_25) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4174_1_25 ec26791_4174_1_67 (ec26791_4174_1_97 g)

@[reducible] noncomputable def ec26791_4174_1_107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_27) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4174_1_27 (ec26791_4174_1_10 g) (ec26791_4174_1_104 g)

@[reducible] noncomputable def ec26791_4174_1_109 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_32) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4174_1_32 ec26791_4174_1_6 (ec26791_4174_1_107 g)

@[reducible] noncomputable def ec26791_4174_1_111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_33) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4174_1_33 ec26791_4174_1_5 (ec26791_4174_1_109 g)

@[reducible] noncomputable def ec26791_4174_1_114 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_34) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4174_1_34 ec26791_4174_1_7 (ec26791_4174_1_111 g)

@[reducible] noncomputable def ec26791_4174_1_115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584048) ec26791_4174_1_36) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584048) ec26791_4174_1_36 ec26791_4174_1_8 (ec26791_4174_1_114 g)

@[reducible] noncomputable def ec26791_4174_1_118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584048) ec26791_4174_1_41 (ec26791_4174_1_115 g)

@[reducible] noncomputable def ec26791_4298_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) (nat_lit 1)

@[reducible] noncomputable def ec26791_4298_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_2

@[reducible] noncomputable def ec26791_4298_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_4

@[reducible] noncomputable def ec26791_4298_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_7

@[reducible] noncomputable def ec26791_4298_1_10 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) (nat_lit 1) ec26791_4298_1_6 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 262144000012429324296))

@[reducible] noncomputable def ec26791_4298_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_9

@[reducible] noncomputable def ec26791_4298_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_11

@[reducible] noncomputable def ec26791_4298_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_12

@[reducible] noncomputable def ec26791_4298_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_13

@[reducible] noncomputable def ec26791_4298_1_16 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_2) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) ec26791_4298_1_2 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec26791_4298_1_10

@[reducible] noncomputable def ec26791_4298_1_35 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_4) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) ec26791_4298_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec26791_4298_1_16 g)

@[reducible] noncomputable def ec26791_4298_1_47 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec26791_4298_1_44 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)

@[reducible] noncomputable def ec26791_4298_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ Real.exp (ec26791_4298_1_47 g)

@[reducible] noncomputable def ec26791_4298_1_51 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec26791_4298_1_48 g)

@[reducible] noncomputable def ec26791_4298_1_62 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_7) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) ec26791_4298_1_7 ec26791_4298_1_45 (ec26791_4298_1_35 g)

@[reducible] noncomputable def ec26791_4298_1_67 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) ec26791_4298_1_9 (ec26791_4298_1_48 g) (ec26791_4298_1_62 g)

@[reducible] noncomputable def ec26791_4298_1_68 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) ec26791_4298_1_11 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec26791_4298_1_67 g)

@[reducible] noncomputable def ec26791_4298_1_71 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) ec26791_4298_1_12 (ec26791_4298_1_51 g) (ec26791_4298_1_68 g)

@[reducible] noncomputable def ec26791_4298_1_73 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 262144000012429324296) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 262144000012429324296) ec26791_4298_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 262144000012429324296) ec26791_4298_1_13 (ec26791_4298_1_47 g) (ec26791_4298_1_71 g)

@[reducible] noncomputable def ec26791_4298_1_74 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 262144000012429324296) ec26791_4298_1_14 (ec26791_4298_1_73 g)

lemma card_le : (Fintype.card g.σ : ℝ) ≤ g.R := g.card

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

section

/-- The scale, with distinguished and helper vectors. Choose even an extra simulation
prime at the distinguished label (this prime will never be used). -/
structure Labels where
  star : Fin g.scale.N
  prime : Fin g.scale.N → ℕ
  prime_prime : ∀ i, (prime i).Prime
  prime_inj : Function.Injective prime
  prime_lo : ∀ i, exp (-400 * g.size) * g.height ≤ log (prime i)
  prime_hi : ∀ i, log (prime i) ≤ exp (-399 * g.size) * g.height
  z : Fin g.scale.N → g.σ → ℤ
  label : ∀ i, g.label (z i)
  at_star : z star = g.z₀
  sim : ∀ i t, (prime i : ℤ) ^ g.s ∣ z i t - g.z₀ t
  tiny : ∀ i, i ≠ star → ∀ t, |(z i t : ℝ)| ≤ exp (exp (-390 * g.size) * g.height)

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

theorem ec74239_1292_1_150 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1292_1_25 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec74239_1292_1_25 ec74239_1292_1_145

theorem ec74239_1292_1_153 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1292_1_149 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1292_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_1292_1_149

theorem ec74239_1292_1_169 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1292_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162

theorem ec74239_1292_1_170 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162 ec74239_1292_1_21 ec74239_1292_1_162 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162

theorem ec74239_1292_1_220 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162 ec74239_1292_1_4 ec74239_1292_1_64 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162 ec74239_1292_1_4 ec74239_1292_1_142 ec74239_1292_1_64 ec74239_1292_1_170

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


