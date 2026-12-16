-- Prove2me | Definitions.hex_98.hex_fd.Def_OAIQ844VE093
-- name    : OAIQ844VE093
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:24:51.983939+00:00
-- url     : https://prove2.me/theorems/98fdfff8-ea9b-5030-9780-ed698444ee16
-- title:
--   Definitions bundle OAIQ844VE093 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 198 declarations of OpenAI's Lean: 151 definitions, 1 inductive type or structure and 46 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_1110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_188`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_200`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_203`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_207`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_212`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_214`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup.ec27162_4222_1_220` and 112 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_ModelContactEncoding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ModelContactEncoding.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TransportNetwork`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportNetwork.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE044`, `OAIQ844VE053`, `OAIQ844VE058`, `OAIQ844VE061`, `OAIQ844VE062`, `OAIQ844VE065` and `OAIQ844VE071` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE111`, `OAIQ844VE116`, `OAIQ844VE118`, `OAIQ844VE119`, `OAIQ844VE123` and `OAIQ844VE140`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Units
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
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_1b.hex_f5.Def_OAIQ844VE044
import Definitions.hex_46.hex_2c.Def_OAIQ844VE053
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058
import Definitions.hex_f6.hex_60.Def_OAIQ844VE061
import Definitions.hex_a7.hex_0e.Def_OAIQ844VE062
import Definitions.hex_38.hex_24.Def_OAIQ844VE065
import Definitions.hex_92.hex_07.Def_OAIQ844VE071

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

variable {p : ℕ}
  [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section

omit g [Fact p.Prime] in
theorem ec73929_4665_1_124 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec73929_4665_1_55 B) ec73929_4665_1_67) (ec73929_4665_1_55 B) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec73929_4665_1_55 B) ec73929_4665_1_67 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec73929_4665_1_61 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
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
@[reducible] noncomputable def ec27162_4222_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_50 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_86

omit g in
@[reducible] noncomputable def ec27162_4222_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_91

omit g in
@[reducible] noncomputable def ec27162_4222_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_73

omit g in
@[reducible] noncomputable def ec27162_4222_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_73

omit g in
@[reducible] noncomputable def ec27162_4222_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_79

omit g in
@[reducible] noncomputable def ec27162_4222_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_79

omit g in
@[reducible] noncomputable def ec27162_4222_1_113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_86

omit g in
@[reducible] noncomputable def ec27162_4222_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_91

omit g in
@[reducible] noncomputable def ec27162_4222_1_126 :
    Nat :=
  ec27162_4222_1_100 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_129 :
    Nat :=
  ec27162_4222_1_104 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_131 :
    Nat :=
  ec27162_4222_1_114 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_145 :
    Nat :=
  ec27162_4222_1_110 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_148 :
    Nat :=
  ec27162_4222_1_105 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_151 :
    Nat :=
  ec27162_4222_1_113 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_155 :
    Nat :=
  ec27162_4222_1_103 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_156 :
    Nat :=
  ec27162_4222_1_109 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_144

omit g in
@[reducible] noncomputable def ec27162_4222_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_142

omit g in
@[reducible] noncomputable def ec27162_4222_1_167 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_158

omit g in
@[reducible] noncomputable def ec27162_4222_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_136

omit g in
@[reducible] noncomputable def ec27162_4222_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_130

omit g in
@[reducible] noncomputable def ec27162_4222_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_158

omit g in
@[reducible] noncomputable def ec27162_4222_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_130

omit g in
@[reducible] noncomputable def ec27162_4222_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_142

omit g in
@[reducible] noncomputable def ec27162_4222_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_136

omit g in
@[reducible] noncomputable def ec27162_4222_1_188 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_144

omit g in
@[reducible] noncomputable def ec27162_4222_1_191 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_150

omit g in
@[reducible] noncomputable def ec27162_4222_1_192 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_150

omit g in
@[reducible] noncomputable def ec27162_4222_1_194 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_148

omit g in
@[reducible] noncomputable def ec27162_4222_1_197 :
    Nat :=
  ec27162_4222_1_110 ec27162_4222_1_26

omit g in
@[reducible] noncomputable def ec27162_4222_1_199 :
    Nat :=
  ec27162_4222_1_163 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_200 :
    Nat :=
  ec27162_4222_1_165 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_203 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_155

omit g in
@[reducible] noncomputable def ec27162_4222_1_207 :
    Nat :=
  ec27162_4222_1_177 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_208 :
    Nat :=
  ec27162_4222_1_183 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_212 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_145

omit g in
@[reducible] noncomputable def ec27162_4222_1_214 :
    Nat :=
  ec27162_4222_1_113 ec27162_4222_1_28

omit g in
@[reducible] noncomputable def ec27162_4222_1_217 :
    Nat :=
  ec27162_4222_1_192 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_220 :
    Nat :=
  ec27162_4222_1_178 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_223 :
    Nat :=
  ec27162_4222_1_191 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_225 :
    Nat :=
  ec27162_4222_1_103 ec27162_4222_1_24

omit g in
@[reducible] noncomputable def ec27162_4222_1_233 :
    Nat :=
  Nat.mul (nat_lit 10000000001) ec27162_4222_1_126

omit g in
@[reducible] noncomputable def ec27162_4222_1_235 :
    Nat :=
  ec27162_4222_1_173 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_237 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_4222_1_156

omit g in
@[reducible] noncomputable def ec27162_4222_1_239 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_4222_1_131

omit g in
@[reducible] noncomputable def ec27162_4222_1_242 :
    Nat :=
  ec27162_4222_1_188 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_243 :
    Nat :=
  Nat.mul (nat_lit 5865) ec27162_4222_1_129

omit g in
@[reducible] noncomputable def ec27162_4222_1_244 :
    Nat :=
  ec27162_4222_1_105 ec27162_4222_1_0

omit g in
@[reducible] noncomputable def ec27162_4222_1_247 :
    Nat :=
  ec27162_4222_1_167 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_251 :
    Nat :=
  ec27162_4222_1_187 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_254 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_151

omit g in
@[reducible] noncomputable def ec27162_4222_1_255 :
    Nat :=
  ec27162_4222_1_171 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_229

omit g in
@[reducible] noncomputable def ec27162_4222_1_264 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_229

omit g in
@[reducible] noncomputable def ec27162_4222_1_265 :
    Nat :=
  ec27162_4222_1_264 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_266 :
    Nat :=
  ec27162_4222_1_167 ec27162_4222_1_36

omit g in
@[reducible] noncomputable def ec27162_4222_1_271 :
    Nat :=
  ec27162_4222_1_163 ec27162_4222_1_16

omit g in
@[reducible] noncomputable def ec27162_4222_1_272 :
    Nat :=
  ec27162_4222_1_177 ec27162_4222_1_36

omit g in
@[reducible] noncomputable def ec27162_4222_1_274 :
    Nat :=
  ec27162_4222_1_191 ec27162_4222_1_6

omit g in
@[reducible] noncomputable def ec27162_4222_1_283 :
    Nat :=
  ec27162_4222_1_173 ec27162_4222_1_39

omit g in
@[reducible] noncomputable def ec27162_4222_1_285 :
    Nat :=
  Nat.mul (nat_lit 20493) ec27162_4222_1_200

omit g in
@[reducible] noncomputable def ec27162_4222_1_287 :
    Nat :=
  ec27162_4222_1_257 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_288 :
    Nat :=
  ec27162_4222_1_171 ec27162_4222_1_17

omit g in
@[reducible] noncomputable def ec27162_4222_1_291 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_4222_1_247

omit g in
@[reducible] noncomputable def ec27162_4222_1_305 :
    Nat :=
  ec27162_4222_1_178 ec27162_4222_1_39

omit g in
@[reducible] noncomputable def ec27162_4222_1_310 :
    Nat :=
  ec27162_4222_1_192 ec27162_4222_1_6

omit g in
@[reducible] noncomputable def ec27162_4222_1_313 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_4222_1_244

omit g in
@[reducible] noncomputable def ec27162_4222_1_314 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_197

omit g in
@[reducible] noncomputable def ec27162_4222_1_317 :
    Nat :=
  ec27162_4222_1_187 ec27162_4222_1_17

omit g in
@[reducible] noncomputable def ec27162_4222_1_319 :
    Nat :=
  ec27162_4222_1_183 ec27162_4222_1_44

omit g in
@[reducible] noncomputable def ec27162_4222_1_322 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_4222_1_199

omit g in
@[reducible] noncomputable def ec27162_4222_1_326 :
    Nat :=
  ec27162_4222_1_188 ec27162_4222_1_16

omit g in
@[reducible] noncomputable def ec27162_4222_1_327 :
    Nat :=
  Nat.add ec27162_4222_1_255 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec27162_4222_1_329 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_4222_1_235

omit g in
@[reducible] noncomputable def ec27162_4222_1_333 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_223

omit g in
@[reducible] noncomputable def ec27162_4222_1_334 :
    Nat :=
  ec27162_4222_1_165 ec27162_4222_1_44

omit g in
@[reducible] noncomputable def ec27162_4222_1_336 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec27162_4222_1_203

omit g in
@[reducible] noncomputable def ec27162_4222_1_339 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec27162_4222_1_212

omit g in
@[reducible] noncomputable def ec27162_4222_1_340 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1410065408)) ec27162_4222_1_254

omit g in
@[reducible] noncomputable def ec27162_4222_1_341 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5608)) ec27162_4222_1_194

omit g in
@[reducible] noncomputable def ec27162_4222_1_344 :
    Nat :=
  ec27162_4222_1_163 ec27162_4222_1_64

omit g in
@[reducible] noncomputable def ec27162_4222_1_348 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_4222_1_271

omit g in
@[reducible] noncomputable def ec27162_4222_1_350 :
    Nat :=
  ec27162_4222_1_188 ec27162_4222_1_64

omit g in
@[reducible] noncomputable def ec27162_4222_1_354 :
    Nat :=
  ec27162_4222_1_165 ec27162_4222_1_80

omit g in
@[reducible] noncomputable def ec27162_4222_1_356 :
    Nat :=
  ec27162_4222_1_171 ec27162_4222_1_66

omit g in
@[reducible] noncomputable def ec27162_4222_1_359 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_326

omit g in
@[reducible] noncomputable def ec27162_4222_1_361 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_4222_1_287

omit g in
@[reducible] noncomputable def ec27162_4222_1_362 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_4222_1_274

omit g in
@[reducible] noncomputable def ec27162_4222_1_364 :
    Nat :=
  Nat.mul (nat_lit 20493) ec27162_4222_1_287

omit g in
@[reducible] noncomputable def ec27162_4222_1_366 :
    Nat :=
  ec27162_4222_1_191 ec27162_4222_1_89

omit g in
@[reducible] noncomputable def ec27162_4222_1_367 :
    Nat :=
  ec27162_4222_1_183 ec27162_4222_1_80

omit g in
@[reducible] noncomputable def ec27162_4222_1_372 :
    Nat :=
  ec27162_4222_1_177 ec27162_4222_1_81

omit g in
@[reducible] noncomputable def ec27162_4222_1_373 :
    Nat :=
  ec27162_4222_1_167 ec27162_4222_1_81

omit g in
@[reducible] noncomputable def ec27162_4222_1_375 :
    Nat :=
  ec27162_4222_1_187 ec27162_4222_1_66

omit g in
@[reducible] noncomputable def ec27162_4222_1_379 :
    Nat :=
  ec27162_4222_1_178 ec27162_4222_1_85

omit g in
@[reducible] noncomputable def ec27162_4222_1_381 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_272

omit g in
@[reducible] noncomputable def ec27162_4222_1_385 :
    Nat :=
  Nat.mul (nat_lit 33) ec27162_4222_1_310

omit g in
@[reducible] noncomputable def ec27162_4222_1_387 :
    Nat :=
  ec27162_4222_1_264 ec27162_4222_1_32

omit g in
@[reducible] noncomputable def ec27162_4222_1_389 :
    Nat :=
  ec27162_4222_1_257 ec27162_4222_1_32

omit g in
@[reducible] noncomputable def ec27162_4222_1_395 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_4222_1_350

omit g in
@[reducible] noncomputable def ec27162_4222_1_401 :
    Nat :=
  ec27162_4222_1_264 ec27162_4222_1_71

omit g in
@[reducible] noncomputable def ec27162_4222_1_402 :
    Nat :=
  Nat.mul (nat_lit 12800) ec27162_4222_1_367

omit g in
@[reducible] noncomputable def ec27162_4222_1_406 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_4222_1_354

omit g in
@[reducible] noncomputable def ec27162_4222_1_413 :
    Nat :=
  ec27162_4222_1_257 ec27162_4222_1_71

omit g in
@[reducible] noncomputable def ec27162_4222_1_415 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32)) ec27162_4222_1_362

omit g in
theorem ec27162_4222_1_416 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec27162_4222_1_50 ec27162_4222_1_306 ec27162_4222_1_50 ec27162_4222_1_306 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec27162_4222_1_50 ec27162_4222_1_306

omit g in
@[reducible] noncomputable def ec27162_4222_1_420 :
    Nat :=
  ec27162_4222_1_264 ec27162_4222_1_159

omit g in
theorem ec27162_4222_1_429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_4222_1_414

omit g in
@[reducible] noncomputable def ec27162_4222_1_430 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_4222_1_413

omit g in
@[reducible] noncomputable def ec27162_4222_1_432 :
    Nat :=
  ec27162_4222_1_257 ec27162_4222_1_159

omit g in
@[reducible] noncomputable def ec27162_4222_1_438 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_4222_1_401

omit g in
@[reducible] noncomputable def ec27162_4222_1_458 :
    Nat :=
  Nat.add ec27162_4222_1_239 ec27162_4222_1_225

omit g in
@[reducible] noncomputable def ec27162_4222_1_461 :
    Nat :=
  Nat.add ec27162_4222_1_233 ec27162_4222_1_214

omit g in
@[reducible] noncomputable def ec27162_4222_1_462 :
    Nat :=
  Nat.mul (nat_lit 1280) ec27162_4222_1_420

omit g in
@[reducible] noncomputable def ec27162_4222_1_472 :
    Nat :=
  Nat.add ec27162_4222_1_237 ec27162_4222_1_314

omit g in
@[reducible] noncomputable def ec27162_4222_1_474 :
    Nat :=
  Nat.add ec27162_4222_1_317 ec27162_4222_1_251

omit g in
@[reducible] noncomputable def ec27162_4222_1_477 :
    Nat :=
  Nat.add ec27162_4222_1_283 ec27162_4222_1_235

omit g in
@[reducible] noncomputable def ec27162_4222_1_484 :
    Nat :=
  Nat.add ec27162_4222_1_243 ec27162_4222_1_313

omit g in
@[reducible] noncomputable def ec27162_4222_1_493 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 33) ec27162_4222_1_475

omit g in
@[reducible] noncomputable def ec27162_4222_1_506 :
    Nat :=
  Nat.add ec27162_4222_1_329 ec27162_4222_1_305

omit g in
@[reducible] noncomputable def ec27162_4222_1_509 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_4222_1_475

omit g in
@[reducible] noncomputable def ec27162_4222_1_512 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec27162_4222_1_475

omit g in
@[reducible] noncomputable def ec27162_4222_1_513 :
    Nat :=
  Nat.add ec27162_4222_1_217 ec27162_4222_1_385

omit g in
@[reducible] noncomputable def ec27162_4222_1_530 :
    Nat :=
  Nat.add ec27162_4222_1_291 ec27162_4222_1_381

omit g in
@[reducible] noncomputable def ec27162_4222_1_535 :
    Nat :=
  Nat.add ec27162_4222_1_266 ec27162_4222_1_372

omit g in
@[reducible] noncomputable def ec27162_4222_1_536 :
    Nat :=
  Nat.add ec27162_4222_1_322 ec27162_4222_1_359

omit g in
@[reducible] noncomputable def ec27162_4222_1_551 :
    Nat :=
  Nat.add ec27162_4222_1_406 ec27162_4222_1_319

omit g in
@[reducible] noncomputable def ec27162_4222_1_564 :
    Nat :=
  Nat.add ec27162_4222_1_285 ec27162_4222_1_402

omit g in
@[reducible] noncomputable def ec27162_4222_1_570 :
    Nat :=
  ec27162_4222_1_4 ec27162_4222_1_535

omit g in
@[reducible] noncomputable def ec27162_4222_1_571 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec27162_4222_1_536

omit g in
@[reducible] noncomputable def ec27162_4222_1_591 :
    Nat :=
  Nat.add ec27162_4222_1_348 ec27162_4222_1_395

omit g in
@[reducible] noncomputable def ec27162_4222_1_599 :
    Nat :=
  ec27162_4222_1_34 ec27162_4222_1_551

omit g in
@[reducible] noncomputable def ec27162_4222_1_601 :
    Nat :=
  ec27162_4222_1_9 ec27162_4222_1_564

omit g in
@[reducible] noncomputable def ec27162_4222_1_619 :
    Nat :=
  Nat.add ec27162_4222_1_361 ec27162_4222_1_438

omit g in
@[reducible] noncomputable def ec27162_4222_1_628 :
    Real :=
  ec27162_4222_1_230 ec27162_4222_1_512

omit g in
@[reducible] noncomputable def ec27162_4222_1_631 :
    Nat :=
  ec27162_4222_1_4 ec27162_4222_1_591

omit g in
@[reducible] noncomputable def ec27162_4222_1_632 :
    Nat :=
  Nat.add ec27162_4222_1_364 ec27162_4222_1_462

omit g in
@[reducible] noncomputable def ec27162_4222_1_652 :
    Nat :=
  ec27162_4222_1_34 ec27162_4222_1_619

omit g in
@[reducible] noncomputable def ec27162_4222_1_659 :
    Nat :=
  Nat.add ec27162_4222_1_474 ec27162_4222_1_356

omit g in
@[reducible] noncomputable def ec27162_4222_1_662 :
    Nat :=
  Nat.add ec27162_4222_1_430 ec27162_4222_1_432

omit g in
@[reducible] noncomputable def ec27162_4222_1_666 :
    Nat :=
  Nat.add ec27162_4222_1_477 ec27162_4222_1_379

omit g in
@[reducible] noncomputable def ec27162_4222_1_673 :
    Nat :=
  ec27162_4222_1_4 ec27162_4222_1_632

omit g in
@[reducible] noncomputable def ec27162_4222_1_688 :
    Nat :=
  Nat.add ec27162_4222_1_513 ec27162_4222_1_366

omit g in
theorem ec27162_4222_1_697 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A) ec27162_4222_1_86 (ec27162_4222_1_613 A) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A)

omit g in
theorem ec27162_4222_1_698 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_86 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A)

omit g in
theorem ec27162_4222_1_699 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_86 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A)

omit g in
theorem ec27162_4222_1_704 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_596 A) ec27162_4222_1_127 (ec27162_4222_1_596 A) :=
  fun (A : Real) ↦ ec27162_4222_1_196 (ec27162_4222_1_596 A)

omit g in
theorem ec27162_4222_1_706 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_596 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_596 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_127 d) :=
  fun (A : Real) ↦ ec27162_4222_1_236 (ec27162_4222_1_596 A)

omit g in
theorem ec27162_4222_1_707 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_596 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_596 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_127 d) :=
  fun (A : Real) ↦ ec27162_4222_1_250 (ec27162_4222_1_596 A)

omit g in
theorem ec27162_4222_1_721 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_596 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_596 A) d t :=
  fun (A : Real) ↦ ec27162_4222_1_205 (ec27162_4222_1_596 A)

omit g in
theorem ec27162_4222_1_730 :
    ∀ (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_709 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_709 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_709 A)

omit g in
theorem ec27162_4222_1_731 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615

omit g in
theorem ec27162_4222_1_735 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_142 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615

omit g in
theorem ec27162_4222_1_737 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615 ec27162_4222_1_142 ec27162_4222_1_615 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615

omit g in
theorem ec27162_4222_1_738 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_142 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615

omit g in
theorem ec27162_4222_1_741 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A) ec27162_4222_1_73 (ec27162_4222_1_636 A) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A)

omit g in
theorem ec27162_4222_1_742 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_73 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A)

omit g in
theorem ec27162_4222_1_743 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_73 d) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A)

omit g in
theorem ec27162_4222_1_744 :
    ∀ (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_709 A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_709 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_709 A)

omit g in
theorem ec27162_4222_1_748 :
    ∀ (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_740 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_740 A) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_740 A) (Nat.add k l) Bool.true :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_740 A)

omit g in
theorem ec27162_4222_1_752 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_734 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_734 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_4222_1_734

omit g in
theorem ec27162_4222_1_759 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_734 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_734 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_4222_1_734

omit g in
theorem ec27162_4222_1_760 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_734 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_734 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_4222_1_734

omit g in
theorem ec27162_4222_1_792 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676 ec27162_4222_1_79 ec27162_4222_1_676 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676

omit g in
theorem ec27162_4222_1_801 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_79 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676

omit g in
theorem ec27162_4222_1_804 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_79 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676

omit g in
@[reducible] noncomputable def ec27162_4222_1_843 :
    Nat :=
  Nat.add ec27162_4222_1_662 ec27162_4222_1_387

omit g in
theorem ec27162_4222_1_845 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A) ec27162_4222_1_130 (ec27162_4222_1_736 A) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A)

omit g in
theorem ec27162_4222_1_856 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A) ec27162_4222_1_136 (ec27162_4222_1_732 A) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec27162_4222_1_136 (ec27162_4222_1_732 A)

omit g in
theorem ec27162_4222_1_864 :
    ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_851 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_4222_1_851 A)

omit g in
theorem ec27162_4222_1_866 :
    ∀ (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_851 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_851 A) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_851 A) (Nat.add k l) Bool.false :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_851 A)

omit g in
theorem ec27162_4222_1_867 :
    ∀ (A : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_851 A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_851 A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_851 A) (Nat.add k l) (Bool.or s t) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_851 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_875 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec27162_4222_1_843

omit g in
theorem ec27162_4222_1_882 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_4222_1_127 (ec27162_4222_1_798 A) ec27162_4222_1_127 (ec27162_4222_1_798 A) :=
  fun (A : Real) ↦ ec27162_4222_1_196 (ec27162_4222_1_798 A)

omit g in
theorem ec27162_4222_1_892 :
    ∀ (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_888 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_888 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_888 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_894 :
    Nat :=
  Nat.add ec27162_4222_1_415 ec27162_4222_1_688

omit g in
theorem ec27162_4222_1_896 :
    ∀ (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_888 A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_888 A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_888 A)

omit g in
theorem ec27162_4222_1_902 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805 ec27162_4222_1_229 ec27162_4222_1_805 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec27162_4222_1_229 ec27162_4222_1_805

omit g in
theorem ec27162_4222_1_910 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_901 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_901 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_4222_1_901

omit g in
theorem ec27162_4222_1_911 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_4222_1_901

omit g in
theorem ec27162_4222_1_913 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_901 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_901 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_4222_1_901

omit g in
theorem ec27162_4222_1_914 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_901 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_4222_1_901

omit g in
theorem ec27162_4222_1_915 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_901 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_901 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_4222_1_901 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_4222_1_901

omit g in
theorem ec27162_4222_1_1029 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_4222_1_102) ec27162_4222_1_287 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec27162_4222_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_4222_1_102)) (Nat.mul n ec27162_4222_1_287) :=
  ec27162_4222_1_911 ec27162_4222_1_102 ec27162_4222_1_287

omit g in
@[reducible] noncomputable def ec27162_4222_1_1110 :
    Nat :=
  Nat.add ec27162_4222_1_673 ec27162_4222_1_875

omit g in
theorem ec27162_4222_1_1151 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A) ec27162_4222_1_28 ec27162_4222_1_316 :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A) ec27162_4222_1_28 (ec27162_4222_1_409 A) ec27162_4222_1_316 (ec27162_4222_1_697 A)

omit g in
theorem ec27162_4222_1_1169 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615 ec27162_4222_1_80 ec27162_4222_1_467 :=
  ec27162_4222_1_731 ec27162_4222_1_80 ec27162_4222_1_57 ec27162_4222_1_467 ec27162_4222_1_737

omit g in
theorem ec27162_4222_1_1173 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A) ec27162_4222_1_0 ec27162_4222_1_309 :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24484) ec27162_4222_1_73 (ec27162_4222_1_636 A) ec27162_4222_1_0 (ec27162_4222_1_435 A) ec27162_4222_1_309 (ec27162_4222_1_741 A)

omit g in
theorem ec27162_4222_1_1214 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676 ec27162_4222_1_26 ec27162_4222_1_289 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676 ec27162_4222_1_26 ec27162_4222_1_475 ec27162_4222_1_289 ec27162_4222_1_792

omit g in
theorem ec27162_4222_1_1277 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec27162_4222_1_142 ec27162_4222_1_615 ec27162_4222_1_44 ec27162_4222_1_299 :=
  ec27162_4222_1_731 ec27162_4222_1_44 ec27162_4222_1_61 ec27162_4222_1_299 ec27162_4222_1_1169

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ModelContactEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding contact data from a model

The model input uses the same field element codes throughout, including
for coefficients in the ring of S-integers. It consists of

* A list of generators for the excluded primes, flattened to one list of field elements.
* An affine cover of the model with coordinates generating each patch ring over the S-integers.
* Graph equations for the identification of generic fibres. Coordinates on the source patch
  come first, followed by those on the model patch. Include patch equations where needed.
* Equations on each model patch for the support of the closed subscheme.

The conversion from `ModelInput` to `ContactCode` is primitive recursive.
-/

section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

namespace ModelInput

abbrev Piece := (ℕ × List Poly) × List Poly

end ModelInput

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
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

@[reducible] noncomputable def ec99356_1262_1_171 :
    Nat :=
  Nat.mul (nat_lit 262144) ec99356_1262_1_149

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportNetwork
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport networks at the simulation primes

The first integral transport is common to all labels. The second has
a smaller leakage allowance. At each helper its matrix must agree
with the target matrix modulo a power of the simulation prime.

After fixing the parameters, including the height `P.H`, the degree
parameters `T` and `q` grow in bounded proportion. The list length
is polynomial in `q` with an exponent that may depend on `P`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

variable (P : ProbeParameters)

attribute [local instance] s_ne_zero

/-- Two legs with controlled height per label, congruences and leakage.
Uniform over all channels (`Fin P.σ.n`). -/
structure Network (T : ℕ) (W : PacketSys (G P.s ℤ)) (y : Fin P.σ.N → Fin P.σ.n → ℤ) where
  start : ℝ
  hub : ℝ
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size_minus : log (Fintype.card (Box P.s start)) ≤ P.σ.B
  size_plus : log (Fintype.card (Box P.s hub)) ≤ P.σ.cmask * P.σ.B
  minus : D → Box P.s start
  plus : D → Box P.s hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : Fin P.σ.N → Fin P.σ.n → Matrix D D ℤ
  via_good (i : Fin P.σ.N) :
    Good W (fun x => (minus x).val) (fun x => (plus x).val)
      via (P.σ.zeta * height P T i / (8 * P.σ.n)) (exp (-P.σ.lam * P.σ.B))
  leg_good (i j) :
    Good W (fun x => (plus x).val) (fun x => (plus x).val * central P.s (y i j))
      (leg i j) (P.σ.zeta * height P T i / (8 * P.σ.n)) (exp (-P.σ.kappa * P.σ.B))
  leg_cong (i) (hi : i ≠ P.star) (j) :
    red (P.prime i ^ P.prec T) (leg i j) =
    red (P.prime i ^ P.prec T) (leg P.star j)

attribute [instance] Network.fin Network.dec Network.nonempty

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

abbrev Mask := G P.s ℤ
abbrev Label := Fin P.σ.N

@[reducible] noncomputable def ec74239_1292_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) ec74239_1292_1_18

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


