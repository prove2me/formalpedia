-- Prove2me | Definitions.hex_3f.hex_b4.Def_OAIQ844VE266
-- name    : OAIQ844VE266
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:24:53.795247+00:00
-- url     : https://prove2.me/theorems/3fb4cf8f-4e66-54a7-8dea-ff1712e61b78
-- title:
--   Definitions bundle OAIQ844VE266 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 88 declarations of OpenAI's Lean: 28 definitions and 60 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_240`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1449`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1450`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_274`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_275`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_288`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_289`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_96`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_98`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE250`, `OAIQ844VE251`, `OAIQ844VE252`, `OAIQ844VE253` and `OAIQ844VE256` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE276`, `OAIQ844VE278`, `OAIQ844VE279`, `OAIQ844VE280`, `OAIQ844VE282` and `OAIQ844VE283`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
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
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_b7.hex_d5.Def_OAIQ844VE250
import Definitions.hex_ab.hex_46.Def_OAIQ844VE251
import Definitions.hex_b2.hex_9d.Def_OAIQ844VE252
import Definitions.hex_68.hex_dc.Def_OAIQ844VE253
import Definitions.hex_c2.hex_2b.Def_OAIQ844VE256

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

/-! ## Single correction -/

omit g [Fact p.Prime] in
theorem ec73929_5836_1_563 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E D' E' : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) (ec73929_5836_1_66 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D E f → @LE.le.{0} Real Real.instLE D D' → @LE.le.{0} Real Real.instLE E E' → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_5836_1_66 B K H a) p (Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a i))) D' E' f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @ec73929_5836_1_502 B K H a p

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

include g

/-! ## Target -/

omit g in
theorem ec27162_7006_1_1750 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 582760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 582760) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) d t :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1752 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 582760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 582760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_372 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1754 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 582760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 582760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 582760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_372 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1755 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1756 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1753 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1753 A D κ H c B K S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1753 A D κ H c B K S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1753 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1757 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1753 A D κ H c B K S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1753 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1753 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1759 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1753 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1753 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_1753 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1760 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1753 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1753 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1753 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1761 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1709 A D κ H c B K S) ec27162_7006_1_789 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1709 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 255)) ec27162_7006_1_789) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_1709 A D κ H c B K S) ec27162_7006_1_789 Bool.true (nat_lit 255)

omit g in
theorem ec27162_7006_1_1796 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_609 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)

omit g in
theorem ec27162_7006_1_1797 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) d t :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)

omit g in
theorem ec27162_7006_1_1800 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_609 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2800) ec27162_7006_1_609 (ec27162_7006_1_1778 H K)

omit g in
theorem ec27162_7006_1_1801 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1795 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1795 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_1795 H K)

omit g in
theorem ec27162_7006_1_1803 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1795 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1795 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1795 H K)

omit g in
theorem ec27162_7006_1_1804 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1795 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1795 H K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1795 H K) (Nat.add k l) Bool.true :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_1795 H K)

omit g in
theorem ec27162_7006_1_1805 :
    ∀ (H K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1795 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1795 H K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1795 H K) (Nat.add k l) Bool.false :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_7006_1_1795 H K)

omit g in
theorem ec27162_7006_1_1806 :
    ∀ (H K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1795 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1795 H K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1795 H K) (Nat.add k l) (Bool.or s t) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1795 H K)

omit g in
theorem ec27162_7006_1_1830 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S) d t :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_330 (ec27162_7006_1_1822 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1831 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_302 (ec27162_7006_1_1822 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1833 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_223 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_377 (ec27162_7006_1_1822 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1835 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1829 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_1829 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1873 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1134 B K) ec27162_7006_1_121 (ec27162_7006_1_830 B K) :=
  fun (B K : Real) ↦ ec27162_7006_1_1307 B K ec27162_7006_1_121 (ec27162_7006_1_54 B) (ec27162_7006_1_830 B K) (ec27162_7006_1_1738 B K)

omit g in
theorem ec27162_7006_1_1874 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_323 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_472 (ec27162_7006_1_1869 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1875 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_461 (ec27162_7006_1_1869 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1876 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S) d t :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_488 (ec27162_7006_1_1869 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1878 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_323 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_449 (ec27162_7006_1_1869 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1880 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1879 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1879 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_1879 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1881 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1879 A D κ H c B K S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1879 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1879 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1882 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1879 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1883 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_1879 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1887 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6007316) ec27162_7006_1_125 (ec27162_7006_1_1324 B K)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_125 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec27162_7006_1_1367 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6007316)) (ec27162_7006_1_1792 B K)

omit g in
theorem ec27162_7006_1_1902 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_7006_1_321 ec27162_7006_1_1069) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_157) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_321 ec27162_7006_1_44) :=
  ec27162_7006_1_1219 ec27162_7006_1_44 ec27162_7006_1_157 ec27162_7006_1_371 ec27162_7006_1_1843

omit g in
theorem ec27162_7006_1_1905 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) ec27162_7006_1_1097 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 255)) ec27162_7006_1_1097) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1883 A D κ H c B K S ec27162_7006_1_1097 Bool.false (nat_lit 255)

omit g in
theorem ec27162_7006_1_1926 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) ec27162_7006_1_847 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) ec27162_7006_1_1149 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1879 A D κ H c B K S) (Nat.add ec27162_7006_1_847 ec27162_7006_1_1149) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1882 A D κ H c B K S ec27162_7006_1_847 ec27162_7006_1_1149 Bool.true Bool.false

omit g in
theorem ec27162_7006_1_1927 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1134 B K) ec27162_7006_1_22 ec27162_7006_1_439 :=
  fun (B K : Real) ↦ ec27162_7006_1_1307 B K ec27162_7006_1_22 (ec27162_7006_1_497 B K) ec27162_7006_1_439 (ec27162_7006_1_1873 B K)

omit g in
theorem ec27162_7006_1_1934 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec27162_7006_1_320 ec27162_7006_1_1065) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_320 (nat_lit 1)) :=
  ec27162_7006_1_1207 (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096)) ec27162_7006_1_1903

omit g in
theorem ec27162_7006_1_1944 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S) ec27162_7006_1_146 (ec27162_7006_1_704 B) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1707 A D κ H c B K S ec27162_7006_1_146 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_704 B) (ec27162_7006_1_1705 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1954 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_238 ec27162_7006_1_28) :=
  fun (B K : Real) ↦ ec27162_7006_1_1587 B K ec27162_7006_1_28 ec27162_7006_1_157 (ec27162_7006_1_1059 B K) (ec27162_7006_1_1909 B K)

omit g in
theorem ec27162_7006_1_1965 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) ec27162_7006_1_207 ec27162_7006_1_1170 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1750 A D κ H c B K S ec27162_7006_1_207 (ec27162_7006_1_1542 A D κ H c B K S) ec27162_7006_1_1170 (ec27162_7006_1_1755 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1984 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K)) (ec27162_7006_1_1093 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_252 ec27162_7006_1_43) :=
  fun (B K : Real) ↦ ec27162_7006_1_1659 B K ec27162_7006_1_43 (ec27162_7006_1_1093 B K) ec27162_7006_1_411 (ec27162_7006_1_1931 B K)

omit g in
theorem ec27162_7006_1_1995 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec27162_7006_1_211 (ec27162_7006_1_1686 A D κ H c B K S) ec27162_7006_1_15 ec27162_7006_1_419 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1707 A D κ H c B K S ec27162_7006_1_15 (ec27162_7006_1_54 B) ec27162_7006_1_419 (ec27162_7006_1_1944 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1996 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1593 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_1527 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_1527 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_7006_1_1593 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_1527 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_102 H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_1593 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_7006_1_1575 A D κ H c B K S).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_102 H) (ec27162_7006_1_91 H (ec27162_7006_1_1020 A D κ H c B K g))))

omit g in
theorem ec27162_7006_1_1997 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) d t :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1998 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_890 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_1999 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2001 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 653636) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 653636) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 653636) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_890 d) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 653636) ec27162_7006_1_890 (ec27162_7006_1_1989 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2002 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_2000 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2004 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_7006_1_2000 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2005 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_2000 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2006 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_2000 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2007 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_2000 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2008 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_2000 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2009 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add k l) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_2000 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2010 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_2000 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2011 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2000 A D κ H c B K S) (Nat.add k l) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_2000 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2046 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) ec27162_7006_1_740 ec27162_7006_1_991 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2000 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_7006_1_740) (Nat.mul n ec27162_7006_1_991) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2010 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_991

omit g in
theorem ec27162_7006_1_2049 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 67921920) ec27162_7006_1_326 (ec27162_7006_1_1472 B K)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_326 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec27162_7006_1_1507 B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 67921920)) (ec27162_7006_1_1987 B K)

omit g in
theorem ec27162_7006_1_2056 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 582760) ec27162_7006_1_372 (ec27162_7006_1_1735 A D κ H c B K S) ec27162_7006_1_120 ec27162_7006_1_781 :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1750 A D κ H c B K S ec27162_7006_1_120 ec27162_7006_1_740 ec27162_7006_1_781 (ec27162_7006_1_1965 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2062 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26532) ec27162_7006_1_323 (ec27162_7006_1_1869 A D κ H c B K S) ec27162_7006_1_194 (ec27162_7006_1_1847 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1876 A D κ H c B K S ec27162_7006_1_194 (ec27162_7006_1_151 H) (ec27162_7006_1_1847 A D κ H c B K S) (ec27162_7006_1_1875 A D κ H c B K S)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

variable {ι : Type}

@[reducible] noncomputable def ec73979_3284_1_1449 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → Fact (Nat.Prime p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) ↦ ec73979_3284_1_1320 g ι ec_h0 z star T p

@[reducible] noncomputable def ec73979_3284_1_1450 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_1322 g ι z star p hp F

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe dimensions

We need the logarithmic aspect ratio under control relative to the channel count,
and the dimensions polynomial (of arbitrary fixed growth rate) as functions of `T`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

@[reducible] noncomputable def ec4053_686_1_240 :
    Nat :=
  ec4053_686_1_113 ec4053_686_1_42

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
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

@[reducible] noncomputable def ec74239_1547_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1547_1_71

@[reducible] noncomputable def ec74239_1547_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_71

@[reducible] noncomputable def ec74239_1547_1_113 :
    Nat :=
  ec74239_1547_1_96 (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_126 :
    Nat :=
  ec74239_1547_1_98 (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1547_1_115

@[reducible] noncomputable def ec74239_1547_1_143 :
    Nat :=
  ec74239_1547_1_98 ec74239_1547_1_21

@[reducible] noncomputable def ec74239_1547_1_157 :
    Nat :=
  Nat.mul (nat_lit 20493) ec74239_1547_1_113

@[reducible] noncomputable def ec74239_1547_1_169 :
    Nat :=
  ec74239_1547_1_140 (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_173 :
    Nat :=
  ec74239_1547_1_96 ec74239_1547_1_21

@[reducible] noncomputable def ec74239_1547_1_181 :
    Nat :=
  ec74239_1547_1_96 ec74239_1547_1_44

@[reducible] noncomputable def ec74239_1547_1_186 :
    Nat :=
  Nat.mul (nat_lit 7) ec74239_1547_1_169

@[reducible] noncomputable def ec74239_1547_1_190 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_1547_1_169

@[reducible] noncomputable def ec74239_1547_1_192 :
    Nat :=
  ec74239_1547_1_140 ec74239_1547_1_2

@[reducible] noncomputable def ec74239_1547_1_194 :
    Nat :=
  ec74239_1547_1_98 ec74239_1547_1_44

@[reducible] noncomputable def ec74239_1547_1_207 :
    Nat :=
  ec74239_1547_1_140 ec74239_1547_1_45

@[reducible] noncomputable def ec74239_1547_1_209 :
    Nat :=
  Nat.mul (nat_lit 12800) ec74239_1547_1_194

@[reducible] noncomputable def ec74239_1547_1_215 :
    Nat :=
  Nat.mul (nat_lit 10) ec74239_1547_1_181

@[reducible] noncomputable def ec74239_1547_1_221 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2038413)) ec74239_1547_1_190

@[reducible] noncomputable def ec74239_1547_1_222 :
    Nat :=
  ec74239_1547_1_140 ec74239_1547_1_64

@[reducible] noncomputable def ec74239_1547_1_224 :
    Nat :=
  Nat.mul (nat_lit 64) ec74239_1547_1_207

@[reducible] noncomputable def ec74239_1547_1_237 :
    Nat :=
  Nat.mul (nat_lit 32) ec74239_1547_1_222

@[reducible] noncomputable def ec74239_1547_1_274 :
    Nat :=
  Nat.add ec74239_1547_1_215 ec74239_1547_1_143

@[reducible] noncomputable def ec74239_1547_1_275 :
    Nat :=
  Nat.add ec74239_1547_1_157 ec74239_1547_1_209

@[reducible] noncomputable def ec74239_1547_1_288 :
    Nat :=
  ec74239_1547_1_1 ec74239_1547_1_275

@[reducible] noncomputable def ec74239_1547_1_289 :
    Nat :=
  ec74239_1547_1_12 ec74239_1547_1_274

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


