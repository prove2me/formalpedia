-- Prove2me | Definitions.hex_7f.hex_7a.Def_OAIQ844VE040
-- name    : OAIQ844VE040
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:53:24.998482+00:00
-- url     : https://prove2.me/theorems/7f7ae618-039e-5034-a878-b44fd2775810
-- title:
--   Definitions bundle OAIQ844VE040 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 704 declarations of OpenAI's Lean: 375 definitions, 1 instance and 328 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_47`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_1632_1_59`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_39`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_41`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1084`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_198`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_456`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_474`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_513`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_527`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_530`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_531`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_541`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_556`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_557`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_561`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_585`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_594`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_597`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_646`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_649`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_680`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_681`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_682`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_688`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_80`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_86`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_865`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_87`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_89`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_92`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_95`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_114` and 335 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_GrowthComparison`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/GrowthComparison.lean), [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeCongruences.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean), [`Transcendence_Shared_PolyAction_Defs`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/PolyAction/Defs.lean), [`Vojta_Geometry_Jacobian_IntegerProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE006`, `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE014`, `OAIQ844VE015` and `OAIQ844VE016` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE071` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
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
import Mathlib.Algebra.Order.Ring.StandardPart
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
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
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_3e.hex_a4.Def_OAIQ844VE006
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_5d.hex_dd.Def_OAIQ844VE014
import Definitions.hex_1a.hex_b2.Def_OAIQ844VE015
import Definitions.hex_4b.hex_e0.Def_OAIQ844VE016

section
-- module Solutions.OAIQ844VE.EffectiveVojta_GrowthComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Growth comparisons and standard part

For a nonnegative scale `H`, `Modest H x` means `x = O(H)`, `Little H x`
means `x = o(H)`, and `Minor H x` means `x ≤ o(H)`. `Limited` and `Tiny`
specialize boundedness and infinitesimality to scale one. `Unlimited x`
requires `x` to exceed every standard natural number.

The standard part `st x` defaults to zero outside the limited elements.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ArchimedeanClass

variable {K : Type*}

variable [Field K] [LinearOrder K]

variable [IsStrictOrderedRing K]
abbrev Tiny (x : K) := Little 1 x

/-! ## Modest -/


/-! ## Limited -/


/-! ## One-sided little-o -/

/-! ## Two-sided little-o -/

/-! ## Standard part -/

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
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

@[reducible] noncomputable def ec99356_656_1_3 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) A

theorem ec99356_656_1_24 :
    ∀ (e : Int), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec99356_656_1_18 e))) (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec99356_656_1_18 e)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.cast.{0} Real Real.instNatCast (ec99356_656_1_18 e))) :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99356_656_1_18 e)

theorem ec99356_656_1_34 :
    @Eq.{1} Real ec99356_656_1_21 ec99356_656_1_21 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99356_656_1_21

@[reducible] noncomputable def ec99356_656_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec99356_656_1_21

theorem ec99356_656_1_42 :
    ∀ (e : Int), @Eq.{1} Real (ec99356_656_1_38 e) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec99356_656_1_38 e) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99356_656_1_38 e)

theorem ec99356_656_1_44 :
    ∀ (e : Int) (n : Nat) (x y : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec99356_656_1_38 e) x) y → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec99356_656_1_38 e) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) x)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) y) :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99356_656_1_38 e)

theorem ec99356_656_1_45 :
    ∀ (e : Int) (y a b c : Real), @Eq.{1} Real (ec99356_656_1_38 e) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec99356_656_1_38 e) y) c :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99356_656_1_38 e)

@[reducible] noncomputable def ec99356_656_1_54 :
    Int → Real :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (ec99356_656_1_38 e)

theorem ec99356_656_1_59 :
    ∀ (e : Int), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ec99356_656_1_11 (ec99356_656_1_18 e))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast ec99356_656_1_11) (ec99356_656_1_18 e)) :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec99356_656_1_11 (ec99356_656_1_18 e)

theorem ec99356_656_1_84 :
    ∀ (e : Int), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec99356_656_1_78 e) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec99356_656_1_78 e) :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99356_656_1_78 e)

theorem ec99356_656_1_177 :
    ∀ (e : Int), @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec99356_656_1_89 e)) (@Nat.cast.{0} Real Real.instNatCast (Int.natAbs e)) :=
  fun (e : Int) (he : @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99356_656_1_89 e) (Int.natAbs e) (@LE.le.trans.{0} Nat Nat.instPreorder (ec99356_656_1_89 e) (ec99356_656_1_47 e) (Int.natAbs e) (@Finset.pow_card_le_prod.{0, 0} Nat Nat Nat.instCommMonoid Nat.instPreorder Nat.instMulLeftMono (ec99356_656_1_0 e) (fun (p : Nat) ↦ p) ec99356_656_1_11 fun (x : Nat) (hp : @Membership.mem.{0, 0} Nat (Finset.{0} Nat) (@SetLike.instMembership.{0, 0} (Finset.{0} Nat) Nat (@Finset.instSetLike.{0} Nat)) (ec99356_656_1_0 e) x) ↦ @Nat.Prime.two_le x (@Nat.prime_of_mem_primeFactors (Int.natAbs e) x hp)) (@Nat.le_of_dvd (ec99356_656_1_47 e) (Int.natAbs e) (@Iff.mpr (@LT.lt.{0} Nat instLTNat ec99356_656_1_14 (Int.natAbs e)) (@Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Int.natAbs_pos e) he) (Nat.prod_primeFactors_dvd (Int.natAbs e))))

theorem ec99356_656_1_248 :
    ∀ (e : Int) (A : Real), Not (@LE.le.{0} Real Real.instLE (ec99356_656_1_38 e) (ec99356_656_1_99 A)) → @LT.lt.{0} Real Real.instLT (ec99356_656_1_99 A) (ec99356_656_1_38 e) :=
  fun (e : Int) (A : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec99356_656_1_38 e) (ec99356_656_1_99 A))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec99356_656_1_38 e) (ec99356_656_1_99 A) h

@[reducible] noncomputable def ec99356_1262_1_16 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) L

@[reducible] noncomputable def ec99356_1262_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec99356_1262_1_78

@[reducible] noncomputable def ec99356_1262_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec99356_1262_1_78

@[reducible] noncomputable def ec99356_1262_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) ec99356_1262_1_78

@[reducible] noncomputable def ec99356_1262_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99356_1262_1_78

@[reducible] noncomputable def ec99356_1262_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262143) ec99356_1262_1_78

@[reducible] noncomputable def ec99356_1262_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262144) ec99356_1262_1_78

@[reducible] noncomputable def ec99356_1262_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) ec99356_1262_1_78

@[reducible] noncomputable def ec99356_1262_1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99356_1262_1_78

@[reducible] noncomputable def ec99356_1262_1_279 :
    Real → Real :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99356_1262_1_192 L) ec99356_1262_1_78

theorem ec99356_1262_1_323 :
    ∀ (L : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec99356_1262_1_256 L) ec99356_1262_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99356_1262_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_1262_1_256 L))) :=
  fun (L : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec99356_1262_1_256 L) ec99356_1262_1_59 (@Eq.refl.{1} Bool Bool.true)).2.2.1

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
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

@[reducible] noncomputable def ec56481_1645_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec56481_1645_1_41

@[reducible] noncomputable def ec56481_1645_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec56481_1645_1_41

@[reducible] noncomputable def ec56481_2270_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec56481_2270_1_35

@[reducible] noncomputable def ec56481_2270_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec56481_2270_1_35

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_PolyAction_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ : Type*} {d : ℕ}

namespace Mon

instance instInhabited : Inhabited (Mon σ d) := ⟨0⟩

end Mon

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_IntegerProbes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ α : Type}

namespace Plan

variable (g : Plan σ α)

abbrev Row (T j : ℕ) := (a : α) × Mon σ (g.L T j a)

end Plan

open scoped NNReal

theorem J_le {u : ℝ} (hu : 0 ≤ u) (T : ℕ) : (J u T : ℝ) ≤ 2*u*T :=
  Nat.floor_le (by positivity)

theorem three_J_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    (3 : ℝ) * J u T ≤ T/2 := by
  linear_combination
    3 * J_le hu T + 6 * (T : ℝ) * hu' + 44/100 * (Nat.cast_nonneg (α := ℝ) T)

theorem three_J_le_nat {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    3 * J u T ≤ T := by
  exact_mod_cast (three_J_le hu hu' T).trans (half_le_self (by positivity))

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

@[reducible] noncomputable def ec96553_2064_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec96553_2064_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 100)

@[reducible] noncomputable def ec96553_2064_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec96553_2064_1_22

@[reducible] noncomputable def ec96553_2064_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_2064_1_18

@[reducible] noncomputable def ec96553_2064_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec96553_2064_1_20

@[reducible] noncomputable def ec96553_2064_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec96553_2064_1_23

@[reducible] noncomputable def ec96553_2064_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec96553_2064_1_25

@[reducible] noncomputable def ec96553_2064_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_2064_1_18

@[reducible] noncomputable def ec96553_2064_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec96553_2064_1_21

@[reducible] noncomputable def ec96553_2064_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec96553_2064_1_19

@[reducible] noncomputable def ec96553_2064_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_2064_1_21

@[reducible] noncomputable def ec96553_2064_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec96553_2064_1_54

@[reducible] noncomputable def ec96553_2064_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 851) ec96553_2064_1_54

@[reducible] noncomputable def ec96553_2064_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec96553_2064_1_54

@[reducible] noncomputable def ec96553_2064_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec96553_2064_1_54

@[reducible] noncomputable def ec96553_2064_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec96553_2064_1_54

@[reducible] noncomputable def ec96553_2064_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_2064_1_78

@[reducible] noncomputable def ec96553_2064_1_253 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

theorem ec96553_2064_1_307 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec96553_2064_1_253) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec96553_2064_1_54)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec96553_2064_1_253 ec96553_2064_1_54 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

@[reducible] noncomputable def ec96553_2064_1_311 :
    Real :=
  ec96553_2064_1_222 ec96553_2064_1_237

@[reducible] noncomputable def ec96553_2064_1_317 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_2064_1_312

@[reducible] noncomputable def ec96553_2064_1_320 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_2064_1_314

@[reducible] noncomputable def ec96553_2064_1_322 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec96553_2064_1_317

@[reducible] noncomputable def ec96553_2064_1_328 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec96553_2064_1_320

theorem ec96553_2064_1_426 :
    @LE.le.{0} Real Real.instLE ec96553_2064_1_253 ec96553_2064_1_54 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec96553_2064_1_253 ec96553_2064_1_54 ec96553_2064_1_307

theorem ec96553_2064_1_427 :
    @LE.le.{0} Real Real.instLE ec96553_2064_1_54 ec96553_2064_1_253 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec96553_2064_1_253 ec96553_2064_1_54 ec96553_2064_1_307

variable (T : ℕ)

@[reducible] noncomputable def ec96553_3747_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec96553_3747_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

theorem ec96553_3747_1_110 :
    ∀ (T : Nat), @Eq.{1} Real (ec96553_3747_1_86 T) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_3747_1_86 T) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec96553_3747_1_86 T)

@[reducible] noncomputable def ec96553_3747_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89

@[reducible] noncomputable def ec96553_3747_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_84

@[reducible] noncomputable def ec96553_3747_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_3747_1_84

@[reducible] noncomputable def ec96553_3747_1_154 :
    Nat → Real :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_3747_1_86 T)

@[reducible] noncomputable def ec96553_3747_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_3747_1_89

@[reducible] noncomputable def ec96553_3747_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_89

theorem ec96553_3747_1_188 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec96553_3747_1_132) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec96553_3747_1_132 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec96553_3747_1_132

@[reducible] noncomputable def ec96553_3747_1_193 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117

theorem ec96553_3747_1_197 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec96553_3747_1_132) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec96553_3747_1_132))) :=
  @Nat.cast_one.{0} Real ec96553_3747_1_132

theorem ec96553_3747_1_198 :
    ∀ {a : Real} {n d : Nat}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117) a n d → @Ne.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117))))) d) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117))))) :=
  @Mathlib.Meta.NormNum.IsNNRat.den_nz.{0} Real ec96553_3747_1_117

theorem ec96553_3747_1_208 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec96553_3747_1_147 (@Int.rawCast.{0} Real ec96553_3747_1_147 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec96553_3747_1_147

@[reducible] noncomputable def ec96553_3747_1_214 :
    Real :=
  ec96553_3747_1_57 ec96553_3747_1_138

theorem ec96553_3747_1_216 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec96553_3747_1_147 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec96553_3747_1_147)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec96553_3747_1_147

@[reducible] noncomputable def ec96553_3747_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec96553_3747_1_164

theorem ec96553_3747_1_223 :
    ∀ (c : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 → @LE.le.{0} Real Real.instLE ec96553_3747_1_164 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164

theorem ec96553_3747_1_225 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec96553_3747_1_147)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec96553_3747_1_147 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec96553_3747_1_147

@[reducible] noncomputable def ec96553_3747_1_226 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_3747_1_164

theorem ec96553_3747_1_229 :
    ∀ {a : Real}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117) a (nat_lit 1) (nat_lit 2) → @Eq.{1} Real a (@NNRat.rawCast.{0} Real ec96553_3747_1_117 (nat_lit 1) (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNNRat.to_raw_eq.{0} Real (nat_lit 1) (nat_lit 2) ec96553_3747_1_117

theorem ec96553_3747_1_266 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec96553_3747_1_193))) a n → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 a n (nat_lit 1) :=
  @Mathlib.Meta.NormNum.IsNat.to_isNNRat.{0} Real ec96553_3747_1_193

theorem ec96553_3747_1_270 :
    @Ne.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117))))) (nat_lit 2)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117))))) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117) (@NNRat.rawCast.{0} Real ec96553_3747_1_117 (nat_lit 1) (nat_lit 2)) (nat_lit 1) (nat_lit 2) :=
  @Mathlib.Meta.NormNum.IsNNRat.of_raw.{0} Real ec96553_3747_1_117 (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec96553_3747_1_283 :
    Nat → Real :=
  fun (T : Nat) ↦ ec96553_3747_1_231 T

@[reducible] noncomputable def ec96553_3747_1_299 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93

theorem ec96553_3747_1_302 :
    ∀ {b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec96553_3747_1_18) (ec96553_3747_1_45 (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec96553_3747_1_18) (ec96553_3747_1_45 (@Zero.toOfNat0.{0} Real Real.instZero)) b :=
  @le_of_lt.{0} Real ec96553_3747_1_18 (ec96553_3747_1_45 (@Zero.toOfNat0.{0} Real Real.instZero))

theorem ec96553_3747_1_318 :
    @CharZero.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) :=
  @FloorSemiring.instCharZero.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) Real.partialOrder ec96553_3747_1_121

theorem ec96553_3747_1_326 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec96553_3747_1_273 (@Nat.rawCast.{0} Real ec96553_3747_1_273 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec96553_3747_1_273

theorem ec96553_3747_1_332 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec96553_3747_1_273 (@Nat.rawCast.{0} Real ec96553_3747_1_273 (nat_lit 2)) (nat_lit 2) :=
  ec96553_3747_1_326 (nat_lit 2)

theorem ec96553_3747_1_338 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_341 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec96553_3747_1_273 (@Nat.rawCast.{0} Real ec96553_3747_1_273 (nat_lit 1)) (nat_lit 1) :=
  ec96553_3747_1_326 (nat_lit 1)

theorem ec96553_3747_1_370 :
    ∀ (n : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec96553_3747_1_132)))))) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec96553_3747_1_132) n) :=
  @Nat.cast_nonneg'.{0} Real ec96553_3747_1_132 Real.partialOrder ec96553_3747_1_122 Real.instZeroLEOneClass

theorem ec96553_3747_1_375 :
    @Eq.{1} Nat ec96553_3747_1_331 ec96553_3747_1_331 :=
  @rfl.{1} Nat ec96553_3747_1_331

@[reducible] noncomputable def ec96553_3747_1_376 :
    Real :=
  ec96553_3747_1_231 ec96553_3747_1_138

theorem ec96553_3747_1_385 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec96553_3747_1_328 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec96553_3747_1_328) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec96553_3747_1_17 ec96553_3747_1_328

theorem ec96553_3747_1_396 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec96553_3747_1_330 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec96553_3747_1_330) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @ec96553_3747_1_76 ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_402 :
    Real :=
  ec96553_3747_1_45 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))))

theorem ec96553_3747_1_413 :
    @Eq.{1} Real (ec96553_3747_1_2 (ec96553_3747_1_64 ec96553_3747_1_174 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))) (ec96553_3747_1_2 (ec96553_3747_1_64 ec96553_3747_1_174 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))) :=
  @Eq.refl.{1} Real (ec96553_3747_1_2 (ec96553_3747_1_64 ec96553_3747_1_174 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0))))

theorem ec96553_3747_1_414 :
    @Eq.{1} (Real → Real → Real) ec96553_3747_1_351 ec96553_3747_1_351 :=
  ec96553_3747_1_88 ec96553_3747_1_351

theorem ec96553_3747_1_416 :
    @Eq.{1} (Real → Real → Real) ec96553_3747_1_357 ec96553_3747_1_357 :=
  ec96553_3747_1_88 ec96553_3747_1_357

theorem ec96553_3747_1_422 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec96553_3747_1_357 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec96553_3747_1_9)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec96553_3747_1_9))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec96553_3747_1_9))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec96553_3747_1_9))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec96553_3747_1_9))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec96553_3747_1_9 ec96553_3747_1_357

theorem ec96553_3747_1_432 :
    ∀ (T : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec96553_3747_1_86 T) ec96553_3747_1_331) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec96553_3747_1_86 T) ec96553_3747_1_331) b) :=
  fun (T : Nat) ↦ @ec96553_3747_1_65 (ec96553_3747_1_86 T) ec96553_3747_1_331

@[reducible] noncomputable def ec96553_3747_1_456 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec96553_3747_1_147))))))

theorem ec96553_3747_1_460 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec96553_3747_1_351 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec96553_3747_1_147))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec96553_3747_1_147 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec96553_3747_1_147 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec96553_3747_1_147 (ec96553_3747_1_351 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec96553_3747_1_147 ec96553_3747_1_351

@[reducible] noncomputable def ec96553_3747_1_468 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_3747_1_431

theorem ec96553_3747_1_478 :
    ∀ {a b : Real} {na nb nc da db dc k : Nat}, @Eq.{1} (Real → Real → Real) ec96553_3747_1_357 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec96553_3747_1_193)))) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 a na da → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 b nb db → @Eq.{1} Nat (Nat.mul na nb) (Nat.mul k nc) → @Eq.{1} Nat (Nat.mul da db) (Nat.mul k dc) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 (ec96553_3747_1_357 a b) nc dc :=
  @Mathlib.Meta.NormNum.isNNRat_mul.{0} Real ec96553_3747_1_193 ec96553_3747_1_357

@[reducible] noncomputable def ec96553_3747_1_481 :
    Real → Real :=
  ec96553_3747_1_351 ec96553_3747_1_256

@[reducible] noncomputable def ec96553_3747_1_484 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec96553_3747_1_468

@[reducible] noncomputable def ec96553_3747_1_485 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_3747_1_468

@[reducible] noncomputable def ec96553_3747_1_489 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec96553_3747_1_468

theorem ec96553_3747_1_491 :
    @Eq.{1} (Real → Real) ec96553_3747_1_456 ec96553_3747_1_456 :=
  ec96553_3747_1_0 ec96553_3747_1_456

@[reducible] noncomputable def ec96553_3747_1_497 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec96553_3747_1_468

theorem ec96553_3747_1_512 :
    ∀ (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec96553_3747_1_328 ec96553_3747_1_282) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec96553_3747_1_328) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec96553_3747_1_282)) (nat_lit 0) :=
  @ec96553_3747_1_74 ec96553_3747_1_328 ec96553_3747_1_282

@[reducible] noncomputable def ec96553_3747_1_517 :
    Real → Real :=
  ec96553_3747_1_357 ec96553_3747_1_328

@[reducible] noncomputable def ec96553_3747_1_518 :
    Real → Real :=
  ec96553_3747_1_351 ec96553_3747_1_335

theorem ec96553_3747_1_534 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec96553_3747_1_328 ec96553_3747_1_328 → @Eq.{1} Prop (f ec96553_3747_1_328) (f ec96553_3747_1_328) :=
  @ec96553_3747_1_8 ec96553_3747_1_328 ec96553_3747_1_328

theorem ec96553_3747_1_539 :
    ∀ {a : Real} {a' b : Int}, @Eq.{1} (Real → Real) ec96553_3747_1_456 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec96553_3747_1_147))))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec96553_3747_1_147 a a' → @Eq.{1} Int (Int.neg a') b → @Mathlib.Meta.NormNum.IsInt.{0} Real ec96553_3747_1_147 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec96553_3747_1_147)))))) a) b :=
  @Mathlib.Meta.NormNum.isInt_neg.{0} Real ec96553_3747_1_147 ec96553_3747_1_456

@[reducible] noncomputable def ec96553_3747_1_540 :
    Real :=
  ec96553_3747_1_481 ec96553_3747_1_144

@[reducible] noncomputable def ec96553_3747_1_545 :
    Real :=
  ec96553_3747_1_456 ec96553_3747_1_256

@[reducible] noncomputable def ec96553_3747_1_552 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec96553_3747_1_117))))) ec96553_3747_1_335

theorem ec96553_3747_1_586 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec96553_3747_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec96553_3747_1_164)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec96553_3747_1_468 ec96553_3747_1_164 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

theorem ec96553_3747_1_588 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec96553_3747_1_132 ec96553_3747_1_215 (nat_lit 2) :=
  @ec96553_3747_1_188 ec96553_3747_1_215 (nat_lit 2) ec96553_3747_1_413

theorem ec96553_3747_1_590 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec96553_3747_1_147 ec96553_3747_1_335 (Int.ofNat (nat_lit 2)) :=
  @ec96553_3747_1_225 ec96553_3747_1_335 (nat_lit 2) ec96553_3747_1_332

theorem ec96553_3747_1_591 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec96553_3747_1_147 ec96553_3747_1_328 (Int.ofNat (nat_lit 1)) :=
  @ec96553_3747_1_225 ec96553_3747_1_328 (nat_lit 1) ec96553_3747_1_341

theorem ec96553_3747_1_602 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 ec96553_3747_1_328 (nat_lit 1) (nat_lit 1) :=
  @ec96553_3747_1_266 ec96553_3747_1_328 (nat_lit 1) ec96553_3747_1_341

@[reducible] noncomputable def ec96553_3747_1_603 :
    Real :=
  ec96553_3747_1_357 ec96553_3747_1_256 ec96553_3747_1_328

@[reducible] noncomputable def ec96553_3747_1_604 :
    Real :=
  ec96553_3747_1_517 ec96553_3747_1_256

@[reducible] noncomputable def ec96553_3747_1_605 :
    Real :=
  ec96553_3747_1_481 ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_631 :
    Real :=
  ec96553_3747_1_521 ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_633 :
    Real :=
  ec96553_3747_1_518 ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_638 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_3747_1_623

theorem ec96553_3747_1_647 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec96553_3747_1_335 ec96553_3747_1_328) ec96553_3747_1_335 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec96553_3747_1_335 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec96553_3747_1_328)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec96553_3747_1_335) :=
  @ec96553_3747_1_23 ec96553_3747_1_335 ec96553_3747_1_328 ec96553_3747_1_335

theorem ec96553_3747_1_652 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec96553_3747_1_328 ec96553_3747_1_328) ec96553_3747_1_328 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec96553_3747_1_328 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec96553_3747_1_328)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec96553_3747_1_328) :=
  @ec96553_3747_1_23 ec96553_3747_1_328 ec96553_3747_1_328 ec96553_3747_1_328

theorem ec96553_3747_1_662 :
    @Eq.{1} Real ec96553_3747_1_328 ec96553_3747_1_328 :=
  @Eq.symm.{1} Real ec96553_3747_1_328 ec96553_3747_1_328 (@rfl.{1} Real ec96553_3747_1_328)

theorem ec96553_3747_1_684 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117) ec96553_3747_1_603 (nat_lit 1) (nat_lit 2) → @Ne.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117))))) (nat_lit 2)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117))))) :=
  @ec96553_3747_1_198 ec96553_3747_1_603 (nat_lit 1) (nat_lit 2)

theorem ec96553_3747_1_693 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117) ec96553_3747_1_603 (nat_lit 1) (nat_lit 2) → @Eq.{1} Real ec96553_3747_1_603 (@NNRat.rawCast.{0} Real ec96553_3747_1_117 (nat_lit 1) (nat_lit 2)) :=
  @ec96553_3747_1_229 ec96553_3747_1_603

theorem ec96553_3747_1_946 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec96553_3747_1_117) (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec96553_3747_1_117))))) ec96553_3747_1_335) (nat_lit 1) (Nat.succ (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec96553_3747_1_117 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder ec96553_3747_1_121) ec96553_3747_1_335 (nat_lit 1) (nat_lit 1) (@ec96553_3747_1_266 ec96553_3747_1_335 (nat_lit 2) ec96553_3747_1_332)

theorem ec96553_3747_1_995 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 ec96553_3747_1_256 (nat_lit 1) (nat_lit 2) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 ec96553_3747_1_328 (nat_lit 1) (nat_lit 1) → @Eq.{1} Nat (Nat.mul (nat_lit 1) (nat_lit 1)) (Nat.mul (nat_lit 1) (nat_lit 1)) → @Eq.{1} Nat (Nat.mul (nat_lit 2) (nat_lit 1)) (Nat.mul (nat_lit 1) (nat_lit 2)) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 (ec96553_3747_1_357 ec96553_3747_1_256 ec96553_3747_1_328) (nat_lit 1) (nat_lit 2) :=
  @ec96553_3747_1_478 ec96553_3747_1_256 ec96553_3747_1_328 (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 2) (nat_lit 1) (nat_lit 2) (nat_lit 1) ec96553_3747_1_416

theorem ec96553_3747_1_996 :
    @Eq.{1} Real ec96553_3747_1_431 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 2)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec96553_3747_1_14 ec96553_3747_1_431 (nat_lit 2) (@ec96553_3747_1_188 ec96553_3747_1_431 (nat_lit 2) ec96553_3747_1_413)

@[reducible] noncomputable def ec96553_3747_1_1218 :
    Nat → Real :=
  fun (T : Nat) ↦ ec96553_3747_1_351 (ec96553_3747_1_844 T) ec96553_3747_1_330

theorem ec96553_3747_1_1276 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec96553_3747_1_1218 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (T : Nat) ↦ ec96553_3747_1_30 (ec96553_3747_1_1218 T)

theorem ec96553_3747_1_1326 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_468 :=
  ec96553_3747_1_223 ec96553_3747_1_468 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec96553_3747_1_468 ec96553_3747_1_164 ec96553_3747_1_586)

theorem ec96553_3747_1_1656 :
    @Eq.{1} Real (ec96553_3747_1_517 ec96553_3747_1_328) (@Nat.rawCast.{0} Real ec96553_3747_1_273 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec96553_3747_1_517 ec96553_3747_1_328) (nat_lit 1) ec96553_3747_1_273 (@ec96553_3747_1_422 ec96553_3747_1_328 ec96553_3747_1_328 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec96553_3747_1_416 ec96553_3747_1_341 ec96553_3747_1_341 (@Eq.refl.{1} Nat (nat_lit 1)))

theorem ec96553_3747_1_1658 :
    @Eq.{1} Real (ec96553_3747_1_357 ec96553_3747_1_335 ec96553_3747_1_328) (@Nat.rawCast.{0} Real ec96553_3747_1_273 (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec96553_3747_1_357 ec96553_3747_1_335 ec96553_3747_1_328) (nat_lit 2) ec96553_3747_1_273 (@ec96553_3747_1_422 ec96553_3747_1_335 ec96553_3747_1_328 (nat_lit 2) (nat_lit 1) (nat_lit 2) ec96553_3747_1_416 ec96553_3747_1_332 ec96553_3747_1_341 ec96553_3747_1_33)

theorem ec96553_3747_1_1688 :
    @Eq.{1} Real (ec96553_3747_1_456 ec96553_3747_1_328) (@Int.rawCast.{0} Real ec96553_3747_1_147 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec96553_3747_1_456 ec96553_3747_1_328) (Int.negOfNat (nat_lit 1)) ec96553_3747_1_147 (@ec96553_3747_1_539 ec96553_3747_1_328 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec96553_3747_1_491 ec96553_3747_1_591 ec96553_3747_1_90)

theorem ec96553_3747_1_1753 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec96553_3747_1_147)) (ec96553_3747_1_521 ec96553_3747_1_282) (nat_lit 0) :=
  @ec96553_3747_1_216 (ec96553_3747_1_521 ec96553_3747_1_282) (nat_lit 0) (@ec96553_3747_1_460 ec96553_3747_1_328 ec96553_3747_1_282 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec96553_3747_1_414 ec96553_3747_1_591 (ec96553_3747_1_208 (Int.negOfNat (nat_lit 1))) ec96553_3747_1_94)

theorem ec96553_3747_1_2052 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 (ec96553_3747_1_357 ec96553_3747_1_328 ec96553_3747_1_256) (nat_lit 1) (nat_lit 2) :=
  @ec96553_3747_1_478 ec96553_3747_1_328 ec96553_3747_1_256 (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 2) (nat_lit 2) (nat_lit 1) ec96553_3747_1_416 ec96553_3747_1_602 (ec96553_3747_1_270 (@ec96553_3747_1_198 ec96553_3747_1_552 (nat_lit 1) (nat_lit 2) ec96553_3747_1_946)) ec96553_3747_1_124 ec96553_3747_1_33

theorem ec96553_3747_1_2101 :
    ∀ (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE ec96553_3747_1_164 (ec96553_3747_1_86 T) :=
  fun (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @cast.{0} (@LE.le.{0} Nat instLENat ec96553_3747_1_138 T) (@LE.le.{0} Real Real.instLE ec96553_3747_1_164 (ec96553_3747_1_86 T)) (@Eq.symm.{1} Prop (@LE.le.{0} Real Real.instLE ec96553_3747_1_164 (ec96553_3747_1_86 T)) (@LE.le.{0} Nat instLENat ec96553_3747_1_138 T) (@Eq.trans.{1} Prop (@LE.le.{0} Real Real.instLE ec96553_3747_1_164 (ec96553_3747_1_86 T)) (@LE.le.{0} Real Real.instLE ec96553_3747_1_214 (ec96553_3747_1_86 T)) (@LE.le.{0} Nat instLENat ec96553_3747_1_138 T) (@congrFun'.{1, 1} Real Prop (@LE.le.{0} Real Real.instLE ec96553_3747_1_164) (@LE.le.{0} Real Real.instLE ec96553_3747_1_214) (@congrArg.{1, 1} Real (Real → Prop) ec96553_3747_1_164 ec96553_3747_1_214 (@LE.le.{0} Real Real.instLE) (@Eq.symm.{1} Real ec96553_3747_1_376 (ec96553_3747_1_73 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec96553_3747_1_132))) ec96553_3747_1_197)) (ec96553_3747_1_86 T)) (@propext (@LE.le.{0} Real ec96553_3747_1_126 ec96553_3747_1_376 (ec96553_3747_1_283 T)) (@LE.le.{0} Nat instLENat ec96553_3747_1_138 T) (@Nat.cast_le.{0} Real ec96553_3747_1_132 Real.partialOrder ec96553_3747_1_122 Real.instZeroLEOneClass ec96553_3747_1_318 ec96553_3747_1_138 T)))) hT

theorem ec96553_3747_1_2137 :
    ∀ (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_86 T) :=
  fun (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec96553_3747_1_223 (ec96553_3747_1_86 T) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec96553_3747_1_2101 T hT)

theorem ec96553_3747_1_2273 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 (ec96553_3747_1_357 ec96553_3747_1_256 ec96553_3747_1_328) (nat_lit 1) (nat_lit 2) :=
  ec96553_3747_1_995 (ec96553_3747_1_270 (@ec96553_3747_1_198 ec96553_3747_1_604 (nat_lit 1) (nat_lit 2) ec96553_3747_1_2052)) ec96553_3747_1_602 ec96553_3747_1_124 ec96553_3747_1_33

theorem ec96553_3747_1_2381 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec96553_3747_1_193 (ec96553_3747_1_357 ec96553_3747_1_256 ec96553_3747_1_328) (nat_lit 1) (nat_lit 2) :=
  ec96553_3747_1_995 (ec96553_3747_1_270 (ec96553_3747_1_684 ec96553_3747_1_2273)) ec96553_3747_1_602 ec96553_3747_1_124 ec96553_3747_1_33

theorem ec96553_3747_1_2418 :
    @Mathlib.Meta.NormNum.IsRat.{0} Real ec96553_3747_1_5 ec96553_3747_1_256 (Int.ofNat (nat_lit 1)) (nat_lit 2) :=
  @Mathlib.Meta.NormNum.IsNNRat.to_isRat.{0} Real ec96553_3747_1_5 ec96553_3747_1_256 (nat_lit 1) (nat_lit 2) (ec96553_3747_1_270 (ec96553_3747_1_684 ec96553_3747_1_2381))

theorem ec96553_3747_1_2443 :
    @Mathlib.Meta.NormNum.IsRat.{0} Real ec96553_3747_1_5 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec96553_3747_1_5)))))) ec96553_3747_1_256) (Int.negOfNat (nat_lit 1)) (nat_lit 2) :=
  @Mathlib.Meta.NormNum.isRat_neg.{0} Real ec96553_3747_1_5 ec96553_3747_1_412 ec96553_3747_1_256 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (nat_lit 2) (ec96553_3747_1_0 ec96553_3747_1_412) ec96553_3747_1_2418 ec96553_3747_1_90

theorem ec96553_3747_1_2467 :
    ∀ (T : Nat), @Eq.{1} Real (ec96553_3747_1_86 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec96553_3747_1_844 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec96553_3747_1_40 (ec96553_3747_1_844 T) (ec96553_3747_1_86 T) ec96553_3747_1_331 ec96553_3747_1_375 (@Eq.mpr.{0} (@Eq.{1} Real (ec96553_3747_1_844 T) (ec96553_3747_1_844 T)) (@Eq.{1} Real (ec96553_3747_1_844 T) (ec96553_3747_1_844 T)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec96553_3747_1_844 T) (ec96553_3747_1_844 T)) (@Eq.{1} Real (ec96553_3747_1_844 T) (ec96553_3747_1_844 T))) (ec96553_3747_1_534 (fun (_a : Real) ↦ @Eq.{1} Real (ec96553_3747_1_844 T) (ec96553_3747_1_701 T _a)) ec96553_3747_1_662)) (@Eq.refl.{1} Real (ec96553_3747_1_844 T)))

@[reducible] noncomputable def ec96553_4398_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec96553_4398_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_4398_1_38

@[reducible] noncomputable def ec96553_4398_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec96553_4398_1_38

@[reducible] noncomputable def ec96553_4398_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec96553_4398_1_37

@[reducible] noncomputable def ec96553_4398_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec96553_4398_1_33

@[reducible] noncomputable def ec96553_4398_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_4398_1_35

@[reducible] noncomputable def ec96553_4398_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_4398_1_38

@[reducible] noncomputable def ec96553_4398_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53125) ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2253) ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2317) ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1267650600228229401496703205375) ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_4398_1_83

@[reducible] noncomputable def ec96553_4398_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_4398_1_142

@[reducible] noncomputable def ec96553_4398_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_4398_1_133

@[reducible] noncomputable def ec96553_4398_1_235 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_4398_1_81 ec96553_4398_1_33

theorem ec96553_4398_1_279 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec96553_4398_1_380 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec96553_4398_1_41)))

@[reducible] noncomputable def ec96553_4398_1_401 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_4398_1_380

@[reducible] noncomputable def ec96553_4398_1_407 :
    Real :=
  ec96553_4398_1_21 ec96553_4398_1_380

@[reducible] noncomputable def ec96553_4398_1_409 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec96553_4398_1_401

@[reducible] noncomputable def ec96553_4398_1_410 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec96553_4398_1_401

@[reducible] noncomputable def ec96553_4398_1_411 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 36) ec96553_4398_1_401

@[reducible] noncomputable def ec96553_4398_1_415 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_4398_1_401

@[reducible] noncomputable def ec96553_4398_1_494 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_4398_1_145 ec96553_4398_1_409

theorem ec96553_4398_1_496 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec96553_4398_1_401) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec96553_4398_1_83)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec96553_4398_1_401 ec96553_4398_1_83 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

@[reducible] noncomputable def ec96553_4398_1_523 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_4398_1_518

@[reducible] noncomputable def ec96553_4398_1_526 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec96553_4398_1_523

theorem ec96553_4398_1_633 :
    @LE.le.{0} Real Real.instLE ec96553_4398_1_83 ec96553_4398_1_401 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec96553_4398_1_401 ec96553_4398_1_83 ec96553_4398_1_496

theorem ec96553_4398_1_634 :
    @LE.le.{0} Real Real.instLE ec96553_4398_1_401 ec96553_4398_1_83 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec96553_4398_1_401 ec96553_4398_1_83 ec96553_4398_1_496

theorem ec96553_4398_1_747 :
    @LE.le.{0} Real Real.instLE ec96553_4398_1_83 ec96553_4398_1_35 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec96553_4398_1_83 ec96553_4398_1_401 ec96553_4398_1_35 ec96553_4398_1_633 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec96553_4398_1_35 ec96553_4398_1_401 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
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

@[reducible] noncomputable def ec73979_1394_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

theorem ec73979_1394_1_65 :
    ∀ {a b : Real} [inst : Preorder.{0} Real] [@PosMulMono.{0} Real (@MulZeroClass.toMul.{0} Real ec73979_1394_1_40) (@MulZeroClass.toZero.{0} Real ec73979_1394_1_40) inst], @LE.le.{0} Real (@Preorder.toLE.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec73979_1394_1_40))) a → @LE.le.{0} Real (@Preorder.toLE.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec73979_1394_1_40))) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec73979_1394_1_40))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real ec73979_1394_1_40)) a b) :=
  @mul_nonneg.{0} Real ec73979_1394_1_40

@[reducible] noncomputable def ec73979_1394_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73979_1394_1_48

theorem ec73979_1394_1_85 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec73979_1394_1_73 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec73979_1394_1_73)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec73979_1394_1_73

theorem ec73979_1394_1_87 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec73979_1394_1_73 (@Int.rawCast.{0} Real ec73979_1394_1_73 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec73979_1394_1_73

theorem ec73979_1394_1_88 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec73979_1394_1_73)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73979_1394_1_73 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec73979_1394_1_73

theorem ec73979_1394_1_100 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_1394_1_93 (@Nat.rawCast.{0} Real ec73979_1394_1_93 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec73979_1394_1_93

theorem ec73979_1394_1_107 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_1394_1_93 (@Nat.rawCast.{0} Real ec73979_1394_1_93 (nat_lit 2)) (nat_lit 2) :=
  ec73979_1394_1_100 (nat_lit 2)

theorem ec73979_1394_1_109 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_1394_1_93 (@Nat.rawCast.{0} Real ec73979_1394_1_93 (nat_lit 8)) (nat_lit 8) :=
  ec73979_1394_1_100 (nat_lit 8)

theorem ec73979_1394_1_112 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_1394_1_93 (@Nat.rawCast.{0} Real ec73979_1394_1_93 (nat_lit 4)) (nat_lit 4) :=
  ec73979_1394_1_100 (nat_lit 4)

theorem ec73979_1394_1_114 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_1394_1_93 (@Nat.rawCast.{0} Real ec73979_1394_1_93 (nat_lit 1)) (nat_lit 1) :=
  ec73979_1394_1_100 (nat_lit 1)

theorem ec73979_1394_1_127 :
    @Eq.{1} Nat ec73979_1394_1_116 ec73979_1394_1_116 :=
  @rfl.{1} Nat ec73979_1394_1_116

theorem ec73979_1394_1_129 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_108 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73979_1394_1_108) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec73979_1394_1_33 ec73979_1394_1_108

theorem ec73979_1394_1_131 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_111 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73979_1394_1_111) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec73979_1394_1_33 ec73979_1394_1_111

theorem ec73979_1394_1_132 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_111 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_111 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec73979_1394_1_4 ec73979_1394_1_111

theorem ec73979_1394_1_133 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_115 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec73979_1394_1_115) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @ec73979_1394_1_25 ec73979_1394_1_115

theorem ec73979_1394_1_135 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_108 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_108 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec73979_1394_1_4 ec73979_1394_1_108

@[reducible] noncomputable def ec73979_1394_1_138 :
    Real :=
  @ec73979_1394_1_11 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))))

theorem ec73979_1394_1_140 :
    @Eq.{1} (Real → Real → Real) ec73979_1394_1_125 ec73979_1394_1_125 :=
  ec73979_1394_1_42 ec73979_1394_1_125

theorem ec73979_1394_1_144 :
    @Eq.{1} (Real → Real → Real) ec73979_1394_1_121 ec73979_1394_1_121 :=
  ec73979_1394_1_42 ec73979_1394_1_121

theorem ec73979_1394_1_145 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec73979_1394_1_121 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73979_1394_1_13)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_1394_1_13))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_1394_1_13))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_1394_1_13))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73979_1394_1_13))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec73979_1394_1_13 ec73979_1394_1_121

theorem ec73979_1394_1_149 :
    ∀ (T : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73979_1394_1_53 T) ec73979_1394_1_116) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73979_1394_1_53 T) ec73979_1394_1_116) b) :=
  fun (T : Nat) ↦ @ec73979_1394_1_23 (ec73979_1394_1_53 T) ec73979_1394_1_116

theorem ec73979_1394_1_153 :
    ∀ (P : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73979_1394_1_44 P) ec73979_1394_1_116) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec73979_1394_1_44 P) ec73979_1394_1_116) b) :=
  fun (P : Nat) ↦ @ec73979_1394_1_23 (ec73979_1394_1_44 P) ec73979_1394_1_116

@[reducible] noncomputable def ec73979_1394_1_160 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec73979_1394_1_73))))))

theorem ec73979_1394_1_161 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec73979_1394_1_125 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec73979_1394_1_73))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73979_1394_1_73 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73979_1394_1_73 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73979_1394_1_73 (ec73979_1394_1_125 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec73979_1394_1_73 ec73979_1394_1_125

@[reducible] noncomputable def ec73979_1394_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73979_1394_1_155

theorem ec73979_1394_1_167 :
    @Eq.{1} (Real → Real) ec73979_1394_1_160 ec73979_1394_1_160 :=
  @Eq.refl.{1} (Real → Real) ec73979_1394_1_160

theorem ec73979_1394_1_169 :
    ∀ (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_108 ec73979_1394_1_99) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec73979_1394_1_108) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec73979_1394_1_99)) (nat_lit 0) :=
  @ec73979_1394_1_30 ec73979_1394_1_108 ec73979_1394_1_99

@[reducible] noncomputable def ec73979_1394_1_171 :
    Real → Real :=
  ec73979_1394_1_121 ec73979_1394_1_111

@[reducible] noncomputable def ec73979_1394_1_172 :
    Real → Real :=
  ec73979_1394_1_125 ec73979_1394_1_119

@[reducible] noncomputable def ec73979_1394_1_173 :
    Real → Real :=
  ec73979_1394_1_121 ec73979_1394_1_108

theorem ec73979_1394_1_175 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec73979_1394_1_108 ec73979_1394_1_108 → @Eq.{1} Prop (f ec73979_1394_1_108) (f ec73979_1394_1_108) :=
  @ec73979_1394_1_16 ec73979_1394_1_108 ec73979_1394_1_108

theorem ec73979_1394_1_177 :
    ∀ {a : Real} {a' b : Int}, @Eq.{1} (Real → Real) ec73979_1394_1_160 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec73979_1394_1_73))))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73979_1394_1_73 a a' → @Eq.{1} Int (Int.neg a') b → @Mathlib.Meta.NormNum.IsInt.{0} Real ec73979_1394_1_73 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec73979_1394_1_73)))))) a) b :=
  @Mathlib.Meta.NormNum.isInt_neg.{0} Real ec73979_1394_1_73 ec73979_1394_1_160

theorem ec73979_1394_1_186 :
    ∀ {b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec73979_1394_1_121 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73979_1394_1_13)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_1394_1_13))) ec73979_1394_1_111 a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_1394_1_13))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_1394_1_13))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73979_1394_1_13))) ec73979_1394_1_111 b) c :=
  @ec73979_1394_1_145 ec73979_1394_1_111

theorem ec73979_1394_1_187 :
    ∀ {b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec73979_1394_1_121 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73979_1394_1_13)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_1394_1_13))) ec73979_1394_1_108 a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_1394_1_13))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_1394_1_13))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73979_1394_1_13))) ec73979_1394_1_108 b) c :=
  @ec73979_1394_1_145 ec73979_1394_1_108

theorem ec73979_1394_1_190 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec73979_1394_1_73 ec73979_1394_1_108 (Int.ofNat (nat_lit 1)) :=
  @ec73979_1394_1_88 ec73979_1394_1_108 (nat_lit 1) ec73979_1394_1_114

theorem ec73979_1394_1_194 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec73979_1394_1_73 ec73979_1394_1_119 (Int.ofNat (nat_lit 8)) :=
  @ec73979_1394_1_88 ec73979_1394_1_119 (nat_lit 8) ec73979_1394_1_109

@[reducible] noncomputable def ec73979_1394_1_205 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73979_1394_1_198

theorem ec73979_1394_1_209 :
    ∀ (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_108 ec73979_1394_1_108) ec73979_1394_1_108 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73979_1394_1_108) ec73979_1394_1_108) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73979_1394_1_108) :=
  @ec73979_1394_1_129 ec73979_1394_1_108 ec73979_1394_1_108

theorem ec73979_1394_1_210 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_108 ec73979_1394_1_108) ec73979_1394_1_108 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_108 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_1394_1_108)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_1394_1_108) :=
  @ec73979_1394_1_135 ec73979_1394_1_108 ec73979_1394_1_108

theorem ec73979_1394_1_214 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_119 ec73979_1394_1_108) ec73979_1394_1_119 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_119 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_1394_1_108)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_1394_1_119) :=
  @ec73979_1394_1_4 ec73979_1394_1_119 ec73979_1394_1_108 ec73979_1394_1_119

theorem ec73979_1394_1_215 :
    @Eq.{1} Real ec73979_1394_1_108 ec73979_1394_1_108 :=
  @Eq.symm.{1} Real ec73979_1394_1_108 ec73979_1394_1_108 (@rfl.{1} Real ec73979_1394_1_108)

@[reducible] noncomputable def ec73979_1394_1_276 :
    Nat → Real :=
  fun (T : Nat) ↦ ec73979_1394_1_235 T ec73979_1394_1_108

@[reducible] noncomputable def ec73979_1394_1_282 :
    Nat → Real → Prop :=
  fun (T : Nat) ↦ @Eq.{1} Real (ec73979_1394_1_276 T)

@[reducible] noncomputable def ec73979_1394_1_283 :
    Nat → Real → Prop :=
  fun (P : Nat) ↦ @Eq.{1} Real (ec73979_1394_1_271 P)

theorem ec73979_1394_1_289 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_276 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (T : Nat) ↦ ec73979_1394_1_9 (ec73979_1394_1_276 T)

theorem ec73979_1394_1_290 :
    ∀ (P : Nat) {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_271 P) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) (ec73979_1394_1_271 P)) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  fun (P : Nat) ↦ @ec73979_1394_1_33 (ec73979_1394_1_271 P)

theorem ec73979_1394_1_291 :
    ∀ (T : Nat) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_276 T) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_276 T) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_276 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (T : Nat) ↦ @ec73979_1394_1_20 (ec73979_1394_1_276 T)

theorem ec73979_1394_1_305 :
    ∀ (T : Nat) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_276 T) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_115 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_276 T) ec73979_1394_1_115) b) d :=
  fun (T : Nat) ↦ @ec73979_1394_1_26 (ec73979_1394_1_276 T) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_329 :
    Nat → Real :=
  fun (P : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_271 P) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_330 :
    Nat → Real :=
  fun (T : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_276 T) ec73979_1394_1_115

theorem ec73979_1394_1_337 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_1394_1_330 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (T : Nat) ↦ ec73979_1394_1_15 (ec73979_1394_1_330 T)

theorem ec73979_1394_1_338 :
    ∀ (P : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_1394_1_329 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (P : Nat) ↦ ec73979_1394_1_15 (ec73979_1394_1_329 P)

theorem ec73979_1394_1_343 :
    ∀ (T : Nat) {b b' c : Real}, @Eq.{1} Real (ec73979_1394_1_53 T) (ec73979_1394_1_330 T) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_330 T) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_53 T) b) c :=
  fun (T : Nat) ↦ @ec73979_1394_1_10 (ec73979_1394_1_53 T) (ec73979_1394_1_330 T)

@[reducible] noncomputable def ec73979_1394_1_366 :
    Nat → Nat → Real :=
  fun (P T : Nat) ↦ ec73979_1394_1_235 T (ec73979_1394_1_271 P)

@[reducible] noncomputable def ec73979_1394_1_394 :
    Nat → Nat → Real :=
  fun (P T : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_366 P T) ec73979_1394_1_115

theorem ec73979_1394_1_398 :
    ∀ (P : Nat) (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_108 (ec73979_1394_1_271 P)) (ec73979_1394_1_271 P) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73979_1394_1_108) (ec73979_1394_1_271 P)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) (ec73979_1394_1_271 P)) :=
  fun (P : Nat) ↦ @ec73979_1394_1_129 (ec73979_1394_1_271 P) (ec73979_1394_1_271 P)

theorem ec73979_1394_1_401 :
    ∀ (P T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_394 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_1394_1_394 P T) :=
  fun (P T : Nat) ↦ ec73979_1394_1_17 (ec73979_1394_1_394 P T)

theorem ec73979_1394_1_408 :
    @Eq.{1} Real (ec73979_1394_1_173 ec73979_1394_1_108) (@Nat.rawCast.{0} Real ec73979_1394_1_93 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73979_1394_1_173 ec73979_1394_1_108) (nat_lit 1) ec73979_1394_1_93 (@ec73979_1394_1_187 ec73979_1394_1_108 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec73979_1394_1_144 ec73979_1394_1_114 ec73979_1394_1_114 (@Eq.refl.{1} Nat (nat_lit 1)))

theorem ec73979_1394_1_411 :
    @Eq.{1} Real (ec73979_1394_1_121 ec73979_1394_1_110 ec73979_1394_1_108) (@Nat.rawCast.{0} Real ec73979_1394_1_93 (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73979_1394_1_121 ec73979_1394_1_110 ec73979_1394_1_108) (nat_lit 2) ec73979_1394_1_93 (@ec73979_1394_1_145 ec73979_1394_1_110 ec73979_1394_1_108 (nat_lit 2) (nat_lit 1) (nat_lit 2) ec73979_1394_1_144 ec73979_1394_1_107 ec73979_1394_1_114 (@Eq.refl.{1} Nat (nat_lit 2)))

theorem ec73979_1394_1_413 :
    @Eq.{1} Real (ec73979_1394_1_171 ec73979_1394_1_108) (@Nat.rawCast.{0} Real ec73979_1394_1_93 (nat_lit 4)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73979_1394_1_171 ec73979_1394_1_108) (nat_lit 4) ec73979_1394_1_93 (@ec73979_1394_1_186 ec73979_1394_1_108 (nat_lit 4) (nat_lit 1) (nat_lit 4) ec73979_1394_1_144 ec73979_1394_1_112 ec73979_1394_1_114 (@Eq.refl.{1} Nat (nat_lit 4)))

theorem ec73979_1394_1_414 :
    @Eq.{1} Real (ec73979_1394_1_121 ec73979_1394_1_119 ec73979_1394_1_108) (@Nat.rawCast.{0} Real ec73979_1394_1_93 (nat_lit 8)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73979_1394_1_121 ec73979_1394_1_119 ec73979_1394_1_108) (nat_lit 8) ec73979_1394_1_93 (@ec73979_1394_1_145 ec73979_1394_1_119 ec73979_1394_1_108 (nat_lit 8) (nat_lit 1) (nat_lit 8) ec73979_1394_1_144 ec73979_1394_1_109 ec73979_1394_1_114 ec73979_1394_1_22)

theorem ec73979_1394_1_429 :
    @Eq.{1} Real (ec73979_1394_1_160 ec73979_1394_1_108) (@Int.rawCast.{0} Real ec73979_1394_1_73 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec73979_1394_1_160 ec73979_1394_1_108) (Int.negOfNat (nat_lit 1)) ec73979_1394_1_73 (@ec73979_1394_1_177 ec73979_1394_1_108 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec73979_1394_1_167 ec73979_1394_1_190 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

theorem ec73979_1394_1_437 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec73979_1394_1_73)) (ec73979_1394_1_125 ec73979_1394_1_108 ec73979_1394_1_99) (nat_lit 0) :=
  @ec73979_1394_1_85 (ec73979_1394_1_125 ec73979_1394_1_108 ec73979_1394_1_99) (nat_lit 0) (@ec73979_1394_1_161 ec73979_1394_1_108 ec73979_1394_1_99 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec73979_1394_1_140 ec73979_1394_1_190 (ec73979_1394_1_87 (Int.negOfNat (nat_lit 1))) ec73979_1394_1_47)

theorem ec73979_1394_1_463 :
    ∀ (P : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_1394_1_108 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_1394_1_44 P) ec73979_1394_1_116) ec73979_1394_1_108)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_1394_1_44 P) ec73979_1394_1_116) ec73979_1394_1_108) :=
  fun (P : Nat) ↦ ec73979_1394_1_210 (ec73979_1394_1_44 P) ec73979_1394_1_116 ec73979_1394_1_408

theorem ec73979_1394_1_516 :
    ∀ (T : Nat), @Eq.{1} Real (ec73979_1394_1_53 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_276 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec73979_1394_1_34 (ec73979_1394_1_276 T) (ec73979_1394_1_53 T) ec73979_1394_1_116 ec73979_1394_1_127 (@Eq.mpr.{0} (ec73979_1394_1_282 T (ec73979_1394_1_276 T)) (ec73979_1394_1_282 T (ec73979_1394_1_276 T)) (@id.{0} (@Eq.{1} Prop (ec73979_1394_1_282 T (ec73979_1394_1_276 T)) (ec73979_1394_1_282 T (ec73979_1394_1_276 T))) (ec73979_1394_1_175 (fun (_a : Real) ↦ ec73979_1394_1_282 T (ec73979_1394_1_235 T _a)) ec73979_1394_1_215)) (@Eq.refl.{1} Real (ec73979_1394_1_276 T)))

theorem ec73979_1394_1_517 :
    ∀ (P : Nat), @Eq.{1} Real (ec73979_1394_1_44 P) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_1394_1_271 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (P : Nat) ↦ @ec73979_1394_1_34 (ec73979_1394_1_271 P) (ec73979_1394_1_44 P) ec73979_1394_1_116 ec73979_1394_1_127 (@Eq.mpr.{0} (ec73979_1394_1_283 P (ec73979_1394_1_271 P)) (ec73979_1394_1_283 P (ec73979_1394_1_271 P)) (@id.{0} (@Eq.{1} Prop (ec73979_1394_1_283 P (ec73979_1394_1_271 P)) (ec73979_1394_1_283 P (ec73979_1394_1_271 P))) (ec73979_1394_1_175 (fun (_a : Real) ↦ ec73979_1394_1_283 P (ec73979_1394_1_232 P _a)) ec73979_1394_1_215)) (@Eq.refl.{1} Real (ec73979_1394_1_271 P)))

variable {ι : Type}

@[reducible] noncomputable def ec73979_3284_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_81 :
    Nat → Bool :=
  Nat.ble ec73979_3284_1_77

@[reducible] noncomputable def ec73979_3284_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec73979_3284_1_46

@[reducible] noncomputable def ec73979_3284_1_84 :
    Real :=
  @ec73979_3284_1_4 (@Zero.toOfNat0.{0} Real Real.instZero)

theorem ec73979_3284_1_88 :
    ∀ {a : Real} {n d : Nat}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73979_3284_1_56) a n d → @Ne.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73979_3284_1_56))))) d) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73979_3284_1_56))))) :=
  @Mathlib.Meta.NormNum.IsNNRat.den_nz.{0} Real ec73979_3284_1_56

@[reducible] noncomputable def ec73979_3284_1_91 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real ec73979_3284_1_56

@[reducible] noncomputable def ec73979_3284_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec73979_3284_1_86

@[reducible] noncomputable def ec73979_3284_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec73979_3284_1_86

theorem ec73979_3284_1_129 :
    @Ne.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73979_3284_1_56))))) (nat_lit 2)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73979_3284_1_56))))) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73979_3284_1_56) (@NNRat.rawCast.{0} Real ec73979_3284_1_56 (nat_lit 1) (nat_lit 2)) (nat_lit 1) (nat_lit 2) :=
  @Mathlib.Meta.NormNum.IsNNRat.of_raw.{0} Real ec73979_3284_1_56 (nat_lit 1) (nat_lit 2)

theorem ec73979_3284_1_131 :
    ∀ {a : Real}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73979_3284_1_56) a (nat_lit 1) (nat_lit 2) → @Eq.{1} Real a (@NNRat.rawCast.{0} Real ec73979_3284_1_56 (nat_lit 1) (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNNRat.to_raw_eq.{0} Real (nat_lit 1) (nat_lit 2) ec73979_3284_1_56

theorem ec73979_3284_1_136 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_3284_1_101))) a n → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec73979_3284_1_101 a n (nat_lit 1) :=
  @Mathlib.Meta.NormNum.IsNat.to_isNNRat.{0} Real ec73979_3284_1_101

theorem ec73979_3284_1_140 :
    ∀ {a b : Real} [@PosMulReflectLT.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))) (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))) (@PartialOrder.toPreorder.{0} Real Real.partialOrder)], @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) a → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73979_3284_1_91))) a b) :=
  @Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos.{0} Real ec73979_3284_1_91 Real.partialOrder

theorem ec73979_3284_1_157 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_3284_1_128 (@Nat.rawCast.{0} Real ec73979_3284_1_128 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec73979_3284_1_128

theorem ec73979_3284_1_163 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_3284_1_128 (@Nat.rawCast.{0} Real ec73979_3284_1_128 (nat_lit 1)) (nat_lit 1) :=
  ec73979_3284_1_157 (nat_lit 1)

theorem ec73979_3284_1_164 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_3284_1_128 (@Nat.rawCast.{0} Real ec73979_3284_1_128 (nat_lit 2)) (nat_lit 2) :=
  ec73979_3284_1_157 (nat_lit 2)

theorem ec73979_3284_1_170 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_3284_1_128 (@Nat.rawCast.{0} Real ec73979_3284_1_128 (nat_lit 4)) (nat_lit 4) :=
  ec73979_3284_1_157 (nat_lit 4)

theorem ec73979_3284_1_182 :
    @Eq.{1} Nat ec73979_3284_1_165 ec73979_3284_1_165 :=
  @rfl.{1} Nat ec73979_3284_1_165

theorem ec73979_3284_1_188 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73979_3284_1_167) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec73979_3284_1_14 ec73979_3284_1_167

theorem ec73979_3284_1_192 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_169 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_169 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec73979_3284_1_19 ec73979_3284_1_169

theorem ec73979_3284_1_194 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec73979_3284_1_19 ec73979_3284_1_167

theorem ec73979_3284_1_195 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_168 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_168 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec73979_3284_1_19 ec73979_3284_1_168

theorem ec73979_3284_1_196 :
    ∀ (T : Nat) {a' b b' c : Real}, @Eq.{1} Real (ec73979_3284_1_160 T) a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) b) c :=
  fun (T : Nat) ↦ @ec73979_3284_1_1 (ec73979_3284_1_160 T)

theorem ec73979_3284_1_197 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_168 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec73979_3284_1_168) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec73979_3284_1_14 ec73979_3284_1_168

theorem ec73979_3284_1_199 :
    @Eq.{1} (Real → Real → Real) ec73979_3284_1_179 ec73979_3284_1_179 :=
  @Eq.refl.{1} (Real → Real → Real) ec73979_3284_1_179

theorem ec73979_3284_1_204 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec73979_3284_1_179 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73979_3284_1_5)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_3284_1_5))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_3284_1_5))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_3284_1_5))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73979_3284_1_5))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec73979_3284_1_5 ec73979_3284_1_179

@[reducible] noncomputable def ec73979_3284_1_221 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73979_3284_1_214

theorem ec73979_3284_1_222 :
    ∀ {a b : Real} {na nb nc da db dc k : Nat}, @Eq.{1} (Real → Real → Real) ec73979_3284_1_179 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec73979_3284_1_101)))) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec73979_3284_1_101 a na da → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec73979_3284_1_101 b nb db → @Eq.{1} Nat (Nat.mul na nb) (Nat.mul k nc) → @Eq.{1} Nat (Nat.mul da db) (Nat.mul k dc) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec73979_3284_1_101 (ec73979_3284_1_179 a b) nc dc :=
  @Mathlib.Meta.NormNum.isNNRat_mul.{0} Real ec73979_3284_1_101 ec73979_3284_1_179

@[reducible] noncomputable def ec73979_3284_1_228 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec73979_3284_1_221

@[reducible] noncomputable def ec73979_3284_1_232 :
    Real → Real :=
  ec73979_3284_1_179 ec73979_3284_1_167

@[reducible] noncomputable def ec73979_3284_1_236 :
    Real → Real :=
  ec73979_3284_1_179 ec73979_3284_1_168

theorem ec73979_3284_1_240 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec73979_3284_1_167 ec73979_3284_1_167 → @Eq.{1} Prop (f ec73979_3284_1_167) (f ec73979_3284_1_167) :=
  @ec73979_3284_1_7 ec73979_3284_1_167 ec73979_3284_1_167

@[reducible] noncomputable def ec73979_3284_1_245 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real ec73979_3284_1_91)))) ec73979_3284_1_169

@[reducible] noncomputable def ec73979_3284_1_264 :
    Real :=
  ec73979_3284_1_236 ec73979_3284_1_126

@[reducible] noncomputable def ec73979_3284_1_265 :
    Real :=
  ec73979_3284_1_176 ec73979_3284_1_126 ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_266 :
    Real :=
  ec73979_3284_1_232 ec73979_3284_1_126

@[reducible] noncomputable def ec73979_3284_1_281 :
    Real :=
  ec73979_3284_1_176 ec73979_3284_1_169 ec73979_3284_1_166

@[reducible] noncomputable def ec73979_3284_1_283 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73979_3284_1_274

theorem ec73979_3284_1_286 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_168 ec73979_3284_1_167) ec73979_3284_1_168 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_168 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_3284_1_168) :=
  @ec73979_3284_1_195 ec73979_3284_1_167 ec73979_3284_1_168

theorem ec73979_3284_1_288 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_169 ec73979_3284_1_167) ec73979_3284_1_169 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_169 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_3284_1_169) :=
  @ec73979_3284_1_192 ec73979_3284_1_167 ec73979_3284_1_169

theorem ec73979_3284_1_290 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 ec73979_3284_1_167) ec73979_3284_1_167 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec73979_3284_1_167) :=
  @ec73979_3284_1_194 ec73979_3284_1_167 ec73979_3284_1_167

theorem ec73979_3284_1_292 :
    @Eq.{1} Real ec73979_3284_1_167 ec73979_3284_1_167 :=
  @Eq.symm.{1} Real ec73979_3284_1_167 ec73979_3284_1_167 (@rfl.{1} Real ec73979_3284_1_167)

theorem ec73979_3284_1_303 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_3284_1_76 ec73979_3284_1_205 (nat_lit 4) :=
  @ec73979_3284_1_92 ec73979_3284_1_205 (nat_lit 4) (@Eq.refl.{1} Real (@ec73979_3284_1_15 (@ec73979_3284_1_21 ec73979_3284_1_99 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 2)))))

theorem ec73979_3284_1_306 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec73979_3284_1_76 ec73979_3284_1_214 (nat_lit 2) :=
  @ec73979_3284_1_92 ec73979_3284_1_214 (nat_lit 2) (@Eq.refl.{1} Real (@ec73979_3284_1_2 (@ec73979_3284_1_0 ec73979_3284_1_99 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))))

@[reducible] noncomputable def ec73979_3284_1_327 :
    Nat → Real :=
  fun (T : Nat) ↦ ec73979_3284_1_308 T ec73979_3284_1_167

@[reducible] noncomputable def ec73979_3284_1_332 :
    Nat → Real → Prop :=
  fun (T : Nat) ↦ @Eq.{1} Real (ec73979_3284_1_327 T)

theorem ec73979_3284_1_337 :
    ∀ (T : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_327 T) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_327 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec73979_3284_1_41 (ec73979_3284_1_327 T)

theorem ec73979_3284_1_338 :
    ∀ (T : Nat) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_327 T) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_327 T) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_327 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (T : Nat) ↦ @ec73979_3284_1_30 (ec73979_3284_1_327 T)

theorem ec73979_3284_1_339 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_327 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (T : Nat) ↦ ec73979_3284_1_22 (ec73979_3284_1_327 T)

theorem ec73979_3284_1_343 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec73979_3284_1_56) (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec73979_3284_1_56))))) ec73979_3284_1_169) (nat_lit 1) (Nat.succ (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec73979_3284_1_56 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder ec73979_3284_1_64) ec73979_3284_1_169 (nat_lit 1) (nat_lit 1) (@ec73979_3284_1_136 ec73979_3284_1_169 (nat_lit 2) ec73979_3284_1_164)

@[reducible] noncomputable def ec73979_3284_1_345 :
    Nat → Real :=
  fun (T : Nat) ↦ ec73979_3284_1_313 T ec73979_3284_1_167

theorem ec73979_3284_1_349 :
    @Eq.{1} Real ec73979_3284_1_214 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 2)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec73979_3284_1_11 ec73979_3284_1_214 (nat_lit 2) ec73979_3284_1_306

@[reducible] noncomputable def ec73979_3284_1_350 :
    Nat → Real → Prop :=
  fun (T : Nat) ↦ @Eq.{1} Real (ec73979_3284_1_345 T)

theorem ec73979_3284_1_351 :
    ∀ (T : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_345 T) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_345 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec73979_3284_1_41 (ec73979_3284_1_345 T)

theorem ec73979_3284_1_356 :
    ∀ (T : Nat) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_327 T) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_166 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_327 T) ec73979_3284_1_166) b) d :=
  fun (T : Nat) ↦ @ec73979_3284_1_35 (ec73979_3284_1_327 T) ec73979_3284_1_166

theorem ec73979_3284_1_369 :
    @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) ec73979_3284_1_214 :=
  @Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec73979_3284_1_214 (nat_lit 2) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial ec73979_3284_1_306 (@Eq.refl.{1} Bool (ec73979_3284_1_81 (nat_lit 2)))

@[reducible] noncomputable def ec73979_3284_1_375 :
    Nat → Real :=
  fun (T : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_327 T) ec73979_3284_1_166

theorem ec73979_3284_1_386 :
    ∀ (T : Nat) {b b' c : Real}, @Eq.{1} Real (ec73979_3284_1_51 T) (ec73979_3284_1_375 T) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_375 T) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_51 T) b) c :=
  fun (T : Nat) ↦ @ec73979_3284_1_1 (ec73979_3284_1_51 T) (ec73979_3284_1_375 T)

@[reducible] noncomputable def ec73979_3284_1_388 :
    Nat → Real :=
  fun (T : Nat) ↦ ec73979_3284_1_176 (ec73979_3284_1_345 T) ec73979_3284_1_166

theorem ec73979_3284_1_404 :
    @Eq.{1} Real (ec73979_3284_1_232 ec73979_3284_1_167) (@Nat.rawCast.{0} Real ec73979_3284_1_128 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73979_3284_1_232 ec73979_3284_1_167) (nat_lit 1) ec73979_3284_1_128 (@ec73979_3284_1_204 ec73979_3284_1_167 ec73979_3284_1_167 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec73979_3284_1_199 ec73979_3284_1_163 ec73979_3284_1_163 (@Eq.refl.{1} Nat (nat_lit 1)))

theorem ec73979_3284_1_405 :
    @Eq.{1} Real (ec73979_3284_1_236 ec73979_3284_1_167) (@Nat.rawCast.{0} Real ec73979_3284_1_128 (nat_lit 4)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73979_3284_1_236 ec73979_3284_1_167) (nat_lit 4) ec73979_3284_1_128 (@ec73979_3284_1_204 ec73979_3284_1_168 ec73979_3284_1_167 (nat_lit 4) (nat_lit 1) (nat_lit 4) ec73979_3284_1_199 ec73979_3284_1_170 ec73979_3284_1_163 (@Eq.refl.{1} Nat (nat_lit 4)))

theorem ec73979_3284_1_406 :
    @Eq.{1} Real (ec73979_3284_1_179 ec73979_3284_1_169 ec73979_3284_1_167) (@Nat.rawCast.{0} Real ec73979_3284_1_128 (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec73979_3284_1_179 ec73979_3284_1_169 ec73979_3284_1_167) (nat_lit 2) ec73979_3284_1_128 (@ec73979_3284_1_204 ec73979_3284_1_169 ec73979_3284_1_167 (nat_lit 2) (nat_lit 1) (nat_lit 2) ec73979_3284_1_199 ec73979_3284_1_164 ec73979_3284_1_163 ec73979_3284_1_32)

theorem ec73979_3284_1_418 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec73979_3284_1_101 (ec73979_3284_1_179 ec73979_3284_1_167 ec73979_3284_1_126) (nat_lit 1) (nat_lit 2) :=
  @ec73979_3284_1_222 ec73979_3284_1_167 ec73979_3284_1_126 (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 2) (nat_lit 2) (nat_lit 1) ec73979_3284_1_199 (@ec73979_3284_1_136 ec73979_3284_1_167 (nat_lit 1) ec73979_3284_1_163) (ec73979_3284_1_129 (@ec73979_3284_1_88 ec73979_3284_1_245 (nat_lit 1) (nat_lit 2) ec73979_3284_1_343)) (@Eq.refl.{1} Nat (Nat.mul (nat_lit 1) (nat_lit 1))) ec73979_3284_1_32

theorem ec73979_3284_1_441 :
    ∀ (T : Nat), ec73979_3284_1_332 T (ec73979_3284_1_327 T) :=
  fun (T : Nat) ↦ @Eq.mpr.{0} (ec73979_3284_1_332 T (ec73979_3284_1_327 T)) (ec73979_3284_1_332 T (ec73979_3284_1_327 T)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_332 T (ec73979_3284_1_327 T)) (ec73979_3284_1_332 T (ec73979_3284_1_327 T))) (ec73979_3284_1_240 (fun (_a : Real) ↦ ec73979_3284_1_332 T (ec73979_3284_1_308 T _a)) ec73979_3284_1_292)) (@Eq.refl.{1} Real (ec73979_3284_1_327 T))

theorem ec73979_3284_1_444 :
    ∀ (T : Nat), ec73979_3284_1_350 T (ec73979_3284_1_345 T) :=
  fun (T : Nat) ↦ @Eq.mpr.{0} (ec73979_3284_1_350 T (ec73979_3284_1_345 T)) (ec73979_3284_1_350 T (ec73979_3284_1_345 T)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_350 T (ec73979_3284_1_345 T)) (ec73979_3284_1_350 T (ec73979_3284_1_345 T))) (ec73979_3284_1_240 (fun (_a : Real) ↦ ec73979_3284_1_350 T (ec73979_3284_1_313 T _a)) ec73979_3284_1_292)) (@Eq.refl.{1} Real (ec73979_3284_1_345 T))

theorem ec73979_3284_1_445 :
    ∀ (T : Nat), @Eq.{1} Real (ec73979_3284_1_51 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_327 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec73979_3284_1_337 T (ec73979_3284_1_51 T) ec73979_3284_1_165 ec73979_3284_1_182 (ec73979_3284_1_441 T)

@[reducible] noncomputable def ec73979_3284_1_729 :
    (p : Nat) → Fact (Nat.Prime p) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_491 p (ec73979_3284_1_720 p hp)

@[reducible] noncomputable def ec73979_3284_1_741 :
    (p : Nat) → Fact (Nat.Prime p) → MonoidWithZero.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @Semiring.toMonoidWithZero.{0} (ZMod p) (ec73979_3284_1_720 p hp)

@[reducible] noncomputable def ec73979_3284_1_823 :
    (p : Nat) → Fact (Nat.Prime p) → MonoidWithZero.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_741 p hp

@[reducible] noncomputable def ec73979_3284_1_832 :
    (p : Nat) → Fact (Nat.Prime p) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_729 p hp

@[reducible] noncomputable def ec73979_3284_1_940 :
    (p : Nat) → Fact (Nat.Prime p) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_832 p hp

@[reducible] noncomputable def ec73979_3284_1_982 :
    (p : Nat) → Fact (Nat.Prime p) → MonoidWithZero.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_823 p hp

@[reducible] noncomputable def ec73979_3284_1_1068 :
    (p : Nat) → Fact (Nat.Prime p) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_940 p hp

@[reducible] noncomputable def ec73979_3284_1_1100 :
    (p : Nat) → Fact (Nat.Prime p) → MonoidWithZero.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_982 p hp

@[reducible] noncomputable def ec73979_3284_1_1206 :
    (p : Nat) → Fact (Nat.Prime p) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1068 p hp

@[reducible] noncomputable def ec73979_3284_1_1239 :
    (p : Nat) → Fact (Nat.Prime p) → MonoidWithZero.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1100 p hp

@[reducible] noncomputable def ec73979_3284_1_1329 :
    (p : Nat) → Fact (Nat.Prime p) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1206 p hp

@[reducible] noncomputable def ec73979_3284_1_1375 :
    (p : Nat) → Fact (Nat.Prime p) → MonoidWithZero.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1239 p hp

@[reducible] noncomputable def ec73979_3284_1_1463 :
    (p : Nat) → Fact (Nat.Prime p) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1329 p hp

@[reducible] noncomputable def ec73979_3284_1_1467 :
    (p : Nat) → Fact (Nat.Prime p) → MonoidWithZero.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1375 p hp

@[reducible] noncomputable def ec73979_3284_1_1591 :
    (p : Nat) → Fact (Nat.Prime p) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1463 p hp

@[reducible] noncomputable def ec73979_3284_1_1632 :
    (p : Nat) → Fact (Nat.Prime p) → MonoidWithZero.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1467 p hp

@[reducible] noncomputable def ec73979_3284_1_1713 :
    (p : Nat) → Fact (Nat.Prime p) → MonoidWithZero.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1632 p hp

@[reducible] noncomputable def ec73979_3284_1_1719 :
    (p : Nat) → Fact (Nat.Prime p) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1591 p hp

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable (T : ℕ)

@[reducible] noncomputable def ec24948_3334_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec24948_3334_1_143 :
    Real :=
  ec24948_3334_1_6 (@Zero.toOfNat0.{0} Real Real.instZero)

theorem ec24948_3334_1_160 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec24948_3334_1_123) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_3334_1_123 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec24948_3334_1_123

theorem ec24948_3334_1_176 :
    ∀ {a : Real} {n d : Nat}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) a n d → @Ne.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99))))) d) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99))))) :=
  @Mathlib.Meta.NormNum.IsNNRat.den_nz.{0} Real ec24948_3334_1_99

theorem ec24948_3334_1_195 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec24948_3334_1_153)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec24948_3334_1_153

@[reducible] noncomputable def ec24948_3334_1_198 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec24948_3334_1_138

theorem ec24948_3334_1_202 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec24948_3334_1_153)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec24948_3334_1_153

@[reducible] noncomputable def ec24948_3334_1_207 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec24948_3334_1_138

theorem ec24948_3334_1_215 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 (@Int.rawCast.{0} Real ec24948_3334_1_153 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec24948_3334_1_153

theorem ec24948_3334_1_230 :
    @Ne.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99))))) (nat_lit 2)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99))))) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) (@NNRat.rawCast.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)) (nat_lit 1) (nat_lit 2) :=
  @Mathlib.Meta.NormNum.IsNNRat.of_raw.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)

theorem ec24948_3334_1_254 :
    ∀ {a : Real}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) a (nat_lit 1) (nat_lit 2) → @Eq.{1} Real a (@NNRat.rawCast.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNNRat.to_raw_eq.{0} Real (nat_lit 1) (nat_lit 2) ec24948_3334_1_99

theorem ec24948_3334_1_269 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_3334_1_164))) a n → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 a n (nat_lit 1) :=
  @Mathlib.Meta.NormNum.IsNat.to_isNNRat.{0} Real ec24948_3334_1_164

theorem ec24948_3334_1_285 :
    ∀ {b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) ec24948_3334_1_143 b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec24948_3334_1_143 b :=
  @LT.lt.le.{0} Real Real.instPreorder ec24948_3334_1_143

theorem ec24948_3334_1_287 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 (@Int.rawCast.{0} Real ec24948_3334_1_153 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec24948_3334_1_215 (Int.negOfNat (nat_lit 1))

theorem ec24948_3334_1_329 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_3334_1_282 (@Nat.rawCast.{0} Real ec24948_3334_1_282 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec24948_3334_1_282

theorem ec24948_3334_1_362 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_3334_1_282 (@Nat.rawCast.{0} Real ec24948_3334_1_282 (nat_lit 3)) (nat_lit 3) :=
  ec24948_3334_1_329 (nat_lit 3)

theorem ec24948_3334_1_363 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_3334_1_283 (@Nat.rawCast.{0} Real ec24948_3334_1_283 (nat_lit 1)) (nat_lit 1) :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec24948_3334_1_283 (nat_lit 1)

theorem ec24948_3334_1_364 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_3334_1_282 (@Nat.rawCast.{0} Real ec24948_3334_1_282 (nat_lit 2)) (nat_lit 2) :=
  ec24948_3334_1_329 (nat_lit 2)

theorem ec24948_3334_1_372 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_3334_1_282 (@Nat.rawCast.{0} Real ec24948_3334_1_282 (nat_lit 1)) (nat_lit 1) :=
  ec24948_3334_1_329 (nat_lit 1)

theorem ec24948_3334_1_419 :
    @Eq.{1} Nat ec24948_3334_1_366 ec24948_3334_1_366 :=
  @rfl.{1} Nat ec24948_3334_1_366

theorem ec24948_3334_1_426 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_369 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec24948_3334_1_369) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec24948_3334_1_26 ec24948_3334_1_369

theorem ec24948_3334_1_427 :
    ∀ {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_374 b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_374 b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_374 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @ec24948_3334_1_51 ec24948_3334_1_374

theorem ec24948_3334_1_437 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_360 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec24948_3334_1_360) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @ec24948_3334_1_60 ec24948_3334_1_360

theorem ec24948_3334_1_441 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_369 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_369 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec24948_3334_1_32 ec24948_3334_1_369

theorem ec24948_3334_1_446 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_374 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_374 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec24948_3334_1_32 ec24948_3334_1_374

theorem ec24948_3334_1_449 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec24948_3334_1_360) ec24948_3334_1_360 :=
  ec24948_3334_1_53 ec24948_3334_1_360

theorem ec24948_3334_1_450 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_374 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec24948_3334_1_37 ec24948_3334_1_374

theorem ec24948_3334_1_453 :
    ∀ (A : Real) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) A ec24948_3334_1_366) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) A ec24948_3334_1_366) b) :=
  fun (A : Real) ↦ @ec24948_3334_1_59 A ec24948_3334_1_366

theorem ec24948_3334_1_454 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@Ring.toSemiring.{0} Real ec24948_3334_1_5) ec24948_3334_1_223 (nat_lit 1) (nat_lit 2) → @Mathlib.Meta.NormNum.IsRat.{0} Real ec24948_3334_1_5 ec24948_3334_1_223 (Int.ofNat (nat_lit 1)) (nat_lit 2) :=
  @Mathlib.Meta.NormNum.IsNNRat.to_isRat.{0} Real ec24948_3334_1_5 ec24948_3334_1_223 (nat_lit 1) (nat_lit 2)

theorem ec24948_3334_1_455 :
    ∀ {a : Real} {n d : Nat}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) a (Nat.succ n) d → @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec24948_3334_1_99))))) a) d (Nat.succ n) :=
  @Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec24948_3334_1_99 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder ec24948_3334_1_101)

@[reducible] noncomputable def ec24948_3334_1_456 :
    Real :=
  ec24948_3334_1_6 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))))

theorem ec24948_3334_1_466 :
    @LE.le.{0} Real (@Preorder.toLE.{0} Real ec24948_3334_1_28) ec24948_3334_1_360 ec24948_3334_1_360 :=
  @le_refl.{0} Real ec24948_3334_1_28 ec24948_3334_1_360

theorem ec24948_3334_1_468 :
    @Eq.{1} (Real → Real → Real) ec24948_3334_1_411 ec24948_3334_1_411 :=
  ec24948_3334_1_97 ec24948_3334_1_411

@[reducible] noncomputable def ec24948_3334_1_474 :
    Real → Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real ec24948_3334_1_189))))

theorem ec24948_3334_1_480 :
    @Eq.{1} (Real → Real → Real) ec24948_3334_1_382 ec24948_3334_1_382 :=
  ec24948_3334_1_97 ec24948_3334_1_382

theorem ec24948_3334_1_489 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec24948_3334_1_382 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_3334_1_9)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_3334_1_9))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_3334_1_9))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_3334_1_9))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_3334_1_9))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec24948_3334_1_9 ec24948_3334_1_382

theorem ec24948_3334_1_505 :
    ∀ (T : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec24948_3334_1_82 T) ec24948_3334_1_366) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec24948_3334_1_82 T) ec24948_3334_1_366) b) :=
  fun (T : Nat) ↦ @ec24948_3334_1_59 (ec24948_3334_1_82 T) ec24948_3334_1_366

@[reducible] noncomputable def ec24948_3334_1_513 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec24948_3334_1_153))))))

theorem ec24948_3334_1_522 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec24948_3334_1_411 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec24948_3334_1_153))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 (ec24948_3334_1_411 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec24948_3334_1_153 ec24948_3334_1_411

@[reducible] noncomputable def ec24948_3334_1_527 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec24948_3334_1_502

@[reducible] noncomputable def ec24948_3334_1_530 :
    Real → Real :=
  ec24948_3334_1_382 ec24948_3334_1_223

@[reducible] noncomputable def ec24948_3334_1_531 :
    Real → Real :=
  ec24948_3334_1_411 ec24948_3334_1_223

theorem ec24948_3334_1_533 :
    ∀ {a b : Real} {na nb nc da db dc k : Nat}, @Eq.{1} (Real → Real → Real) ec24948_3334_1_382 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_3334_1_164)))) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 a na da → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 b nb db → @Eq.{1} Nat (Nat.mul na nb) (Nat.mul k nc) → @Eq.{1} Nat (Nat.mul da db) (Nat.mul k dc) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 (ec24948_3334_1_382 a b) nc dc :=
  @Mathlib.Meta.NormNum.isNNRat_mul.{0} Real ec24948_3334_1_164 ec24948_3334_1_382

@[reducible] noncomputable def ec24948_3334_1_541 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 35) ec24948_3334_1_527

theorem ec24948_3334_1_542 :
    @Eq.{1} (Real → Real) ec24948_3334_1_513 ec24948_3334_1_513 :=
  ec24948_3334_1_75 ec24948_3334_1_513

theorem ec24948_3334_1_550 :
    ∀ (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_369 ec24948_3334_1_295) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec24948_3334_1_369) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec24948_3334_1_295)) (nat_lit 0) :=
  @ec24948_3334_1_69 ec24948_3334_1_369 ec24948_3334_1_295

@[reducible] noncomputable def ec24948_3334_1_556 :
    Real → Real :=
  ec24948_3334_1_382 ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_557 :
    Real → Real :=
  ec24948_3334_1_382 ec24948_3334_1_374

theorem ec24948_3334_1_559 :
    ∀ (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_370 ec24948_3334_1_295) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec24948_3334_1_370) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec24948_3334_1_295)) (nat_lit 0) :=
  @ec24948_3334_1_69 ec24948_3334_1_370 ec24948_3334_1_295

@[reducible] noncomputable def ec24948_3334_1_561 :
    Real → Real :=
  ec24948_3334_1_411 ec24948_3334_1_359

theorem ec24948_3334_1_574 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec24948_3334_1_369 ec24948_3334_1_369 → @Eq.{1} Prop (f ec24948_3334_1_369) (f ec24948_3334_1_369) :=
  @ec24948_3334_1_11 ec24948_3334_1_369 ec24948_3334_1_369

theorem ec24948_3334_1_584 :
    ∀ {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_374 b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_360 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_374 ec24948_3334_1_360) b) d :=
  @ec24948_3334_1_41 ec24948_3334_1_374 ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_585 :
    Real :=
  ec24948_3334_1_531 ec24948_3334_1_139

theorem ec24948_3334_1_586 :
    ∀ {a : Real} {a' b : Int}, @Eq.{1} (Real → Real) ec24948_3334_1_513 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec24948_3334_1_153))))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 a a' → @Eq.{1} Int (Int.neg a') b → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec24948_3334_1_153)))))) a) b :=
  @Mathlib.Meta.NormNum.isInt_neg.{0} Real ec24948_3334_1_153 ec24948_3334_1_513

@[reducible] noncomputable def ec24948_3334_1_594 :
    Real :=
  ec24948_3334_1_513 ec24948_3334_1_223

@[reducible] noncomputable def ec24948_3334_1_597 :
    Real :=
  ec24948_3334_1_474 ec24948_3334_1_374

theorem ec24948_3334_1_609 :
    ∀ {b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec24948_3334_1_382 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_3334_1_9)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_3334_1_9))) ec24948_3334_1_369 a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_3334_1_9))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_3334_1_9))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_3334_1_9))) ec24948_3334_1_369 b) c :=
  @ec24948_3334_1_489 ec24948_3334_1_369

theorem ec24948_3334_1_615 :
    @Eq.{1} Real ec24948_3334_1_138 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec24948_3334_1_20 ec24948_3334_1_138 (nat_lit 1) (@ec24948_3334_1_160 ec24948_3334_1_138 (nat_lit 1) (@Nat.cast_one.{0} Real ec24948_3334_1_123))

theorem ec24948_3334_1_626 :
    ∀ {b : Real} {na nb nc da db dc k : Nat}, @Eq.{1} (Real → Real → Real) ec24948_3334_1_382 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_3334_1_164)))) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 ec24948_3334_1_223 na da → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 b nb db → @Eq.{1} Nat (Nat.mul na nb) (Nat.mul k nc) → @Eq.{1} Nat (Nat.mul da db) (Nat.mul k dc) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 (ec24948_3334_1_382 ec24948_3334_1_223 b) nc dc :=
  @ec24948_3334_1_533 ec24948_3334_1_223

theorem ec24948_3334_1_630 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 ec24948_3334_1_359 (Int.ofNat (nat_lit 3)) :=
  @ec24948_3334_1_202 ec24948_3334_1_359 (nat_lit 3) ec24948_3334_1_362

theorem ec24948_3334_1_636 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 ec24948_3334_1_369 (Int.ofNat (nat_lit 1)) :=
  @ec24948_3334_1_202 ec24948_3334_1_369 (nat_lit 1) ec24948_3334_1_372

theorem ec24948_3334_1_641 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_3334_1_153 ec24948_3334_1_374 (Int.ofNat (nat_lit 2)) :=
  @ec24948_3334_1_202 ec24948_3334_1_374 (nat_lit 2) ec24948_3334_1_364

theorem ec24948_3334_1_645 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 ec24948_3334_1_369 (nat_lit 1) (nat_lit 1) :=
  @ec24948_3334_1_269 ec24948_3334_1_369 (nat_lit 1) ec24948_3334_1_372

@[reducible] noncomputable def ec24948_3334_1_646 :
    Real :=
  ec24948_3334_1_556 ec24948_3334_1_223

@[reducible] noncomputable def ec24948_3334_1_649 :
    Real :=
  ec24948_3334_1_530 ec24948_3334_1_369

theorem ec24948_3334_1_650 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 ec24948_3334_1_374 (nat_lit 2) (nat_lit 1) :=
  @ec24948_3334_1_269 ec24948_3334_1_374 (nat_lit 2) ec24948_3334_1_364

@[reducible] noncomputable def ec24948_3334_1_680 :
    Real :=
  ec24948_3334_1_561 ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_681 :
    Real :=
  ec24948_3334_1_551 ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_682 :
    Real :=
  ec24948_3334_1_554 ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_688 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec24948_3334_1_668

theorem ec24948_3334_1_690 :
    ∀ (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_369 ec24948_3334_1_369) ec24948_3334_1_369 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec24948_3334_1_369) ec24948_3334_1_369) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec24948_3334_1_369) :=
  @ec24948_3334_1_426 ec24948_3334_1_369 ec24948_3334_1_369

theorem ec24948_3334_1_695 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_369 ec24948_3334_1_369) ec24948_3334_1_369 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_369 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_3334_1_369)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_3334_1_369) :=
  @ec24948_3334_1_441 ec24948_3334_1_369 ec24948_3334_1_369

theorem ec24948_3334_1_696 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_374 ec24948_3334_1_369) ec24948_3334_1_374 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_374 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_3334_1_369)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_3334_1_374) :=
  @ec24948_3334_1_446 ec24948_3334_1_369 ec24948_3334_1_374

theorem ec24948_3334_1_712 :
    @Eq.{1} Real ec24948_3334_1_369 ec24948_3334_1_369 :=
  @Eq.symm.{1} Real ec24948_3334_1_369 ec24948_3334_1_369 (@rfl.{1} Real ec24948_3334_1_369)

theorem ec24948_3334_1_737 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) ec24948_3334_1_646 (nat_lit 1) (nat_lit 2) → @Ne.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99))))) (nat_lit 2)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99))))) :=
  @ec24948_3334_1_176 ec24948_3334_1_646 (nat_lit 1) (nat_lit 2)

theorem ec24948_3334_1_740 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) ec24948_3334_1_649 (nat_lit 1) (nat_lit 2) → @Ne.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99))))) (nat_lit 2)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99))))) :=
  @ec24948_3334_1_176 ec24948_3334_1_649 (nat_lit 1) (nat_lit 2)

theorem ec24948_3334_1_750 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_3334_1_123 ec24948_3334_1_502 (nat_lit 2) :=
  @ec24948_3334_1_160 ec24948_3334_1_502 (nat_lit 2) (@Eq.refl.{1} Real (ec24948_3334_1_3 (ec24948_3334_1_39 ec24948_3334_1_182 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))))

theorem ec24948_3334_1_794 :
    @Eq.{1} Real ec24948_3334_1_456 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec24948_3334_1_456 (@ec24948_3334_1_160 ec24948_3334_1_456 (nat_lit 0) (@Nat.cast_zero.{0} Real ec24948_3334_1_123))

theorem ec24948_3334_1_864 :
    ∀ (A : Real) {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_824 A) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) (ec24948_3334_1_824 A)) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  fun (A : Real) ↦ @ec24948_3334_1_26 (ec24948_3334_1_824 A)

@[reducible] noncomputable def ec24948_3334_1_865 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_3334_1_759 T ec24948_3334_1_369

theorem ec24948_3334_1_867 :
    ∀ (A : Real) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_824 A) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_824 A) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_824 A) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (A : Real) ↦ @ec24948_3334_1_51 (ec24948_3334_1_824 A)

theorem ec24948_3334_1_871 :
    ∀ (A : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_824 A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (A : Real) ↦ ec24948_3334_1_37 (ec24948_3334_1_824 A)

theorem ec24948_3334_1_878 :
    ∀ (A : Real) {a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_824 A) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_824 A) a₂) b) d :=
  fun (A : Real) ↦ @ec24948_3334_1_41 (ec24948_3334_1_824 A)

theorem ec24948_3334_1_896 :
    ∀ {b b' c : Real}, @Eq.{1} Real ec24948_3334_1_502 ec24948_3334_1_681 → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_681 b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_502 b) c :=
  @ec24948_3334_1_38 ec24948_3334_1_502 ec24948_3334_1_681

theorem ec24948_3334_1_911 :
    ∀ (T : Nat) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_865 T) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_865 T) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_865 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (T : Nat) ↦ @ec24948_3334_1_51 (ec24948_3334_1_865 T)

theorem ec24948_3334_1_913 :
    ∀ (T : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec24948_3334_1_865 T) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_865 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec24948_3334_1_61 (ec24948_3334_1_865 T)

theorem ec24948_3334_1_935 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec24948_3334_1_99))))) ec24948_3334_1_374) (nat_lit 1) (Nat.succ (nat_lit 1)) :=
  @ec24948_3334_1_455 ec24948_3334_1_374 (nat_lit 1) (nat_lit 1) ec24948_3334_1_650

theorem ec24948_3334_1_962 :
    @Eq.{1} Real ec24948_3334_1_502 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 2)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec24948_3334_1_20 ec24948_3334_1_502 (nat_lit 2) ec24948_3334_1_750

theorem ec24948_3334_1_963 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 ec24948_3334_1_223 (nat_lit 1) (nat_lit 2) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 ec24948_3334_1_369 (nat_lit 1) (nat_lit 1) → @Eq.{1} Nat (Nat.mul (nat_lit 1) (nat_lit 1)) (Nat.mul (nat_lit 1) (nat_lit 1)) → @Eq.{1} Nat (Nat.mul (nat_lit 2) (nat_lit 1)) (Nat.mul (nat_lit 1) (nat_lit 2)) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 (ec24948_3334_1_382 ec24948_3334_1_223 ec24948_3334_1_369) (nat_lit 1) (nat_lit 2) :=
  @ec24948_3334_1_626 ec24948_3334_1_369 (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 2) (nat_lit 1) (nat_lit 2) (nat_lit 1) ec24948_3334_1_480

theorem ec24948_3334_1_1013 :
    ∀ (T : Nat) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_865 T) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_360 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_865 T) ec24948_3334_1_360) b) d :=
  fun (T : Nat) ↦ @ec24948_3334_1_41 (ec24948_3334_1_865 T) ec24948_3334_1_360

@[reducible] noncomputable def ec24948_3334_1_1084 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_3334_1_411 (ec24948_3334_1_865 T) ec24948_3334_1_360

theorem ec24948_3334_1_1101 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_3334_1_1084 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (T : Nat) ↦ ec24948_3334_1_47 (ec24948_3334_1_1084 T)

@[reducible] noncomputable def ec24948_3334_1_1172 :
    Real :=
  ec24948_3334_1_411 ec24948_3334_1_1021 ec24948_3334_1_360

theorem ec24948_3334_1_1196 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 ec24948_3334_1_223 (nat_lit 1) (nat_lit 2) → @Eq.{1} Nat (Nat.mul (nat_lit 1) (nat_lit 1)) (Nat.mul (nat_lit 1) (nat_lit 1)) → @Eq.{1} Nat (Nat.mul (nat_lit 1) (nat_lit 2)) (Nat.mul (nat_lit 1) (nat_lit 2)) → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 (ec24948_3334_1_382 ec24948_3334_1_369 ec24948_3334_1_223) (nat_lit 1) (nat_lit 2) :=
  @ec24948_3334_1_533 ec24948_3334_1_369 ec24948_3334_1_223 (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 1) (nat_lit 2) (nat_lit 2) (nat_lit 1) ec24948_3334_1_480 ec24948_3334_1_645

theorem ec24948_3334_1_1197 :
    ∀ (T : Nat) (A : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1182 T A) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (T : Nat) (A : Real) ↦ ec24948_3334_1_37 (ec24948_3334_1_1182 T A)

theorem ec24948_3334_1_1198 :
    ∀ (T : Nat) (A : Real) {a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1182 T A) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1182 T A) a₂) b) d :=
  fun (T : Nat) (A : Real) ↦ @ec24948_3334_1_41 (ec24948_3334_1_1182 T A)

theorem ec24948_3334_1_1199 :
    ∀ (T : Nat) (A : Real) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1182 T A) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1182 T A) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_1182 T A) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (T : Nat) (A : Real) ↦ @ec24948_3334_1_51 (ec24948_3334_1_1182 T A)

@[reducible] noncomputable def ec24948_3334_1_1298 :
    Nat → Real → Real :=
  fun (T : Nat) (A : Real) ↦ ec24948_3334_1_1246 T A ec24948_3334_1_360

theorem ec24948_3334_1_1355 :
    @Eq.{1} Real (ec24948_3334_1_556 ec24948_3334_1_369) (@Nat.rawCast.{0} Real ec24948_3334_1_282 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_3334_1_556 ec24948_3334_1_369) (nat_lit 1) ec24948_3334_1_282 (@ec24948_3334_1_609 ec24948_3334_1_369 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec24948_3334_1_480 ec24948_3334_1_372 ec24948_3334_1_372 ec24948_3334_1_78)

theorem ec24948_3334_1_1360 :
    @Eq.{1} Real (ec24948_3334_1_557 ec24948_3334_1_369) (@Nat.rawCast.{0} Real ec24948_3334_1_282 (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_3334_1_557 ec24948_3334_1_369) (nat_lit 2) ec24948_3334_1_282 (@ec24948_3334_1_489 ec24948_3334_1_374 ec24948_3334_1_369 (nat_lit 2) (nat_lit 1) (nat_lit 2) ec24948_3334_1_480 ec24948_3334_1_364 ec24948_3334_1_372 ec24948_3334_1_56)

theorem ec24948_3334_1_1392 :
    @Eq.{1} Real (ec24948_3334_1_551 ec24948_3334_1_369) (@Nat.rawCast.{0} Real ec24948_3334_1_282 (nat_lit 3)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_3334_1_551 ec24948_3334_1_369) (nat_lit 3) ec24948_3334_1_282 (@Mathlib.Meta.NormNum.isNat_add.{0} Real ec24948_3334_1_282 ec24948_3334_1_411 ec24948_3334_1_374 ec24948_3334_1_369 (nat_lit 2) (nat_lit 1) (nat_lit 3) ec24948_3334_1_468 ec24948_3334_1_364 ec24948_3334_1_372 ec24948_3334_1_62)

theorem ec24948_3334_1_1410 :
    @Eq.{1} Real (ec24948_3334_1_513 ec24948_3334_1_369) (@Int.rawCast.{0} Real ec24948_3334_1_153 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec24948_3334_1_513 ec24948_3334_1_369) (Int.negOfNat (nat_lit 1)) ec24948_3334_1_153 (@ec24948_3334_1_586 ec24948_3334_1_369 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec24948_3334_1_542 ec24948_3334_1_636 ec24948_3334_1_88)

theorem ec24948_3334_1_1455 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec24948_3334_1_153)) (ec24948_3334_1_411 ec24948_3334_1_370 ec24948_3334_1_295) (nat_lit 0) :=
  @ec24948_3334_1_195 (ec24948_3334_1_411 ec24948_3334_1_370 ec24948_3334_1_295) (nat_lit 0) (@ec24948_3334_1_522 ec24948_3334_1_370 ec24948_3334_1_295 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec24948_3334_1_468 (@ec24948_3334_1_202 ec24948_3334_1_370 (nat_lit 1) ec24948_3334_1_363) ec24948_3334_1_287 ec24948_3334_1_98)

theorem ec24948_3334_1_1458 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec24948_3334_1_153)) (ec24948_3334_1_554 ec24948_3334_1_295) (nat_lit 0) :=
  @ec24948_3334_1_195 (ec24948_3334_1_554 ec24948_3334_1_295) (nat_lit 0) (@ec24948_3334_1_522 ec24948_3334_1_369 ec24948_3334_1_295 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec24948_3334_1_468 ec24948_3334_1_636 ec24948_3334_1_287 ec24948_3334_1_98)

theorem ec24948_3334_1_1574 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 (ec24948_3334_1_382 ec24948_3334_1_369 ec24948_3334_1_223) (nat_lit 1) (nat_lit 2) :=
  ec24948_3334_1_1196 (ec24948_3334_1_230 (@ec24948_3334_1_176 ec24948_3334_1_597 (nat_lit 1) (nat_lit 2) ec24948_3334_1_935)) ec24948_3334_1_135 ec24948_3334_1_56

theorem ec24948_3334_1_1628 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) (@NNRat.rawCast.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)) (nat_lit 1) (nat_lit 2) :=
  ec24948_3334_1_230 (ec24948_3334_1_737 ec24948_3334_1_1574)

theorem ec24948_3334_1_1688 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 (ec24948_3334_1_382 ec24948_3334_1_223 ec24948_3334_1_369) (nat_lit 1) (nat_lit 2) :=
  ec24948_3334_1_963 ec24948_3334_1_1628 ec24948_3334_1_645 ec24948_3334_1_135 ec24948_3334_1_56

theorem ec24948_3334_1_1712 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) (@NNRat.rawCast.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)) (nat_lit 1) (nat_lit 2) :=
  ec24948_3334_1_230 (ec24948_3334_1_740 ec24948_3334_1_1688)

theorem ec24948_3334_1_1735 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 (ec24948_3334_1_382 ec24948_3334_1_223 ec24948_3334_1_369) (nat_lit 1) (nat_lit 2) :=
  ec24948_3334_1_963 ec24948_3334_1_1712 ec24948_3334_1_645 ec24948_3334_1_135 ec24948_3334_1_56

theorem ec24948_3334_1_1752 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99) (@NNRat.rawCast.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)) (nat_lit 1) (nat_lit 2) :=
  ec24948_3334_1_230 (ec24948_3334_1_740 ec24948_3334_1_1735)

theorem ec24948_3334_1_1765 :
    @Mathlib.Meta.NormNum.IsRat.{0} Real ec24948_3334_1_5 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec24948_3334_1_5)))))) ec24948_3334_1_223) (Int.negOfNat (nat_lit 1)) (nat_lit 2) :=
  @Mathlib.Meta.NormNum.isRat_neg.{0} Real ec24948_3334_1_5 ec24948_3334_1_470 ec24948_3334_1_223 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (nat_lit 2) (ec24948_3334_1_75 ec24948_3334_1_470) (ec24948_3334_1_454 ec24948_3334_1_1752) ec24948_3334_1_88

theorem ec24948_3334_1_1770 :
    ∀ (T : Nat), @Eq.{1} Real (ec24948_3334_1_865 T) (ec24948_3334_1_865 T) :=
  fun (T : Nat) ↦ @Eq.mpr.{0} (@Eq.{1} Real (ec24948_3334_1_865 T) (ec24948_3334_1_865 T)) (@Eq.{1} Real (ec24948_3334_1_865 T) (ec24948_3334_1_865 T)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_3334_1_865 T) (ec24948_3334_1_865 T)) (@Eq.{1} Real (ec24948_3334_1_865 T) (ec24948_3334_1_865 T))) (ec24948_3334_1_574 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_3334_1_865 T) (ec24948_3334_1_759 T _a)) ec24948_3334_1_712)) (@Eq.refl.{1} Real (ec24948_3334_1_865 T))

theorem ec24948_3334_1_1771 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 (ec24948_3334_1_382 ec24948_3334_1_223 ec24948_3334_1_369) (nat_lit 1) (nat_lit 2) :=
  ec24948_3334_1_963 ec24948_3334_1_1752 ec24948_3334_1_645 ec24948_3334_1_135 ec24948_3334_1_56

theorem ec24948_3334_1_1788 :
    ∀ (T : Nat), @Eq.{1} Real (ec24948_3334_1_82 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_865 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec24948_3334_1_913 T (ec24948_3334_1_82 T) ec24948_3334_1_366 ec24948_3334_1_419 (ec24948_3334_1_1770 T)

theorem ec24948_3334_1_1795 :
    ∀ (T : Nat) (A : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_824 A) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_3334_1_865 T) ec24948_3334_1_360)) (ec24948_3334_1_1298 T A) :=
  fun (T : Nat) (A : Real) ↦ @ec24948_3334_1_867 A (ec24948_3334_1_865 T) ec24948_3334_1_360 (ec24948_3334_1_1182 T A) ec24948_3334_1_360 (ec24948_3334_1_1298 T A) (@ec24948_3334_1_32 (ec24948_3334_1_824 A) ec24948_3334_1_369 (ec24948_3334_1_824 A) (ec24948_3334_1_82 T) ec24948_3334_1_366 (ec24948_3334_1_690 A ec24948_3334_1_366 ec24948_3334_1_1355)) (ec24948_3334_1_871 A) (ec24948_3334_1_12 (ec24948_3334_1_1298 T A))

@[reducible] noncomputable def ec24948_4418_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec24948_4418_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_4418_1_76

@[reducible] noncomputable def ec24948_4418_1_114 :
    Real :=
  ec24948_4418_1_5 (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec24948_4418_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec24948_4418_1_68

@[reducible] noncomputable def ec24948_4418_1_116 :
    Nat → Real :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_60 T)

@[reducible] noncomputable def ec24948_4418_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) ec24948_4418_1_63

@[reducible] noncomputable def ec24948_4418_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec24948_4418_1_74

@[reducible] noncomputable def ec24948_4418_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_4418_1_75

@[reducible] noncomputable def ec24948_4418_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_4418_1_76

@[reducible] noncomputable def ec24948_4418_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24948_4418_1_77

@[reducible] noncomputable def ec24948_4418_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_165 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec24948_4418_1_121

theorem ec24948_4418_1_169 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec24948_4418_1_123)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_4418_1_123 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec24948_4418_1_123

theorem ec24948_4418_1_170 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_4418_1_123 (@Int.rawCast.{0} Real ec24948_4418_1_123 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec24948_4418_1_123

@[reducible] noncomputable def ec24948_4418_1_171 :
    Real :=
  ec24948_4418_1_25 ec24948_4418_1_103

@[reducible] noncomputable def ec24948_4418_1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 155457) ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 159873) ec24948_4418_1_121

theorem ec24948_4418_1_184 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_4418_1_123 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec24948_4418_1_123)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec24948_4418_1_123

@[reducible] noncomputable def ec24948_4418_1_185 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_192 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_180

@[reducible] noncomputable def ec24948_4418_1_222 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_175

theorem ec24948_4418_1_236 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec24948_4418_1_192 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec24948_4418_1_192 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec24948_4418_1_192

@[reducible] noncomputable def ec24948_4418_1_241 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_174

theorem ec24948_4418_1_280 :
    ∀ {b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec24948_4418_1_29) ec24948_4418_1_114 b → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec24948_4418_1_29) ec24948_4418_1_114 b :=
  @le_of_lt.{0} Real ec24948_4418_1_29 ec24948_4418_1_114

theorem ec24948_4418_1_307 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_4418_1_243 (@Nat.rawCast.{0} Real ec24948_4418_1_243 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec24948_4418_1_243

theorem ec24948_4418_1_321 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_4418_1_243 (@Nat.rawCast.{0} Real ec24948_4418_1_243 (nat_lit 2)) (nat_lit 2) :=
  ec24948_4418_1_307 (nat_lit 2)

theorem ec24948_4418_1_324 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_4418_1_243 (@Nat.rawCast.{0} Real ec24948_4418_1_243 (nat_lit 1)) (nat_lit 1) :=
  ec24948_4418_1_307 (nat_lit 1)

theorem ec24948_4418_1_374 :
    @Eq.{1} Nat ec24948_4418_1_325 ec24948_4418_1_325 :=
  @rfl.{1} Nat ec24948_4418_1_325

theorem ec24948_4418_1_388 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_4418_1_323 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec24948_4418_1_323) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @ec24948_4418_1_47 ec24948_4418_1_323

theorem ec24948_4418_1_389 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec24948_4418_1_323) ec24948_4418_1_323 :=
  ec24948_4418_1_41 ec24948_4418_1_323

theorem ec24948_4418_1_397 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_4418_1_328 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec24948_4418_1_328) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_left.{0} Real Real.instCommSemiring ec24948_4418_1_328

@[reducible] noncomputable def ec24948_4418_1_409 :
    Real :=
  ec24948_4418_1_5 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))))

theorem ec24948_4418_1_413 :
    @Eq.{1} (Real → Real → Real) ec24948_4418_1_344 ec24948_4418_1_344 :=
  ec24948_4418_1_69 ec24948_4418_1_344

theorem ec24948_4418_1_430 :
    @Eq.{1} (Real → Real → Real) ec24948_4418_1_354 ec24948_4418_1_354 :=
  ec24948_4418_1_69 ec24948_4418_1_354

@[reducible] noncomputable def ec24948_4418_1_465 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec24948_4418_1_123))))))

@[reducible] noncomputable def ec24948_4418_1_467 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec24948_4418_1_435

theorem ec24948_4418_1_473 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_4418_1_102 ec24948_4418_1_121 (nat_lit 1) :=
  @ec24948_4418_1_147 ec24948_4418_1_121 (nat_lit 1) (@Nat.cast_one.{0} Real ec24948_4418_1_102)

theorem ec24948_4418_1_474 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec24948_4418_1_344 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec24948_4418_1_123))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_4418_1_123 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_4418_1_123 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_4418_1_123 (ec24948_4418_1_344 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec24948_4418_1_123 ec24948_4418_1_344

@[reducible] noncomputable def ec24948_4418_1_480 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_4418_1_467

@[reducible] noncomputable def ec24948_4418_1_482 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 35) ec24948_4418_1_467

@[reducible] noncomputable def ec24948_4418_1_484 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_4418_1_467

@[reducible] noncomputable def ec24948_4418_1_486 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec24948_4418_1_467

theorem ec24948_4418_1_487 :
    @Eq.{1} (Real → Real) ec24948_4418_1_465 ec24948_4418_1_465 :=
  @Eq.refl.{1} (Real → Real) ec24948_4418_1_465

@[reducible] noncomputable def ec24948_4418_1_492 :
    Real → Real :=
  ec24948_4418_1_354 ec24948_4418_1_328

theorem ec24948_4418_1_493 :
    ∀ (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_4418_1_328 ec24948_4418_1_260) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec24948_4418_1_328) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec24948_4418_1_260)) (nat_lit 0) :=
  @ec24948_4418_1_45 ec24948_4418_1_328 ec24948_4418_1_260

@[reducible] noncomputable def ec24948_4418_1_504 :
    Real → Real :=
  ec24948_4418_1_344 ec24948_4418_1_329

theorem ec24948_4418_1_516 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec24948_4418_1_328 ec24948_4418_1_328 → @Eq.{1} Prop (f ec24948_4418_1_328) (f ec24948_4418_1_328) :=
  @ec24948_4418_1_10 ec24948_4418_1_328 ec24948_4418_1_328

theorem ec24948_4418_1_527 :
    ∀ {a : Real} {a' b : Int}, @Eq.{1} (Real → Real) ec24948_4418_1_465 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec24948_4418_1_123))))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_4418_1_123 a a' → @Eq.{1} Int (Int.neg a') b → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_4418_1_123 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec24948_4418_1_123)))))) a) b :=
  @Mathlib.Meta.NormNum.isInt_neg.{0} Real ec24948_4418_1_123 ec24948_4418_1_465

theorem ec24948_4418_1_545 :
    ∀ {b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec24948_4418_1_354 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_4418_1_7)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_4418_1_7))) ec24948_4418_1_328 a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_4418_1_7))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_4418_1_7))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_4418_1_7))) ec24948_4418_1_328 b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec24948_4418_1_7 ec24948_4418_1_354 ec24948_4418_1_328

theorem ec24948_4418_1_552 :
    @Eq.{1} Real ec24948_4418_1_121 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring ec24948_4418_1_121 (nat_lit 1) ec24948_4418_1_473

theorem ec24948_4418_1_585 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_4418_1_123 ec24948_4418_1_329 (Int.ofNat (nat_lit 2)) :=
  @ec24948_4418_1_169 ec24948_4418_1_329 (nat_lit 2) ec24948_4418_1_321

theorem ec24948_4418_1_587 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_4418_1_123 ec24948_4418_1_328 (Int.ofNat (nat_lit 1)) :=
  @ec24948_4418_1_169 ec24948_4418_1_328 (nat_lit 1) ec24948_4418_1_324

@[reducible] noncomputable def ec24948_4418_1_627 :
    Real :=
  ec24948_4418_1_501 ec24948_4418_1_323

@[reducible] noncomputable def ec24948_4418_1_631 :
    Real :=
  ec24948_4418_1_504 ec24948_4418_1_323

@[reducible] noncomputable def ec24948_4418_1_637 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec24948_4418_1_610

theorem ec24948_4418_1_659 :
    @Eq.{1} Real ec24948_4418_1_328 ec24948_4418_1_328 :=
  @Eq.symm.{1} Real ec24948_4418_1_328 ec24948_4418_1_328 (@rfl.{1} Real ec24948_4418_1_328)

@[reducible] noncomputable def ec24948_4418_1_663 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24948_4418_1_637

@[reducible] noncomputable def ec24948_4418_1_990 :
    Real :=
  ec24948_4418_1_344 ec24948_4418_1_856 ec24948_4418_1_323

theorem ec24948_4418_1_1177 :
    @Eq.{1} Real (ec24948_4418_1_501 ec24948_4418_1_328) (@Nat.rawCast.{0} Real ec24948_4418_1_243 (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_4418_1_501 ec24948_4418_1_328) (nat_lit 2) ec24948_4418_1_243 (@Mathlib.Meta.NormNum.isNat_add.{0} Real ec24948_4418_1_243 ec24948_4418_1_344 ec24948_4418_1_328 ec24948_4418_1_328 (nat_lit 1) (nat_lit 1) (nat_lit 2) ec24948_4418_1_413 ec24948_4418_1_324 ec24948_4418_1_324 ec24948_4418_1_44)

theorem ec24948_4418_1_1187 :
    @Eq.{1} Real (ec24948_4418_1_465 ec24948_4418_1_328) (@Int.rawCast.{0} Real ec24948_4418_1_123 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec24948_4418_1_465 ec24948_4418_1_328) (Int.negOfNat (nat_lit 1)) ec24948_4418_1_123 (@ec24948_4418_1_527 ec24948_4418_1_328 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec24948_4418_1_487 ec24948_4418_1_587 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

theorem ec24948_4418_1_1204 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec24948_4418_1_123)) (ec24948_4418_1_501 ec24948_4418_1_260) (nat_lit 0) :=
  @ec24948_4418_1_184 (ec24948_4418_1_501 ec24948_4418_1_260) (nat_lit 0) (@ec24948_4418_1_474 ec24948_4418_1_328 ec24948_4418_1_260 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec24948_4418_1_413 ec24948_4418_1_587 (ec24948_4418_1_170 (Int.negOfNat (nat_lit 1))) ec24948_4418_1_59)

@[reducible] noncomputable def ec24948_5067_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_345 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec24948_5067_1_81 (@Nat.instNeZeroSucc ec24948_5067_1_74))))

@[reducible] noncomputable def ec24948_5067_1_428 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec24948_5067_1_423

@[reducible] noncomputable def ec24948_5651_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_93 :
    NonAssocSemiring.{0} Int :=
  @Semiring.toNonAssocSemiring.{0} Int ec24948_5651_1_67

theorem ec24948_5651_1_99 :
    ∀ (T : Nat) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) c) :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec24948_5651_1_89 T)

theorem ec24948_5651_1_109 :
    ∀ (T : Nat), @Eq.{1} Real (ec24948_5651_1_89 T) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec24948_5651_1_89 T)

theorem ec24948_5651_1_115 :
    ∀ (T : Nat) (y a b c : Real), @Eq.{1} Real (ec24948_5651_1_89 T) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) y) c :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24948_5651_1_89 T)

theorem ec24948_5651_1_118 :
    ∀ (T : Nat) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) a) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) c) :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec24948_5651_1_89 T)

@[reducible] noncomputable def ec24948_5651_1_123 :
    Nat → Real :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_89 T)

@[reducible] noncomputable def ec24948_5651_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_5651_1_77

@[reducible] noncomputable def ec24948_5651_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24948_5651_1_80

@[reducible] noncomputable def ec24948_5651_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_5651_1_80

@[reducible] noncomputable def ec24948_5651_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24948_5651_1_77

@[reducible] noncomputable def ec24948_5651_1_161 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_123 T)

@[reducible] noncomputable def ec24948_5651_1_164 :
    Real :=
  ec24948_5651_1_20 ec24948_5651_1_96

@[reducible] noncomputable def ec24948_5651_1_202 :
    Real :=
  ec24948_5651_1_5 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec24948_5651_1_27))

theorem ec24948_5651_1_213 :
    ∀ (T : Nat) (b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec24948_5651_1_131 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) ec24948_5651_1_131) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) c) :=
  fun (T : Nat) ↦ ec24948_5651_1_118 T ec24948_5651_1_131

@[reducible] noncomputable def ec24948_5651_1_218 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24948_5651_1_124 ec24948_5651_1_87

@[reducible] noncomputable def ec24948_5651_1_227 :
    Real :=
  ec24948_5651_1_5 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec24948_5651_1_6)))

theorem ec24948_5651_1_238 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec24948_5651_1_245 :
    Real → Real → Real :=
  ec24948_5651_1_75 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

@[reducible] noncomputable def ec24948_5651_1_253 :
    Real → Real :=
  ec24948_5651_1_149 ec24948_5651_1_125

@[reducible] noncomputable def ec24948_5651_1_255 :
    Real → Real → Real :=
  ec24948_5651_1_75 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec24948_5651_1_111))

@[reducible] noncomputable def ec24948_5651_1_256 :
    Real → Real → Real :=
  ec24948_5651_1_74 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec24948_5651_1_111))

@[reducible] noncomputable def ec24948_5651_1_270 :
    Real → Real → Real :=
  ec24948_5651_1_74 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec24948_5651_1_65))))

theorem ec24948_5651_1_276 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5651_1_227 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec24948_5651_1_227) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @ec24948_5651_1_56 ec24948_5651_1_227

theorem ec24948_5651_1_280 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec24948_5651_1_227) ec24948_5651_1_227 :=
  ec24948_5651_1_46 ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_286 :
    Real → Nat → Real :=
  ec24948_5651_1_88 (ec24948_5651_1_25 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec24948_5651_1_6))))

@[reducible] noncomputable def ec24948_5651_1_288 :
    Real → Nat → Real :=
  ec24948_5651_1_88 (ec24948_5651_1_25 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))))

@[reducible] noncomputable def ec24948_5651_1_291 :
    Real :=
  ec24948_5651_1_5 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))))

@[reducible] noncomputable def ec24948_5651_1_292 :
    Real :=
  ec24948_5651_1_211 ec24948_5651_1_110

@[reducible] noncomputable def ec24948_5651_1_301 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_5651_1_220 T ec24948_5651_1_131

theorem ec24948_5651_1_303 :
    @Eq.{1} (Real → Real → Real) ec24948_5651_1_256 ec24948_5651_1_256 :=
  ec24948_5651_1_86 ec24948_5651_1_256

theorem ec24948_5651_1_304 :
    @Eq.{1} Real (ec24948_5651_1_50 (ec24948_5651_1_49 ec24948_5651_1_157 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 1)))) (ec24948_5651_1_50 (ec24948_5651_1_49 ec24948_5651_1_157 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 1)))) :=
  @Eq.refl.{1} Real (ec24948_5651_1_50 (ec24948_5651_1_49 ec24948_5651_1_157 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 1))))

theorem ec24948_5651_1_307 :
    @Eq.{1} (Real → Real → Real) ec24948_5651_1_255 ec24948_5651_1_255 :=
  ec24948_5651_1_86 ec24948_5651_1_255

theorem ec24948_5651_1_310 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec24948_5651_1_256 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_5651_1_6)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5651_1_6))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5651_1_6))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5651_1_6))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_5651_1_6))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec24948_5651_1_6 ec24948_5651_1_256

@[reducible] noncomputable def ec24948_5651_1_312 :
    Real → Real → Real :=
  ec24948_5651_1_74 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec24948_5651_1_127))))

@[reducible] noncomputable def ec24948_5651_1_314 :
    Real :=
  ec24948_5651_1_5 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec24948_5651_1_119)))))

theorem ec24948_5651_1_316 :
    ∀ (T : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec24948_5651_1_89 T) ec24948_5651_1_226) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec24948_5651_1_89 T) ec24948_5651_1_226) b) :=
  fun (T : Nat) ↦ @ec24948_5651_1_54 (ec24948_5651_1_89 T) ec24948_5651_1_226

@[reducible] noncomputable def ec24948_5651_1_326 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec24948_5651_1_337 :
    Real :=
  ec24948_5651_1_50 (ec24948_5651_1_49 Real.instNatCast ec24948_5651_1_239)

@[reducible] noncomputable def ec24948_5651_1_347 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec24948_5651_1_339

theorem ec24948_5651_1_359 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec24948_5651_1_255 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec24948_5651_1_127))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5651_1_127 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5651_1_127 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5651_1_127 (ec24948_5651_1_255 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec24948_5651_1_127 ec24948_5651_1_255

@[reducible] noncomputable def ec24948_5651_1_373 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24948_5651_1_347

@[reducible] noncomputable def ec24948_5651_1_376 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24948_5651_1_347

theorem ec24948_5651_1_384 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec24948_5651_1_255 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec24948_5651_1_198))))) → @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5651_1_198 a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5651_1_198 b b' → @Eq.{1} Nat (Nat.add a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5651_1_198 (ec24948_5651_1_255 a b) c :=
  @Mathlib.Meta.NormNum.isNat_add.{0} Real ec24948_5651_1_198 ec24948_5651_1_255

@[reducible] noncomputable def ec24948_5651_1_386 :
    Real → Real :=
  ec24948_5651_1_255 ec24948_5651_1_235

@[reducible] noncomputable def ec24948_5651_1_393 :
    Real → Real :=
  ec24948_5651_1_255 ec24948_5651_1_241

@[reducible] noncomputable def ec24948_5651_1_399 :
    Real → Real :=
  ec24948_5651_1_256 ec24948_5651_1_241

@[reducible] noncomputable def ec24948_5651_1_402 :
    Real → Real :=
  ec24948_5651_1_255 ec24948_5651_1_232

@[reducible] noncomputable def ec24948_5651_1_410 :
    Real :=
  ec24948_5651_1_50 (ec24948_5651_1_49 ec24948_5651_1_182 ec24948_5651_1_239)

theorem ec24948_5651_1_434 :
    ∀ {b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec24948_5651_1_256 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_5651_1_6)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5651_1_6))) ec24948_5651_1_241 a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5651_1_6))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5651_1_6))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_5651_1_6))) ec24948_5651_1_241 b) c :=
  @ec24948_5651_1_310 ec24948_5651_1_241

theorem ec24948_5651_1_440 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec24948_5651_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec24948_5651_1_131)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24948_5651_1_347 ec24948_5651_1_131 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

@[reducible] noncomputable def ec24948_5651_1_460 :
    Real :=
  ec24948_5651_1_237 ec24948_5651_1_326 ec24948_5651_1_114

@[reducible] noncomputable def ec24948_5651_1_465 :
    Real :=
  ec24948_5651_1_255 ec24948_5651_1_229 ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_472 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec24948_5651_1_460

@[reducible] noncomputable def ec24948_5651_1_510 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec24948_5651_1_256 (ec24948_5651_1_286 (ec24948_5651_1_89 T) ec24948_5651_1_226)

@[reducible] noncomputable def ec24948_5651_1_579 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_5651_1_510 T ec24948_5651_1_235

@[reducible] noncomputable def ec24948_5651_1_581 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_5651_1_510 T ec24948_5651_1_241

theorem ec24948_5651_1_601 :
    ∀ (T : Nat) {a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_581 T) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_581 T) a₂) b) d :=
  fun (T : Nat) ↦ @ec24948_5651_1_59 (ec24948_5651_1_581 T)

theorem ec24948_5651_1_602 :
    ∀ (T : Nat) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_581 T) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_581 T) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_581 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (T : Nat) ↦ @ec24948_5651_1_45 (ec24948_5651_1_581 T)

theorem ec24948_5651_1_604 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_581 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (T : Nat) ↦ ec24948_5651_1_34 (ec24948_5651_1_581 T)

theorem ec24948_5651_1_606 :
    ∀ (T : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec24948_5651_1_581 T) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_581 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec24948_5651_1_66 (ec24948_5651_1_581 T)

@[reducible] noncomputable def ec24948_5651_1_649 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_581 T)

@[reducible] noncomputable def ec24948_5651_1_701 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_5651_1_649 T ec24948_5651_1_227

theorem ec24948_5651_1_718 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5651_1_701 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (T : Nat) ↦ ec24948_5651_1_42 (ec24948_5651_1_701 T)

theorem ec24948_5651_1_834 :
    @Eq.{1} Real (ec24948_5651_1_256 ec24948_5651_1_235 ec24948_5651_1_241) (@Nat.rawCast.{0} Real ec24948_5651_1_198 (nat_lit 2)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5651_1_256 ec24948_5651_1_235 ec24948_5651_1_241) (nat_lit 2) ec24948_5651_1_198 (@ec24948_5651_1_310 ec24948_5651_1_235 ec24948_5651_1_241 (nat_lit 2) (nat_lit 1) (nat_lit 2) ec24948_5651_1_303 ec24948_5651_1_240 ec24948_5651_1_233 ec24948_5651_1_53)

theorem ec24948_5651_1_835 :
    @Eq.{1} Real (ec24948_5651_1_256 ec24948_5651_1_229 ec24948_5651_1_241) (@Nat.rawCast.{0} Real ec24948_5651_1_198 (nat_lit 3)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5651_1_256 ec24948_5651_1_229 ec24948_5651_1_241) (nat_lit 3) ec24948_5651_1_198 (@ec24948_5651_1_310 ec24948_5651_1_229 ec24948_5651_1_241 (nat_lit 3) (nat_lit 1) (nat_lit 3) ec24948_5651_1_303 ec24948_5651_1_234 ec24948_5651_1_233 (@Eq.refl.{1} Nat (nat_lit 3)))

theorem ec24948_5651_1_836 :
    @Eq.{1} Real (ec24948_5651_1_399 ec24948_5651_1_241) (@Nat.rawCast.{0} Real ec24948_5651_1_198 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5651_1_399 ec24948_5651_1_241) (nat_lit 1) ec24948_5651_1_198 (@ec24948_5651_1_434 ec24948_5651_1_241 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec24948_5651_1_303 ec24948_5651_1_233 ec24948_5651_1_233 (@Eq.refl.{1} Nat (nat_lit 1)))

theorem ec24948_5651_1_882 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec24948_5651_1_127)) (ec24948_5651_1_393 ec24948_5651_1_201) (nat_lit 0) :=
  @ec24948_5651_1_173 (ec24948_5651_1_393 ec24948_5651_1_201) (nat_lit 0) (@ec24948_5651_1_359 ec24948_5651_1_241 ec24948_5651_1_201 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec24948_5651_1_307 ec24948_5651_1_448 (ec24948_5651_1_175 (Int.negOfNat (nat_lit 1))) ec24948_5651_1_82)

theorem ec24948_5651_1_1098 :
    ∀ (T : Nat), @Eq.{1} Real (ec24948_5651_1_581 T) (ec24948_5651_1_581 T) :=
  fun (T : Nat) ↦ @Eq.mpr.{0} (@Eq.{1} Real (ec24948_5651_1_581 T) (ec24948_5651_1_581 T)) (@Eq.{1} Real (ec24948_5651_1_581 T) (ec24948_5651_1_581 T)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5651_1_581 T) (ec24948_5651_1_581 T)) (@Eq.{1} Real (ec24948_5651_1_581 T) (ec24948_5651_1_581 T))) (ec24948_5651_1_409 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5651_1_581 T) (ec24948_5651_1_510 T _a)) ec24948_5651_1_483)) (@Eq.refl.{1} Real (ec24948_5651_1_581 T))

theorem ec24948_5651_1_1110 :
    ∀ (T : Nat), @Eq.{1} Real (ec24948_5651_1_89 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_581 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec24948_5651_1_606 T (ec24948_5651_1_89 T) ec24948_5651_1_226 ec24948_5651_1_264 (ec24948_5651_1_1098 T)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeCongruences
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating the target probes

At each helper we transform both probe matrices by the same change of columns.
Modulo the prescribed prime power, this translates and truncates the Taylor
expansions to agree with those at the target.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable (T : ℕ)

@[reducible] noncomputable def ec98438_982_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec98438_982_1_29

@[reducible] noncomputable def ec98438_982_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec98438_982_1_29

@[reducible] noncomputable def ec98438_1632_1_47 :
    Nat → Real :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_1632_1_25 T)

@[reducible] noncomputable def ec98438_1632_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec98438_1632_1_46

@[reducible] noncomputable def ec98438_1632_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec98438_1632_1_32))))

@[reducible] noncomputable def ec98438_1632_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec98438_1632_1_112

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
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

@[reducible] noncomputable def ec4053_686_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)

theorem ec4053_686_1_53 :
    ∀ (T : Nat) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) a) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) c) :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec4053_686_1_36 T)

theorem ec4053_686_1_60 :
    ∀ (T : Nat), @Eq.{1} Real (ec4053_686_1_36 T) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec4053_686_1_36 T)

theorem ec4053_686_1_61 :
    ∀ (T : Nat) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) c) :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec4053_686_1_36 T)

theorem ec4053_686_1_67 :
    ∀ (T : Nat) (y a b c : Real), @Eq.{1} Real (ec4053_686_1_36 T) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) y) c :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec4053_686_1_36 T)

@[reducible] noncomputable def ec4053_686_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4053_686_1_30

@[reducible] noncomputable def ec4053_686_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec4053_686_1_28

@[reducible] noncomputable def ec4053_686_1_73 :
    Nat → Real :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_36 T)

@[reducible] noncomputable def ec4053_686_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec4053_686_1_31

@[reducible] noncomputable def ec4053_686_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4053_686_1_29

@[reducible] noncomputable def ec4053_686_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec4053_686_1_30

@[reducible] noncomputable def ec4053_686_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4053_686_1_30

@[reducible] noncomputable def ec4053_686_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec4053_686_1_81

@[reducible] noncomputable def ec4053_686_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4053_686_1_81

@[reducible] noncomputable def ec4053_686_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec4053_686_1_81

@[reducible] noncomputable def ec4053_686_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec4053_686_1_81

@[reducible] noncomputable def ec4053_686_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3303424) ec4053_686_1_81

@[reducible] noncomputable def ec4053_686_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4053_686_1_81

theorem ec4053_686_1_178 :
    ∀ (T : Nat) (b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec4053_686_1_81 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) ec4053_686_1_81) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) c) :=
  fun (T : Nat) ↦ ec4053_686_1_53 T ec4053_686_1_81

@[reducible] noncomputable def ec4053_686_1_201 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4053_686_1_83 ec4053_686_1_28

theorem ec4053_686_1_214 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec4053_686_1_301 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec4053_686_1_63 (@Nat.instNeZeroSucc ec4053_686_1_45))))

@[reducible] noncomputable def ec4053_686_1_309 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec4053_686_1_301

@[reducible] noncomputable def ec4053_686_1_314 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4053_686_1_301

theorem ec4053_686_1_358 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec4053_686_1_301) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec4053_686_1_81)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4053_686_1_301 ec4053_686_1_81 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

@[reducible] noncomputable def ec4053_686_1_379 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4053_686_1_369

@[reducible] noncomputable def ec4053_686_1_387 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec4053_686_1_379

theorem ec4053_686_1_490 :
    @LE.le.{0} Real Real.instLE ec4053_686_1_81 ec4053_686_1_301 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec4053_686_1_301 ec4053_686_1_81 ec4053_686_1_358

theorem ec4053_686_1_654 :
    ∀ (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_686_1_36 T) :=
  fun (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_686_1_81 (ec4053_686_1_36 T) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec4053_686_1_652 T hT)

@[reducible] noncomputable def ec4053_1551_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4053_1551_1_51

@[reducible] noncomputable def ec4053_1551_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4053_1551_1_60

@[reducible] noncomputable def ec4053_1551_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4053_1551_1_51

@[reducible] noncomputable def ec4053_1551_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec4053_1551_1_52

@[reducible] noncomputable def ec4053_1551_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4053_1551_1_59

@[reducible] noncomputable def ec4053_1551_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4053_1551_1_59

@[reducible] noncomputable def ec4053_1551_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec4053_1551_1_59

@[reducible] noncomputable def ec4053_1551_1_168 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec4053_1551_1_100

@[reducible] noncomputable def ec4053_1551_1_190 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4053_1551_1_100

@[reducible] noncomputable def ec4053_1551_1_192 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1490954233) ec4053_1551_1_100

@[reducible] noncomputable def ec4053_1551_1_194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec4053_1551_1_100

@[reducible] noncomputable def ec4053_1551_1_195 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 149095424) ec4053_1551_1_100

@[reducible] noncomputable def ec4053_1551_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4053_1551_1_100

@[reducible] noncomputable def ec4053_1551_1_197 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec4053_1551_1_100

@[reducible] noncomputable def ec4053_1551_1_198 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec4053_1551_1_100

@[reducible] noncomputable def ec4053_1551_1_204 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec4053_1551_1_100

@[reducible] noncomputable def ec4053_1551_1_207 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 146625) ec4053_1551_1_100

@[reducible] noncomputable def ec4053_1551_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec4053_1551_1_100

theorem ec4053_1551_1_260 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec4053_1551_1_208 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec4053_1551_1_208 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec4053_1551_1_208

@[reducible] noncomputable def ec4053_1551_1_293 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4053_1551_1_103 ec4053_1551_1_52

theorem ec4053_1551_1_353 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec4053_1551_1_453 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_4 (ec4053_1551_1_9 Real.instNatCast ec4053_1551_1_349))

@[reducible] noncomputable def ec4053_1551_1_460 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4053_1551_1_453

@[reducible] noncomputable def ec4053_1551_1_462 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec4053_1551_1_453

@[reducible] noncomputable def ec4053_1551_1_463 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4053_1551_1_453

@[reducible] noncomputable def ec4053_1551_1_468 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4053_1551_1_453

@[reducible] noncomputable def ec4053_1551_1_571 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4053_1551_1_552

@[reducible] noncomputable def ec4053_1551_1_581 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4053_1551_1_571

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end


