-- Prove2me | Definitions.hex_1a.hex_b2.Def_OAIQ844VE015
-- name    : OAIQ844VE015
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:47:35.443619+00:00
-- url     : https://prove2.me/theorems/1ab2ae7e-a6b1-5a3d-8bb0-9d2c7ee9acf5
-- title:
--   Definitions bundle OAIQ844VE015 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1306 declarations of OpenAI's Lean: 1184 definitions, 1 inductive type or structure and 121 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_11`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_14`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_16`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_3`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_30`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_38`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_4`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_5`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_3462_1_66`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_0`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_12`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_15`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_2`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_20`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_3`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_34`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_40`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_5`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4011_1_70`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_0`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_12`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_14`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_35`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_46`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_61`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec56481_4104_1_8`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1021`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1246`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_169` and 1145 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Obstruction_AmplifiedAgreement`, `EffectiveVojta_Obstruction_CongruenceCorrection`, `EffectiveVojta_Obstruction_CongruentLabels`, `EffectiveVojta_Obstruction_ElementaryTransport`, `EffectiveVojta_Obstruction_FullProbeCertificate`, `EffectiveVojta_Obstruction_HermiteCost`, `EffectiveVojta_Obstruction_NetworkExistence`, `EffectiveVojta_Obstruction_PaddedPath`, `EffectiveVojta_Obstruction_Padding`, `EffectiveVojta_Obstruction_ProbeBounds`, `EffectiveVojta_Obstruction_ProbeScales`, `EffectiveVojta_Obstruction_SimulationPrimes`, `EffectiveVojta_Obstruction_SmallMasks`, `EffectiveVojta_Obstruction_TaylorProbes`, `EffectiveVojta_Obstruction_TranslationPath`, `EffectiveVojta_Obstruction_TransportSchedule`, `Transcendence_Arith_Scl_Rules`, `Transcendence_MumfordTate_D_Collision`, `Vojta_Geometry_Jacobian_DigitScales`, `Vojta_Geometry_Jacobian_IntegerProbes`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE039`, `OAIQ844VE040` and `OAIQ844VE041`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_AmplifiedAgreement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying the agreement

An elementary truncated binomial argument (paper eq. probes:amplify).
We have polynomials congruent through some weight `r`. We want
representatives agreeing much deeper, while preserving the disparity in degrees.
The idea is to take the power of the high-degree polynomial exactly. Then the binomial
expansion of this power, using the low-degree polynomial and a correction, can be
truncated at a small cost per power.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Truncated binomial expansion of `g ^ T` about `f`. -/
noncomputable def patchPower (T : ℕ) (cut : ℝ) (f g : R) : R :=
  ∑ m ∈ Finset.range (T + 1),
    if (m : ℝ) ≤ cut then (g - f) ^ m * f ^ (T - m) * T.choose m else 0

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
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

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

section Integer
variable (m n : ℤ)

theorem int_nat (n : ℕ) : ((n : ℤ):ℝ) = n := by simp
theorem int_natAbs : (m.natAbs : ℝ) = |(m : ℝ)| := by simp

end Integer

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

def envelope (x y : ℝ) := max x y

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real

open Filter

variable {f : ℝ}
  {m ν : ℕ}

@[reducible] noncomputable def ec85815_3236_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

@[reducible] noncomputable def ec85815_3236_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec85815_3236_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 33554431))

@[reducible] noncomputable def ec85815_3236_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec85815_3236_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 241172447999))

@[reducible] noncomputable def ec85815_3236_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec85815_3236_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 102399))

@[reducible] noncomputable def ec85815_3236_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15999))

@[reducible] noncomputable def ec85815_3236_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 335544319743))

@[reducible] noncomputable def ec85815_3236_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6597069761622834431))

@[reducible] noncomputable def ec85815_3236_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec85815_3236_1_76 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec85815_4452_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec85815_4452_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4999))

@[reducible] noncomputable def ec85815_4452_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec85815_4452_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2621439999))

@[reducible] noncomputable def ec85815_4452_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec85815_4452_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec85815_4452_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131071))

@[reducible] noncomputable def ec85815_4452_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec85815_4452_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec85815_4452_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec85815_4452_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199))

@[reducible] noncomputable def ec85815_4452_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9849))

@[reducible] noncomputable def ec85815_4452_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec85815_4452_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26214399))

@[reducible] noncomputable def ec85815_4452_1_105 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec85815_4825_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 119999))

@[reducible] noncomputable def ec85815_4825_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2329599))

@[reducible] noncomputable def ec85815_4825_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec85815_4825_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12859130118143999))

@[reducible] noncomputable def ec85815_4825_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1465599))

@[reducible] noncomputable def ec85815_4825_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec85815_4825_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 654049179))

@[reducible] noncomputable def ec85815_4825_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1310719))

@[reducible] noncomputable def ec85815_4825_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec85815_4825_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec85815_5235_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec85815_5235_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12369505753497599))

@[reducible] noncomputable def ec85815_5235_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 629145596))

@[reducible] noncomputable def ec85815_5526_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2264924159999))

@[reducible] noncomputable def ec85815_5526_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12421043453951999))

@[reducible] noncomputable def ec85815_5526_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec85815_5526_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7549747199))

@[reducible] noncomputable def ec85815_5526_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2559))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small representatives of integral masks

At a helper the least residues modulo `ℓ^s` and the entries of
masks in the initial box are bounded by `exp (span P 385)`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real (exp log)

@[reducible] noncomputable def ec98142_758_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec98142_758_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

theorem ec98142_758_1_7 :
    ∀ {a b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b :=
  @LT.lt.le.{0} Real Real.instPreorder

@[reducible] noncomputable def ec98142_758_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10066329343))

theorem ec98142_758_1_10 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

@[reducible] noncomputable def ec98142_758_1_12 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

theorem ec98142_758_1_24 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

@[reducible] noncomputable def ec98142_1129_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec98142_1129_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec98142_1129_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec98142_1129_1_42 :
    AddMonoidWithOne.{0} Int :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Int (@Ring.toAddGroupWithOne.{0} Int Int.instRing)

@[reducible] noncomputable def ec98142_1129_1_127 :
    Nat → Int :=
  @Nat.cast.{0} Int (@AddMonoidWithOne.toNatCast.{0} Int ec98142_1129_1_42)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence correction on a padded list

For small masks `x` and `y` congruent modulo `ℓ^s`, we transport each
`g * x` to `g * y` as `g` ranges over the repeated box. The matrix reduces
to the identity modulo `ℓ^b`.

Write `x⁻¹ * y` as a bounded word in elementary shifts divisible by `ℓ`,
using `ABC.Effective.Fold.Tiny.word`. Correct each shift by Hermite
interpolation and conjugate the correction by the permutation matching
the node offsets. Conjugation preserves the identity reduction. Applying
it again when composing the corrections avoids bounding prefixes of the word.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open scoped Pointwise
open Real (exp)

/-! ## Batching and composition -/

/-! ## The padded list -/

@[reducible] noncomputable def ec47247_6950_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

@[reducible] noncomputable def ec47247_6950_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767))

@[reducible] noncomputable def ec47247_6950_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec47247_6950_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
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

@[reducible] noncomputable def ec26791_1024_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec26791_1024_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec26791_1024_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec26791_1024_1_20 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_1024_1_23 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec26791_1024_1_38 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_1024_1_151 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_1024_1_205 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_1024_1_254 :
    Real :=
  ec26791_1024_1_151 ec26791_1024_1_205 ec26791_1024_1_20

lemma tower_mono : Monotone fun n ↦ exp^[n] :=
  Function.monotone_iterate_of_id_le fun x ↦ le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp x)

@[reducible] noncomputable def ec26791_1900_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec26791_1900_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec26791_1900_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec26791_1900_1_20 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec26791_1900_1_30 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_1900_1_38 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_1900_1_166 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_1900_1_221 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_1900_1_277 :
    Real :=
  ec26791_1900_1_166 ec26791_1900_1_221 ec26791_1900_1_30

@[reducible] noncomputable def ec26791_1964_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1073741798))

@[reducible] noncomputable def ec26791_1964_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383))

@[reducible] noncomputable def ec26791_1964_1_9 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_1964_1_10 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec26791_1964_1_17 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_1964_1_31 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_1964_1_41 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_1964_1_64 :
    Real :=
  ec26791_1964_1_31 ec26791_1964_1_41 ec26791_1964_1_9

@[reducible] noncomputable def ec26791_2035_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec26791_2035_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec26791_2035_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec26791_2035_1_26 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_2035_1_30 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec26791_2035_1_40 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_2035_1_163 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_2035_1_219 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_2035_1_277 :
    Real :=
  ec26791_2035_1_163 ec26791_2035_1_219 ec26791_2035_1_26

@[reducible] noncomputable def ec26791_2104_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16358))

@[reducible] noncomputable def ec26791_2104_1_3 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec26791_2104_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383))

@[reducible] noncomputable def ec26791_2104_1_6 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec26791_2104_1_7 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_2104_1_8 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec26791_2104_1_13 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_2104_1_17 :
    Real :=
  ec26791_2104_1_3 ec26791_2104_1_6

@[reducible] noncomputable def ec26791_2104_1_29 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_2104_1_37 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_2104_1_68 :
    Real :=
  ec26791_2104_1_29 ec26791_2104_1_37 ec26791_2104_1_7

@[reducible] noncomputable def ec26791_2342_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 429496664063))

@[reducible] noncomputable def ec26791_2342_1_5 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec26791_2342_1_7 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_2342_1_10 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_2342_1_16 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_2342_1_22 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_2342_1_48 :
    Real :=
  ec26791_2342_1_16 ec26791_2342_1_22 ec26791_2342_1_7

@[reducible] noncomputable def ec26791_2686_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec26791_2686_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec26791_2686_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec26791_2686_1_22 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_2686_1_25 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec26791_2686_1_42 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_2686_1_166 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_2686_1_221 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_2686_1_276 :
    Real :=
  ec26791_2686_1_166 ec26791_2686_1_221 ec26791_2686_1_22

@[reducible] noncomputable def ec26791_2786_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec26791_2786_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8191999))

@[reducible] noncomputable def ec26791_2786_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1342177279))

@[reducible] noncomputable def ec26791_2786_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec26791_2786_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 939524095))

@[reducible] noncomputable def ec26791_2786_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec26791_2786_1_12 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec26791_2786_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 42495749))

@[reducible] noncomputable def ec26791_2786_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279871))

@[reducible] noncomputable def ec26791_2786_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 671088639))

@[reducible] noncomputable def ec26791_2786_1_38 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec26791_2786_1_39 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def ec26791_2786_1_40 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec26791_2786_1_41 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec26791_2786_1_46 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_2786_1_50 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec26791_2786_1_55 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_2786_1_58 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec26791_2786_1_65 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec26791_2786_1_73 :
    Real :=
  ec26791_2786_1_12 ec26791_2786_1_50

@[reducible] noncomputable def ec26791_2786_1_105 :
    Nat → Nat → Nat :=
  @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid)))

@[reducible] noncomputable def ec26791_2786_1_106 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_2786_1_140 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_2786_1_182 :
    Nat → Real :=
  ec26791_2786_1_106 ec26791_2786_1_140

@[reducible] noncomputable def ec26791_2786_1_205 :
    Real :=
  ec26791_2786_1_182 ec26791_2786_1_46

@[reducible] noncomputable def ec26791_2786_1_206 :
    Real :=
  ec26791_2786_1_182 ec26791_2786_1_38

@[reducible] noncomputable def ec26791_2786_1_225 :
    Real → Real :=
  ec26791_2786_1_65 ec26791_2786_1_206

@[reducible] noncomputable def ec26791_3356_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4505))

@[reducible] noncomputable def ec26791_3356_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec26791_3356_1_15 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_3356_1_16 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_3356_1_22 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec26791_3356_1_46 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_3356_1_47 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec26791_3356_1_73 :
    Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_3356_1_46 ec26791_3356_1_15

@[reducible] noncomputable def ec26791_4046_1_12 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_4046_1_13 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec26791_4046_1_16 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_4046_1_29 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_4046_1_36 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_4046_1_63 :
    Real :=
  ec26791_4046_1_29 ec26791_4046_1_36 ec26791_4046_1_12

@[reducible] noncomputable def ec26791_4107_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 420749))

@[reducible] noncomputable def ec26791_4107_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12671))

@[reducible] noncomputable def ec26791_4107_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec26791_4107_1_12 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_4107_1_13 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec26791_4107_1_16 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_4107_1_29 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_4107_1_36 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_4107_1_63 :
    Real :=
  ec26791_4107_1_29 ec26791_4107_1_36 ec26791_4107_1_12

@[reducible] noncomputable def ec26791_4174_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 420749))

@[reducible] noncomputable def ec26791_4174_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12671))

@[reducible] noncomputable def ec26791_4174_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec26791_4174_1_11 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_4174_1_12 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec26791_4174_1_18 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_4174_1_29 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec26791_4174_1_37 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_4174_1_63 :
    Real :=
  ec26791_4174_1_29 ec26791_4174_1_37 ec26791_4174_1_11

@[reducible] noncomputable def ec26791_4298_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599998))

@[reducible] noncomputable def ec26791_4298_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec26791_4298_1_3 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec26791_4298_1_5 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec26791_4298_1_6 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec26791_4298_1_20 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec26791_4298_1_40 :
    Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_4298_1_20

@[reducible] noncomputable def ec26791_4298_1_44 :
    Real :=
  ec26791_4298_1_40 ec26791_4298_1_3

@[reducible] noncomputable def ec26791_4298_1_45 :
    Real :=
  ec26791_4298_1_40 ec26791_4298_1_5

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_MumfordTate_D_Collision
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resetting labels in D: occupancy and the potential function

We need the `sec:D.3` random-section argument only on average over conjugations,
not uniformly. Thus we don't use a concentration inequality; we prove a variant
of `lem:D-collision` sufficient for decreasing the mean density.

At a prime q the set of labels is an abelian group B of exponent q; it surjects onto
the group X of output bins. An output is occupied if there is at least one current
label in it. We can merge all labels over that output to any other single preimage. Then a
conjugation g acts on the new labels, scattering them over new outputs. If g moves
the kernel, randomizing the new representative over each occupied output results in
an occupancy problem with independent throws and diffuse probability vectors.

`reset`: Given a set of such primes define the potential as the fraction of outputs
occupied, averaged over primes. Fix small θ, with all q ≥ 1/θ. If at every prime
the kernel moves, we can choose representatives such that for a fraction at least θ²
of next conjugations:

* the potential drops by at least θ², or
* after this conjugation it is ≤ 32 θ.

The conjugations at the different primes need not be independent.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

open Function Finset
open scoped BigOperators

section Estimation

-- We take u=T^D primes between u and u^3. No precise prime asymptotic needed.
lemma prime_count (u : ℕ) (hu : 100 ≤ u) :
    2 * u ≤ Nat.primeCounting (u ^ 3) := by
  have h : (100 : ℝ) ≤ u := by exact_mod_cast hu
  have hu' : (1 : ℝ) < u := by linarith
  have hv : (1 : ℝ) < (u : ℝ) ^ 3 := one_lt_pow₀ hu' (by decide)
  have : (2 : ℝ) * u ≤ (Nat.primeCounting (u ^ 3) : ℝ) := by
    refine le_trans ?_ (Chebyshev.pi_ge (u ^ 3))
    rw [Nat.cast_pow]
    apply (le_div_iff₀ (Real.log_pos hv)).mpr
    rw [Real.log_pow]
    have hlarge : (u : ℝ) ^ 3 + 1 ≤ (u : ℝ) ^ 4 := by
      rw [pow_succ _ 3]
      nlinarith only [hv, h]
    have hlog := Real.log_le_log (by positivity) hlarge
    rw [Real.log_pow] at hlog
    push_cast at *
    linarith only [
      mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num))
        (show 0 ≤ (u : ℝ) ^ 3 by positivity),
      mul_le_mul_of_nonneg_left h (sq_nonneg (u : ℝ)),
      hlog,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (x := (u : ℝ)) (by linarith))
        (show 0 ≤ 6 * (u : ℝ) + 4 by positivity),
      sq_nonneg (u : ℝ), h]
  exact_mod_cast this

lemma exists_primes (u : ℕ) (hu : 100 ≤ u) :
    ∃ q : Fin u → ℕ, Injective q ∧ (∀ j, (q j).Prime) ∧
      (∀ j, u ≤ q j) ∧ (∀ j, q j ≤ u ^ 3) := by
  let S := Nat.primesLE (u ^ 3)
  have hcard : 2 * u ≤ #S := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact prime_count u hu
  have hm : u ≤ #(S \ range u) := by
    have h := card_le_card_sdiff_add_card (s := S) (t := range u)
    rw [card_range] at h
    omega
  obtain ⟨f⟩ : Nonempty (Fin u ↪ (S \ range u : Finset ℕ)) :=
    Embedding.nonempty_of_card_le (by simpa)
  have hmem (j : Fin u) :
      ((f j).val ≤ u ^ 3 ∧ (f j).val.Prime) ∧ u ≤ (f j).val := by
    have h := mem_sdiff.mp (f j).prop
    exact ⟨Nat.mem_primesLE.mp h.1, not_lt.mp (mt mem_range.mpr h.2)⟩
  exact ⟨fun j ↦ (f j).val, Subtype.val_injective.comp f.injective,
    fun j ↦ (hmem j).1.2, fun j ↦ (hmem j).2, fun j ↦ (hmem j).1.1⟩

end Estimation
end OAI.NumberTheory.Transcendence.MumfordTate.D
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

@[reducible] noncomputable def ec99356_656_1_0 :
    Int → Finset.{0} Nat :=
  fun (e : Int) ↦ Nat.primeFactors (Int.natAbs e)

@[reducible] noncomputable def ec99356_656_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec99356_656_1_6 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec99356_656_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6899))

@[reducible] noncomputable def ec99356_656_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3449))

@[reducible] noncomputable def ec99356_656_1_11 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec99356_656_1_14 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99356_656_1_16 :
    Int → Real :=
  fun (e : Int) ↦ ec99356_656_1_6 (Int.natAbs e)

@[reducible] noncomputable def ec99356_656_1_18 :
    Int → Nat :=
  fun (e : Int) ↦ @Finset.card.{0} Nat (ec99356_656_1_0 e)

@[reducible] noncomputable def ec99356_656_1_21 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec99356_656_1_29 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec99356_656_1_38 :
    Int → Real :=
  fun (e : Int) ↦ ec99356_656_1_6 (ec99356_656_1_18 e)

@[reducible] noncomputable def ec99356_656_1_39 :
    Real :=
  ec99356_656_1_6 ec99356_656_1_11

@[reducible] noncomputable def ec99356_656_1_41 :
    Int → Real :=
  fun (e : Int) ↦ @abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)

@[reducible] noncomputable def ec99356_656_1_47 :
    Int → Nat :=
  fun (e : Int) ↦ @Finset.prod.{0, 0} Nat Nat Nat.instCommMonoid (ec99356_656_1_0 e) fun (p : Nat) ↦ p

@[reducible] noncomputable def ec99356_656_1_69 :
    Int → Real → Real :=
  fun (e : Int) ↦ ec99356_656_1_29 (ec99356_656_1_38 e)

@[reducible] noncomputable def ec99356_656_1_77 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99356_656_1_14)))

@[reducible] noncomputable def ec99356_656_1_78 :
    Int → Real :=
  fun (e : Int) ↦ ec99356_656_1_69 e ec99356_656_1_21

@[reducible] noncomputable def ec99356_656_1_89 :
    Int → Nat :=
  fun (e : Int) ↦ @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat (@CommMonoid.toMonoid.{0} Nat Nat.instCommMonoid)))) ec99356_656_1_11 (ec99356_656_1_18 e)

@[reducible] noncomputable def ec99356_656_1_90 :
    Int → Real :=
  fun (e : Int) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec99356_656_1_39 (ec99356_656_1_18 e)

@[reducible] noncomputable def ec99356_656_1_96 :
    Int → Real :=
  fun (e : Int) ↦ ec99356_656_1_6 (ec99356_656_1_89 e)

@[reducible] noncomputable def ec99356_656_1_99 :
    Real → Real :=
  fun (A : Real) ↦ ec99356_656_1_29 ec99356_656_1_77 A

@[reducible] noncomputable def ec99356_1262_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 299))

@[reducible] noncomputable def ec99356_1262_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

@[reducible] noncomputable def ec99356_1262_1_3 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

@[reducible] noncomputable def ec99356_1262_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

@[reducible] noncomputable def ec99356_1262_1_5 :
    [self : OfNat.{0} Real (nat_lit 0)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec99356_1262_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec99356_1262_1_14 :
    Int → Finset.{0} Nat :=
  fun (e : Int) ↦ Nat.primeFactors (Int.natAbs e)

@[reducible] noncomputable def ec99356_1262_1_15 :
    Nat → Type → Type :=
  fun (n : Nat) ↦ Function.Embedding.{1, 1} (Fin n)

@[reducible] noncomputable def ec99356_1262_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec99356_1262_1_18 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

@[reducible] noncomputable def ec99356_1262_1_19 :
    Real → Real → Prop :=
  @LT.lt.{0} Real Real.instLT

@[reducible] noncomputable def ec99356_1262_1_20 :
    Int → Int → Prop :=
  @Dvd.dvd.{0} Int Int.instDvd

theorem ec99356_1262_1_21 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Prop), @Eq.{1} Nat a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Nat Prop

@[reducible] noncomputable def ec99356_1262_1_25 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec99356_1262_1_27 :
    Nat → Nat → Prop :=
  @LE.le.{0} Nat instLENat

@[reducible] noncomputable def ec99356_1262_1_28 :
    Nat → Int :=
  @Nat.cast.{0} Int instNatCastInt

@[reducible] noncomputable def ec99356_1262_1_29 :
    (n : Nat) → {β δ : Type} → (β → δ) → (Fin n → β) → Fin n → δ :=
  fun (n : Nat) ↦ @Function.comp.{1, 1, 1} (Fin n)

@[reducible] noncomputable def ec99356_1262_1_30 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

@[reducible] noncomputable def ec99356_1262_1_34 :
    (n : Nat) → {β : Type} → FunLike.{1, 1, 1} (Function.Embedding.{1, 1} (Fin n) β) (Fin n) β :=
  fun (n : Nat) ↦ @Function.instFunLikeEmbedding.{1, 1} (Fin n)

@[reducible] noncomputable def ec99356_1262_1_37 :
    Nat → Nat → Prop :=
  fun (n : Nat) ↦ ec99356_1262_1_27 n

@[reducible] noncomputable def ec99356_1262_1_39 :
    Nat → Real :=
  fun (n : Nat) ↦ ec99356_1262_1_25 n

@[reducible] noncomputable def ec99356_1262_1_40 :
    Real → Real → Prop :=
  fun (L : Real) ↦ ec99356_1262_1_18 L

@[reducible] noncomputable def ec99356_1262_1_44 :
    [self : HAdd.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec99356_1262_1_45 :
    (n : Nat) → (Fin n → Nat) → Prop :=
  fun (n : Nat) ↦ @Function.Injective.{1, 1} (Fin n) Nat

@[reducible] noncomputable def ec99356_1262_1_49 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

theorem ec99356_1262_1_56 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

@[reducible] noncomputable def ec99356_1262_1_59 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec99356_1262_1_61 :
    Nat → Nat :=
  fun (n : Nat) ↦ @Fintype.card.{0} (Fin n) (Fin.fintype n)

@[reducible] noncomputable def ec99356_1262_1_62 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

@[reducible] noncomputable def ec99356_1262_1_65 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

@[reducible] noncomputable def ec99356_1262_1_67 :
    Int → Nat :=
  fun (e : Int) ↦ @Finset.card.{0} Nat (ec99356_1262_1_14 e)

@[reducible] noncomputable def ec99356_1262_1_68 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec99356_1262_1_70 :
    Finset.{0} Nat → Finset.{0} Nat → Finset.{0} Nat :=
  @SDiff.sdiff.{0} (Finset.{0} Nat) (@Finset.instSDiff.{0} Nat instDecidableEqNat)

@[reducible] noncomputable def ec99356_1262_1_73 :
    Real :=
  @ec99356_1262_1_5 (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec99356_1262_1_78 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec99356_1262_1_83 :
    AddMonoid.{0} Real :=
  @AddMonoidWithOne.toAddMonoid.{0} Real ec99356_1262_1_62

@[reducible] noncomputable def ec99356_1262_1_97 :
    Real → Real → Prop :=
  @LE.le.{0} Real (@Preorder.toLE.{0} Real ec99356_1262_1_30)

@[reducible] noncomputable def ec99356_1262_1_99 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

@[reducible] noncomputable def ec99356_1262_1_100 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec99356_1262_1_113 :
    Int → Real :=
  fun (e : Int) ↦ ec99356_1262_1_25 (ec99356_1262_1_67 e)

@[reducible] noncomputable def ec99356_1262_1_116 :
    Real :=
  ec99356_1262_1_25 ec99356_1262_1_68

@[reducible] noncomputable def ec99356_1262_1_122 :
    Real :=
  ec99356_1262_1_25 ec99356_1262_1_49

@[reducible] noncomputable def ec99356_1262_1_141 :
    PartialOrder.{0} Real :=
  @SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))

@[reducible] noncomputable def ec99356_1262_1_143 :
    Nat → Real :=
  @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec99356_1262_1_62)

@[reducible] noncomputable def ec99356_1262_1_145 :
    Real → Prop :=
  ec99356_1262_1_19 ec99356_1262_1_73

@[reducible] noncomputable def ec99356_1262_1_169 :
    Finset.{0} Nat → Nat → Prop :=
  @Membership.mem.{0, 0} Nat (Finset.{0} Nat) (@SetLike.instMembership.{0, 0} (Finset.{0} Nat) Nat (@Finset.instSetLike.{0} Nat))

@[reducible] noncomputable def ec99356_1262_1_192 :
    Real → Real :=
  fun (L : Real) ↦ @Max.max.{0} Real Real.instMax (Real.exp L) ec99356_1262_1_73

theorem ec99356_1262_1_195 :
    @CharZero.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec99356_1262_1_3))) :=
  @FloorSemiring.instCharZero.{0} Real ec99356_1262_1_3 Real.partialOrder ec99356_1262_1_65

@[reducible] noncomputable def ec99356_1262_1_207 :
    Nat → Real → Real :=
  fun (n : Nat) ↦ @ec99356_1262_1_44 (@instHAdd.{0} Real Real.instAdd) (ec99356_1262_1_39 n)

@[reducible] noncomputable def ec99356_1262_1_209 :
    Real → Nat :=
  fun (L : Real) ↦ @Nat.ceil.{0} Real Real.semiring Real.partialOrder ec99356_1262_1_65 (Real.exp L)

@[reducible] noncomputable def ec99356_1262_1_214 :
    Real → Prop :=
  ec99356_1262_1_19 ec99356_1262_1_116

@[reducible] noncomputable def ec99356_1262_1_244 :
    Nat → Int → Nat :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_99 n (ec99356_1262_1_67 e)

@[reducible] noncomputable def ec99356_1262_1_247 :
    Int → Nat → Prop :=
  fun (e : Int) ↦ ec99356_1262_1_169 (ec99356_1262_1_14 e)

@[reducible] noncomputable def ec99356_1262_1_255 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Prop :=
  fun (L : Real) ↦ @Function.Injective.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat

@[reducible] noncomputable def ec99356_1262_1_256 :
    Real → Real :=
  fun (L : Real) ↦ ec99356_1262_1_25 (ec99356_1262_1_209 L)

@[reducible] noncomputable def ec99356_1262_1_257 :
    Real → Nat → Prop :=
  fun (L : Real) ↦ ec99356_1262_1_27 (ec99356_1262_1_209 L)

@[reducible] noncomputable def ec99356_1262_1_259 :
    (L : Real) → Function.Embedding.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat → Finset.{0} (Fin (ec99356_1262_1_209 L)) → Finset.{0} Nat :=
  fun (L : Real) ↦ @Finset.map.{0, 0} (Fin (ec99356_1262_1_209 L)) Nat

@[reducible] noncomputable def ec99356_1262_1_260 :
    (L : Real) → (toFun : Fin (ec99356_1262_1_209 L) → Nat) → @Function.Injective.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat toFun → Function.Embedding.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat :=
  fun (L : Real) ↦ @Function.Embedding.mk.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat

@[reducible] noncomputable def ec99356_1262_1_271 :
    Nat → Int → Nat → Prop :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_27 (ec99356_1262_1_244 n e)

@[reducible] noncomputable def ec99356_1262_1_280 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec99356_1262_1_281 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 6) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))

@[reducible] noncomputable def ec99356_1262_1_283 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec99356_1262_1_68)))

@[reducible] noncomputable def ec99356_1262_1_287 :
    Real → Real :=
  fun (L : Real) ↦ ec99356_1262_1_143 (ec99356_1262_1_209 L)

@[reducible] noncomputable def ec99356_1262_1_294 :
    Real → Nat :=
  fun (L : Real) ↦ @Nat.ceil.{0} Real ec99356_1262_1_3 ec99356_1262_1_141 ec99356_1262_1_65 (Real.exp L)

theorem ec99356_1262_1_296 :
    ∀ (n : Nat) (e : Int) {b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec99356_1262_1_207 n (ec99356_1262_1_113 e)) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec99356_1262_1_207 n (ec99356_1262_1_113 e)) c :=
  fun (n : Nat) (e : Int) ↦ @LE.le.trans.{0} Real Real.instPreorder (ec99356_1262_1_207 n (ec99356_1262_1_113 e))

@[reducible] noncomputable def ec99356_1262_1_297 :
    Nat → Int → Real :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_143 (ec99356_1262_1_244 n e)

@[reducible] noncomputable def ec99356_1262_1_315 :
    (L : Real) → Finset.{0} (Fin (ec99356_1262_1_209 L)) :=
  fun (L : Real) ↦ @Finset.univ.{0} (Fin (ec99356_1262_1_209 L)) (Fin.fintype (ec99356_1262_1_209 L))

theorem ec99356_1262_1_320 :
    ∀ {m n : Nat}, Iff (@LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec99356_1262_1_62) m) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec99356_1262_1_62) n)) (@LE.le.{0} Nat instLENat m n) :=
  @Nat.cast_le.{0} Real ec99356_1262_1_62 Real.partialOrder ec99356_1262_1_56 Real.instZeroLEOneClass ec99356_1262_1_195

@[reducible] noncomputable def ec99356_1262_1_328 :
    Real → Real :=
  fun (A : Real) ↦ ec99356_1262_1_100 ec99356_1262_1_283 A

@[reducible] noncomputable def ec99356_1262_1_330 :
    Real → Real :=
  fun (L : Real) ↦ ec99356_1262_1_100 ec99356_1262_1_281 L

@[reducible] noncomputable def ec99356_1262_1_341 :
    Real → Real :=
  fun (L : Real) ↦ Real.exp (ec99356_1262_1_330 L)

@[reducible] noncomputable def ec99356_1262_1_344 :
    Real → Nat :=
  fun (L : Real) ↦ @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec99356_1262_1_209 L) ec99356_1262_1_59

@[reducible] noncomputable def ec99356_1262_1_360 :
    Real → Real :=
  fun (L : Real) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec99356_1262_1_256 L) ec99356_1262_1_59

@[reducible] noncomputable def ec99356_1262_1_387 :
    Real → Real :=
  fun (L : Real) ↦ ec99356_1262_1_143 (ec99356_1262_1_344 L)

@[reducible] noncomputable def ec99356_1262_1_402 :
    Nat → Int → Real :=
  fun (n : Nat) (e : Int) ↦ @ec99356_1262_1_44 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real ec99356_1262_1_83))) (ec99356_1262_1_143 n) (ec99356_1262_1_143 (ec99356_1262_1_67 e))

@[reducible] noncomputable def ec99356_1262_1_437 :
    (L : Real) → Function.Embedding.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat → Fin (ec99356_1262_1_209 L) → Nat :=
  fun (L : Real) ↦ @DFunLike.coe.{1, 1, 1} (Function.Embedding.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat) (Fin (ec99356_1262_1_209 L)) (fun (x : Fin (ec99356_1262_1_209 L)) ↦ Nat) (@Function.instFunLikeEmbedding.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat)

@[reducible] noncomputable def ec99356_1262_1_513 :
    (n : Nat) → Int → Real → (Fin n → Nat) → Prop :=
  fun (n : Nat) (e : Int) (L : Real) (f : Fin n → Nat) ↦ And (ec99356_1262_1_45 n f) (∀ (i : Fin n), And (Nat.Prime (f i)) (And (Not (ec99356_1262_1_20 (ec99356_1262_1_28 (f i)) e)) (And (ec99356_1262_1_40 L (Real.log (ec99356_1262_1_25 (f i)))) (ec99356_1262_1_18 (Real.log (ec99356_1262_1_25 (f i))) (ec99356_1262_1_330 L)))))

@[reducible] noncomputable def ec99356_1262_1_531 :
    (L : Real) → Fin (ec99356_1262_1_209 L) → Prop :=
  fun (L : Real) ↦ @Membership.mem.{0, 0} (Fin (ec99356_1262_1_209 L)) (Finset.{0} (Fin (ec99356_1262_1_209 L))) (@SetLike.instMembership.{0, 0} (Finset.{0} (Fin (ec99356_1262_1_209 L))) (Fin (ec99356_1262_1_209 L)) (@Finset.instSetLike.{0} (Fin (ec99356_1262_1_209 L)))) (ec99356_1262_1_315 L)

@[reducible] noncomputable def ec99356_1262_1_540 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Prop :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) ↦ And (ec99356_1262_1_255 L q) (And (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (And (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_257 L (q j)) (∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_27 (q j) (ec99356_1262_1_344 L))))

@[reducible] noncomputable def ec99356_1262_1_654 :
    Nat → Int → Real :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_402 n e

@[reducible] noncomputable def ec99356_1262_1_655 :
    Nat → Int → Real :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_297 n e

theorem ec99356_1262_1_656 :
    ∀ (n : Nat) (e : Int) {b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec99356_1262_1_207 n (ec99356_1262_1_113 e)) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec99356_1262_1_207 n (ec99356_1262_1_113 e)) c :=
  fun (n : Nat) (e : Int) ↦ @ec99356_1262_1_296 n e

@[reducible] noncomputable def ec99356_1262_1_657 :
    Nat → Int → Nat → Prop :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_271 n e

@[reducible] noncomputable def ec99356_1262_1_658 :
    Nat → Int → Nat :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_244 n e

@[reducible] noncomputable def ec99356_1262_1_659 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → @Function.Injective.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat q → Function.Embedding.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) ↦ ec99356_1262_1_260 L q

@[reducible] noncomputable def ec99356_1262_1_660 :
    (n : Nat) → Int → Real → (Fin n → Nat) → Prop :=
  fun (n : Nat) (e : Int) (L : Real) ↦ ec99356_1262_1_513 n e L

@[reducible] noncomputable def ec99356_1262_1_661 :
    Nat → Int → Nat :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_658 n e

theorem ec99356_1262_1_662 :
    ∀ (n : Nat) (e : Int) {b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec99356_1262_1_207 n (ec99356_1262_1_113 e)) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec99356_1262_1_207 n (ec99356_1262_1_113 e)) c :=
  fun (n : Nat) (e : Int) ↦ @ec99356_1262_1_656 n e

@[reducible] noncomputable def ec99356_1262_1_663 :
    Nat → Int → Nat → Prop :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_657 n e

@[reducible] noncomputable def ec99356_1262_1_664 :
    Nat → Int → Real :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_655 n e

@[reducible] noncomputable def ec99356_1262_1_665 :
    Nat → Int → Real :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_654 n e

@[reducible] noncomputable def ec99356_1262_1_666 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Function.Embedding.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_659 L q hq

@[reducible] noncomputable def ec99356_1262_1_667 :
    (n : Nat) → Int → Real → (Fin n → Nat) → Prop :=
  fun (n : Nat) (e : Int) (L : Real) ↦ ec99356_1262_1_660 n e L

@[reducible] noncomputable def ec99356_1262_1_668 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Fin (ec99356_1262_1_209 L) → Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_437 L (ec99356_1262_1_666 L q hq)

@[reducible] noncomputable def ec99356_1262_1_669 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Finset.{0} Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_259 L (ec99356_1262_1_666 L q hq) (ec99356_1262_1_315 L)

@[reducible] noncomputable def ec99356_1262_1_670 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat → Prop :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_169 (ec99356_1262_1_669 L q hq)

@[reducible] noncomputable def ec99356_1262_1_671 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ @Finset.card.{0} Nat (ec99356_1262_1_669 L q hq)

@[reducible] noncomputable def ec99356_1262_1_672 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Finset.{0} Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_70 (ec99356_1262_1_669 L q hq) (ec99356_1262_1_14 e)

@[reducible] noncomputable def ec99356_1262_1_673 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat → Prop :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_169 (ec99356_1262_1_672 e L q hq)

@[reducible] noncomputable def ec99356_1262_1_674 :
    (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → Fintype.{0} (@Subtype.{1} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Finset.{0} Nat) (@SetLike.instMembership.{0, 0} (Finset.{0} Nat) Nat (@Finset.instSetLike.{0} Nat)) (ec99356_1262_1_672 e L q hq) x) :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ @Finset.Subtype.fintype.{0} Nat (ec99356_1262_1_672 e L q hq)

@[reducible] noncomputable def ec99356_1262_1_675 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ @Finset.card.{0} Nat (ec99356_1262_1_672 e L q hq)

@[reducible] noncomputable def ec99356_1262_1_676 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat → Prop :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (x : Nat) ↦ ec99356_1262_1_673 e L q hq x

@[reducible] noncomputable def ec99356_1262_1_677 :
    (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq) → Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ @Subtype.val.{1} Nat (ec99356_1262_1_676 e L q hq)

@[reducible] noncomputable def ec99356_1262_1_678 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ @Fintype.card.{0} (@Subtype.{1} Nat (ec99356_1262_1_676 e L q hq)) (ec99356_1262_1_674 e L q hq)

@[reducible] noncomputable def ec99356_1262_1_679 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → (Fin n → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ @ec99356_1262_1_29 n (@Subtype.{1} Nat (ec99356_1262_1_676 e L q hq)) Nat (ec99356_1262_1_677 e L q hq)

@[reducible] noncomputable def ec99356_1262_1_680 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_676 e L q hq)) → Fin n → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ @DFunLike.coe.{1, 1, 1} (ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_676 e L q hq))) (Fin n) (fun (x : Fin n) ↦ @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq)) (@ec99356_1262_1_34 n (@Subtype.{1} Nat (ec99356_1262_1_676 e L q hq)))

@[reducible] noncomputable def ec99356_1262_1_681 :
    Nat → Int → Nat :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_661 n e

@[reducible] noncomputable def ec99356_1262_1_682 :
    Nat → Int → Real :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_665 n e

theorem ec99356_1262_1_683 :
    ∀ (n : Nat) (e : Int) {b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec99356_1262_1_207 n (ec99356_1262_1_113 e)) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec99356_1262_1_207 n (ec99356_1262_1_113 e)) c :=
  fun (n : Nat) (e : Int) ↦ @ec99356_1262_1_662 n e

@[reducible] noncomputable def ec99356_1262_1_684 :
    Nat → Int → Nat → Prop :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_663 n e

@[reducible] noncomputable def ec99356_1262_1_685 :
    Nat → Int → Real :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_664 n e

@[reducible] noncomputable def ec99356_1262_1_686 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Finset.{0} Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_669 L q hq

@[reducible] noncomputable def ec99356_1262_1_687 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Fin (ec99356_1262_1_209 L) → Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_668 L q hq

@[reducible] noncomputable def ec99356_1262_1_688 :
    (n : Nat) → Int → Real → (Fin n → Nat) → Prop :=
  fun (n : Nat) (e : Int) (L : Real) ↦ ec99356_1262_1_667 n e L

@[reducible] noncomputable def ec99356_1262_1_689 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat → Prop :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_670 L q hq

@[reducible] noncomputable def ec99356_1262_1_690 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Function.Embedding.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_666 L q hq

@[reducible] noncomputable def ec99356_1262_1_691 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_671 L q hq

@[reducible] noncomputable def ec99356_1262_1_692 :
    (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq) → Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_677 e L q hq

@[reducible] noncomputable def ec99356_1262_1_693 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat → Prop :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_676 e L q hq

@[reducible] noncomputable def ec99356_1262_1_694 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_675 e L q hq

@[reducible] noncomputable def ec99356_1262_1_695 :
    (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → Fintype.{0} (@Subtype.{1} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Finset.{0} Nat) (@SetLike.instMembership.{0, 0} (Finset.{0} Nat) Nat (@Finset.instSetLike.{0} Nat)) (ec99356_1262_1_672 e L q hq) x) :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_674 e L q hq

@[reducible] noncomputable def ec99356_1262_1_696 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_678 e L q hq

@[reducible] noncomputable def ec99356_1262_1_697 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_676 e L q hq)) → Fin n → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_680 n e L q hq

@[reducible] noncomputable def ec99356_1262_1_698 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → (Fin n → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_679 n e L q hq

@[reducible] noncomputable def ec99356_1262_1_699 :
    Nat → Int → Nat → Prop :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_684 n e

@[reducible] noncomputable def ec99356_1262_1_700 :
    Nat → Int → Real :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_685 n e

theorem ec99356_1262_1_701 :
    ∀ (n : Nat) (e : Int) {b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec99356_1262_1_207 n (ec99356_1262_1_113 e)) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec99356_1262_1_207 n (ec99356_1262_1_113 e)) c :=
  fun (n : Nat) (e : Int) ↦ @ec99356_1262_1_683 n e

@[reducible] noncomputable def ec99356_1262_1_702 :
    Nat → Int → Nat :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_681 n e

@[reducible] noncomputable def ec99356_1262_1_703 :
    Nat → Int → Real :=
  fun (n : Nat) (e : Int) ↦ ec99356_1262_1_682 n e

@[reducible] noncomputable def ec99356_1262_1_704 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Finset.{0} Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_686 L q hq

@[reducible] noncomputable def ec99356_1262_1_705 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Function.Embedding.{1, 1} (Fin (ec99356_1262_1_209 L)) Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_690 L q hq

@[reducible] noncomputable def ec99356_1262_1_706 :
    (n : Nat) → Int → Real → (Fin n → Nat) → Prop :=
  fun (n : Nat) (e : Int) (L : Real) ↦ ec99356_1262_1_688 n e L

@[reducible] noncomputable def ec99356_1262_1_707 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Fin (ec99356_1262_1_209 L) → Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_687 L q hq

@[reducible] noncomputable def ec99356_1262_1_708 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat → Prop :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_689 L q hq

@[reducible] noncomputable def ec99356_1262_1_709 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_691 L q hq

@[reducible] noncomputable def ec99356_1262_1_710 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat → Prop :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_693 e L q hq

@[reducible] noncomputable def ec99356_1262_1_711 :
    (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → Fintype.{0} (@Subtype.{1} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Finset.{0} Nat) (@SetLike.instMembership.{0, 0} (Finset.{0} Nat) Nat (@Finset.instSetLike.{0} Nat)) (ec99356_1262_1_672 e L q hq) x) :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_695 e L q hq

@[reducible] noncomputable def ec99356_1262_1_712 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_694 e L q hq

@[reducible] noncomputable def ec99356_1262_1_713 :
    (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq) → Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_692 e L q hq

@[reducible] noncomputable def ec99356_1262_1_714 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_696 e L q hq

@[reducible] noncomputable def ec99356_1262_1_715 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_676 e L q hq)) → Fin n → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_697 n e L q hq

@[reducible] noncomputable def ec99356_1262_1_716 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → (Fin n → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_698 n e L q hq

@[reducible] noncomputable def ec99356_1262_1_717 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat → Prop :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_708 L q hq

@[reducible] noncomputable def ec99356_1262_1_718 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Fin (ec99356_1262_1_209 L) → Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_707 L q hq

@[reducible] noncomputable def ec99356_1262_1_719 :
    (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq) → Nat :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_713 e L q hq

@[reducible] noncomputable def ec99356_1262_1_720 :
    Int → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Nat → Prop :=
  fun (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_710 e L q hq

@[reducible] noncomputable def ec99356_1262_1_721 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) ↦ ec99356_1262_1_715 n e L q hq f

@[reducible] noncomputable def ec99356_1262_1_722 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) ↦ ec99356_1262_1_716 n e L q hq (ec99356_1262_1_721 n e L q hq f)

@[reducible] noncomputable def ec99356_1262_1_723 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Fin (ec99356_1262_1_209 L) → Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_718 L q hq

@[reducible] noncomputable def ec99356_1262_1_724 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_722 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_725 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → @Subtype.{1} Nat (ec99356_1262_1_676 e L q hq) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_721 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_726 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Real :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ Real.log (ec99356_1262_1_25 (ec99356_1262_1_724 n e L q hq f i))

@[reducible] noncomputable def ec99356_1262_1_727 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_719 e L q hq (ec99356_1262_1_725 n e L q hq f i)

theorem ec99356_1262_1_728 :
    ∀ (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) {a₂ : Nat} (f_1 : Nat → Prop), @Eq.{1} Nat (ec99356_1262_1_727 n e L q hq f i) a₂ → @Eq.{1} Prop (f_1 (ec99356_1262_1_727 n e L q hq f i)) (f_1 a₂) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ @ec99356_1262_1_21 (ec99356_1262_1_727 n e L q hq f i)

@[reducible] noncomputable def ec99356_1262_1_729 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Real :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ Real.log (ec99356_1262_1_25 (ec99356_1262_1_727 n e L q hq f i))

@[reducible] noncomputable def ec99356_1262_1_730 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Fin (ec99356_1262_1_209 L) → Prop :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (a : Fin (ec99356_1262_1_209 L)) ↦ And (ec99356_1262_1_531 L a) (@Eq.{1} Nat (ec99356_1262_1_723 L q hq a) (ec99356_1262_1_727 n e L q hq f i))

@[reducible] noncomputable def ec99356_1262_1_731 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Real :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_729 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_732 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_727 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_733 :
    (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → ec99356_1262_1_255 L q → Fin (ec99356_1262_1_209 L) → Nat :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) ↦ ec99356_1262_1_723 L q hq

@[reducible] noncomputable def ec99356_1262_1_734 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Fin (ec99356_1262_1_209 L) → Prop :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_730 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_735 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_727 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_736 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Real :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_729 n e L q hq f i

theorem ec99356_1262_1_737 :
    ∀ (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) {a₂ : Nat} (f_1 : Nat → Prop), @Eq.{1} Nat (ec99356_1262_1_727 n e L q hq f i) a₂ → @Eq.{1} Prop (f_1 (ec99356_1262_1_727 n e L q hq f i)) (f_1 a₂) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ @ec99356_1262_1_728 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_738 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Real :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_736 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_739 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_735 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_740 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Real :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_143 (q j)

@[reducible] noncomputable def ec99356_1262_1_741 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Int :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_28 (q j)

@[reducible] noncomputable def ec99356_1262_1_742 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Real :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_25 (q j)

@[reducible] noncomputable def ec99356_1262_1_743 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Real :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ Real.log (ec99356_1262_1_742 L q j)

@[reducible] noncomputable def ec99356_1262_1_744 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_735 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_745 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Real :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_736 n e L q hq f i

theorem ec99356_1262_1_746 :
    ∀ (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)) (f_1 : Nat → Prop), @Eq.{1} Nat (ec99356_1262_1_727 n e L q hq f i) (q j) → @Eq.{1} Prop (f_1 (ec99356_1262_1_727 n e L q hq f i)) (f_1 (q j)) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)) ↦ @ec99356_1262_1_737 n e L q hq f i (q j)

theorem ec99356_1262_1_747 :
    ∀ (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)), @Eq.{1} Nat (q j) (ec99356_1262_1_744 n e L q hq f i) → @Eq.{1} Nat (ec99356_1262_1_744 n e L q hq f i) (q j) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)) ↦ @Eq.symm.{1} Nat (q j) (ec99356_1262_1_744 n e L q hq f i)

theorem ec99356_1262_1_748 :
    ∀ (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat), (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) → ∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_145 (ec99356_1262_1_742 L q j) :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq' : ∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (j : Fin (ec99356_1262_1_209 L)) ↦ @cast.{0} (@LT.lt.{0} Nat instLTNat ec99356_1262_1_68 (q j)) (ec99356_1262_1_145 (ec99356_1262_1_742 L q j)) (@Eq.symm.{1} Prop (ec99356_1262_1_145 (ec99356_1262_1_742 L q j)) (@LT.lt.{0} Nat instLTNat ec99356_1262_1_68 (q j)) (@Eq.trans.{1} Prop (ec99356_1262_1_145 (ec99356_1262_1_742 L q j)) (ec99356_1262_1_214 (ec99356_1262_1_742 L q j)) (@LT.lt.{0} Nat instLTNat ec99356_1262_1_68 (q j)) (@congrFun'.{1, 1} Real Prop ec99356_1262_1_145 ec99356_1262_1_214 (@congrArg.{1, 1} Real (Real → Prop) ec99356_1262_1_73 ec99356_1262_1_116 ec99356_1262_1_19 (@Eq.symm.{1} Real (ec99356_1262_1_143 ec99356_1262_1_68) (@ec99356_1262_1_5 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real ec99356_1262_1_83))))) (@Nat.cast_zero.{0} Real ec99356_1262_1_62))) (ec99356_1262_1_742 L q j)) (@Nat.cast_lt._simp_1.{0} Real ec99356_1262_1_62 Real.partialOrder ec99356_1262_1_56 Real.instZeroLEOneClass ec99356_1262_1_195 ec99356_1262_1_68 (q j)))) (@Nat.Prime.pos (q j) (hq' j))

@[reducible] noncomputable def ec99356_1262_1_749 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_744 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_750 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Real :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_745 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_751 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Int :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_741 L q j

@[reducible] noncomputable def ec99356_1262_1_752 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Real :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_742 L q j

@[reducible] noncomputable def ec99356_1262_1_753 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Real :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_743 L q j

@[reducible] noncomputable def ec99356_1262_1_754 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Real :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_740 L q j

theorem ec99356_1262_1_755 :
    ∀ (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat), (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) → ∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_145 (ec99356_1262_1_742 L q j) :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq' : ∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_748 L q hq' j

@[reducible] noncomputable def ec99356_1262_1_756 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_744 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_757 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Real :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_745 n e L q hq f i

theorem ec99356_1262_1_758 :
    ∀ (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)), @Eq.{1} Nat (q j) (ec99356_1262_1_744 n e L q hq f i) → @Eq.{1} Nat (ec99356_1262_1_744 n e L q hq f i) (q j) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_747 n e L q hq f i j

theorem ec99356_1262_1_759 :
    ∀ (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)) (f_1 : Nat → Prop), @Eq.{1} Nat (ec99356_1262_1_727 n e L q hq f i) (q j) → @Eq.{1} Prop (f_1 (ec99356_1262_1_727 n e L q hq f i)) (f_1 (q j)) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_746 n e L q hq f i j

@[reducible] noncomputable def ec99356_1262_1_760 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Real :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_754 L q j

@[reducible] noncomputable def ec99356_1262_1_761 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Int :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_751 L q j

@[reducible] noncomputable def ec99356_1262_1_762 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Real :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_752 L q j

@[reducible] noncomputable def ec99356_1262_1_763 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Real :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_753 L q j

theorem ec99356_1262_1_764 :
    ∀ (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat), (∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) → ∀ (j : Fin (ec99356_1262_1_209 L)), ec99356_1262_1_145 (ec99356_1262_1_742 L q j) :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq' : ∀ (j : Fin (ec99356_1262_1_209 L)), Nat.Prime (q j)) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_755 L q hq' j

@[reducible] noncomputable def ec99356_1262_1_765 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Nat :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_756 n e L q hq f i

@[reducible] noncomputable def ec99356_1262_1_766 :
    (n : Nat) → (e : Int) → (L : Real) → (q : Fin (ec99356_1262_1_209 L) → Nat) → (hq : ec99356_1262_1_255 L q) → ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq)) → Fin n → Real :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) ↦ ec99356_1262_1_757 n e L q hq f i

theorem ec99356_1262_1_767 :
    ∀ (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)) (f_1 : Nat → Prop), @Eq.{1} Nat (ec99356_1262_1_727 n e L q hq f i) (q j) → @Eq.{1} Prop (f_1 (ec99356_1262_1_727 n e L q hq f i)) (f_1 (q j)) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_759 n e L q hq f i j

theorem ec99356_1262_1_768 :
    ∀ (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)), @Eq.{1} Nat (q j) (ec99356_1262_1_756 n e L q hq f i) → @Eq.{1} Nat (ec99356_1262_1_744 n e L q hq f i) (q j) :=
  fun (n : Nat) (e : Int) (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (hq : ec99356_1262_1_255 L q) (f : ec99356_1262_1_15 n (@Subtype.{1} Nat (ec99356_1262_1_710 e L q hq))) (i : Fin n) (j : Fin (ec99356_1262_1_209 L)) (heq : @Eq.{1} Nat (q j) (ec99356_1262_1_756 n e L q hq f i)) ↦ ec99356_1262_1_758 n e L q hq f i j heq

@[reducible] noncomputable def ec99356_1262_1_769 :
    Nat → Real :=
  fun (_a : Nat) ↦ Real.log (ec99356_1262_1_25 _a)

@[reducible] noncomputable def ec99356_1262_1_770 :
    (L : Real) → (Fin (ec99356_1262_1_209 L) → Nat) → Fin (ec99356_1262_1_209 L) → Int :=
  fun (L : Real) (q : Fin (ec99356_1262_1_209 L) → Nat) (j : Fin (ec99356_1262_1_209 L)) ↦ ec99356_1262_1_761 L q j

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

@[reducible] noncomputable def ec56481_1645_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec56481_1645_1_1 :
    Real → Real :=
  @Neg.neg.{0} Real Real.instNeg

@[reducible] noncomputable def ec56481_1645_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10737417601023999))

@[reducible] noncomputable def ec56481_1645_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383))

@[reducible] noncomputable def ec56481_1645_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec56481_1645_1_9 :
    Nat → Real → Real :=
  @Nat.iterate.{1} Real Real.exp

@[reducible] noncomputable def ec56481_1645_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10737417601023974))

@[reducible] noncomputable def ec56481_1645_1_11 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

@[reducible] noncomputable def ec56481_1645_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec56481_1645_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 14745574))

@[reducible] noncomputable def ec56481_1645_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182399))

@[reducible] noncomputable def ec56481_1645_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107374176010238031985720319))

@[reducible] noncomputable def ec56481_1645_1_18 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

@[reducible] noncomputable def ec56481_1645_1_21 :
    Nat → Real :=
  fun (ℓ : Nat) ↦ @Nat.cast.{0} Real Real.instNatCast ℓ

@[reducible] noncomputable def ec56481_1645_1_24 :
    Real → Real :=
  @abs.{0} Real Real.lattice Real.instAddGroup

@[reducible] noncomputable def ec56481_1645_1_32 :
    Nat → Real :=
  fun (ℓ : Nat) ↦ Real.log (ec56481_1645_1_21 ℓ)

@[reducible] noncomputable def ec56481_1645_1_37 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec56481_1645_1_39 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec56481_1645_1_41 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec56481_1645_1_47 :
    Int → Int → Int :=
  @HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub)

@[reducible] noncomputable def ec56481_1645_1_51 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec56481_1645_1_128 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388))))))

@[reducible] noncomputable def ec56481_1645_1_129 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397))))))

@[reducible] noncomputable def ec56481_1645_1_131 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec56481_1645_1_142 :
    Real :=
  ec56481_1645_1_1 ec56481_1645_1_129

@[reducible] noncomputable def ec56481_1645_1_143 :
    Real :=
  ec56481_1645_1_1 ec56481_1645_1_128

@[reducible] noncomputable def ec56481_1645_1_178 :
    Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec56481_1645_1_131

@[reducible] noncomputable def ec56481_1645_1_210 :
    Real :=
  ec56481_1645_1_178 ec56481_1645_1_39

@[reducible] noncomputable def ec56481_1645_1_214 :
    Real :=
  ec56481_1645_1_178 ec56481_1645_1_37

theorem ec56481_1975_1_1 :
    ∀ {a b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec56481_1975_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6527285599))

@[reducible] noncomputable def ec56481_1975_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4949999))

theorem ec56481_1975_1_5 :
    ∀ {a b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_right.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec56481_1975_1_6 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 4)] → OfNat.{0} Real (nat_lit 4) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 4)

@[reducible] noncomputable def ec56481_1975_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec56481_1975_1_9 :
    [self : OfNat.{0} Real (nat_lit 1000)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1000)

theorem ec56481_1975_1_10 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring

theorem ec56481_1975_1_11 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec56481_1975_1_13 :
    [self : OfNat.{0} Real (nat_lit 0)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec56481_1975_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65534))

@[reducible] noncomputable def ec56481_1975_1_15 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

theorem ec56481_1975_1_17 :
    ∀ (b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec56481_1975_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

theorem ec56481_1975_1_19 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

theorem ec56481_1975_1_20 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec56481_1975_1_21 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

theorem ec56481_1975_1_22 :
    @Eq.{1} Nat (nat_lit 4) (nat_lit 4) :=
  @Eq.refl.{1} Nat (nat_lit 4)

theorem ec56481_1975_1_24 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

theorem ec56481_1975_1_25 :
    ∀ {a₃ b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₃ b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) a₃) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_left.{0} Real Real.instCommSemiring

theorem ec56481_1975_1_26 :
    ∀ {a₁ a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) d :=
  @Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec56481_1975_1_28 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec56481_1975_1_30 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

@[reducible] noncomputable def ec56481_1975_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

theorem ec56481_1975_1_32 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec56481_1975_1_33 :
    [self : OfNat.{0} Real (nat_lit 4)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4)

@[reducible] noncomputable def ec56481_1975_1_34 :
    [Pow.{0, 0} Real Nat] → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec56481_1975_1_36 :
    [self : HAdd.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec56481_1975_1_40 :
    [Nat.AtLeastTwo (nat_lit 4)] → OfNat.{0} Real (nat_lit 4) :=
  @ec56481_1975_1_6 Real.instNatCast

@[reducible] noncomputable def ec56481_1975_1_41 :
    [self : HMul.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec56481_1975_1_43 :
    [Nat.AtLeastTwo (nat_lit 1000)] → OfNat.{0} Real (nat_lit 1000) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast

@[reducible] noncomputable def ec56481_1975_1_44 :
    [self : HPow.{0, 0, 0} Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec56481_1975_1_47 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec56481_1975_1_15

@[reducible] noncomputable def ec56481_1975_1_49 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec56481_1975_1_51 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

@[reducible] noncomputable def ec56481_1975_1_53 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec56481_1975_1_21

@[reducible] noncomputable def ec56481_1975_1_56 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec56481_1975_1_57 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

@[reducible] noncomputable def ec56481_1975_1_60 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec56481_1975_1_61 :
    Real :=
  @ec56481_1975_1_13 (@Zero.toOfNat0.{0} Real Real.instZero)

theorem ec56481_1975_1_64 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec56481_1975_1_57) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec56481_1975_1_57 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec56481_1975_1_57

@[reducible] noncomputable def ec56481_1975_1_65 :
    Real → Real → Real :=
  @ec56481_1975_1_41 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec56481_1975_1_71 :
    Real → Real → Real :=
  @ec56481_1975_1_36 (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec56481_1975_1_73 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec56481_1975_1_53

@[reducible] noncomputable def ec56481_1975_1_79 :
    Real :=
  @ec56481_1975_1_33 (@ec56481_1975_1_40 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

@[reducible] noncomputable def ec56481_1975_1_90 :
    Real → Real → Real :=
  @ec56481_1975_1_41 (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup))

@[reducible] noncomputable def ec56481_1975_1_91 :
    Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec56481_1975_1_95 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec56481_1975_1_15))

@[reducible] noncomputable def ec56481_1975_1_96 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec56481_1975_1_73

@[reducible] noncomputable def ec56481_1975_1_97 :
    Real → Nat :=
  @Nat.ceil.{0} Real Real.semiring Real.partialOrder ec56481_1975_1_51

@[reducible] noncomputable def ec56481_1975_1_100 :
    Real :=
  @NNRat.rawCast.{0} Real ec56481_1975_1_53 (nat_lit 1) (nat_lit 4)

@[reducible] noncomputable def ec56481_1975_1_112 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec56481_1975_1_95

theorem ec56481_1975_1_116 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec56481_1975_1_95 (@Nat.rawCast.{0} Real ec56481_1975_1_95 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec56481_1975_1_95

@[reducible] noncomputable def ec56481_1975_1_125 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

theorem ec56481_1975_1_126 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec56481_1975_1_95 (@Nat.rawCast.{0} Real ec56481_1975_1_95 (nat_lit 1)) (nat_lit 1) :=
  ec56481_1975_1_116 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_127 :
    Real :=
  @ec56481_1975_1_13 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec56481_1975_1_15)))

@[reducible] noncomputable def ec56481_1975_1_128 :
    Real :=
  ec56481_1975_1_112 (nat_lit 4)

theorem ec56481_1975_1_129 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec56481_1975_1_95 (@Nat.rawCast.{0} Real ec56481_1975_1_95 (nat_lit 4)) (nat_lit 4) :=
  ec56481_1975_1_116 (nat_lit 4)

@[reducible] noncomputable def ec56481_1975_1_130 :
    Real :=
  ec56481_1975_1_112 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_131 :
    Real :=
  @Nat.rawCast.{0} Real ec56481_1975_1_96 (nat_lit 1)

@[reducible] noncomputable def ec56481_1975_1_137 :
    Real → Real → Real :=
  @ec56481_1975_1_41 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec56481_1975_1_47))

@[reducible] noncomputable def ec56481_1975_1_141 :
    Real → Real → Real :=
  @ec56481_1975_1_36 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec56481_1975_1_47))

theorem ec56481_1975_1_144 :
    @Eq.{1} Nat ec56481_1975_1_125 ec56481_1975_1_125 :=
  @rfl.{1} Nat ec56481_1975_1_125

theorem ec56481_1975_1_151 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec56481_1975_1_128 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec56481_1975_1_128) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec56481_1975_1_25 ec56481_1975_1_128

@[reducible] noncomputable def ec56481_1975_1_152 :
    Real → Nat → Real :=
  @ec56481_1975_1_44 (@ec56481_1975_1_34 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec56481_1975_1_15))))

theorem ec56481_1975_1_160 :
    @Eq.{1} (Real → Real → Real) ec56481_1975_1_137 ec56481_1975_1_137 :=
  @Eq.refl.{1} (Real → Real → Real) ec56481_1975_1_137

theorem ec56481_1975_1_161 :
    @Eq.{1} Real (@ec56481_1975_1_33 (@ec56481_1975_1_6 (@AddMonoidWithOne.toNatCast.{0} Real ec56481_1975_1_57) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 2)))) (@ec56481_1975_1_33 (@ec56481_1975_1_6 (@AddMonoidWithOne.toNatCast.{0} Real ec56481_1975_1_57) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 2)))) :=
  @Eq.refl.{1} Real (@ec56481_1975_1_33 (@ec56481_1975_1_6 (@AddMonoidWithOne.toNatCast.{0} Real ec56481_1975_1_57) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 2))))

theorem ec56481_1975_1_162 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec56481_1975_1_137 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec56481_1975_1_15)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec56481_1975_1_15))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec56481_1975_1_15))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec56481_1975_1_15))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec56481_1975_1_15))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec56481_1975_1_15 ec56481_1975_1_137

@[reducible] noncomputable def ec56481_1975_1_164 :
    Real :=
  @ec56481_1975_1_9 (@ec56481_1975_1_43 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec56481_1975_1_166 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec56481_1975_1_171 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 400) (@instOfNatAtLeastTwo.{0} Real (nat_lit 400) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 399) (instOfNatNat (nat_lit 399))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))))))

@[reducible] noncomputable def ec56481_1975_1_172 :
    Real :=
  @ec56481_1975_1_33 (@ec56481_1975_1_40 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec56481_1975_1_182 :
    Real :=
  @Neg.neg.{0} Real Real.instNeg ec56481_1975_1_171

@[reducible] noncomputable def ec56481_1975_1_183 :
    Real :=
  @Inv.inv.{0} Real Real.instInv ec56481_1975_1_172

@[reducible] noncomputable def ec56481_1975_1_198 :
    Real → Real :=
  ec56481_1975_1_137 ec56481_1975_1_128

@[reducible] noncomputable def ec56481_1975_1_206 :
    Real → Real :=
  ec56481_1975_1_65 ec56481_1975_1_164

theorem ec56481_1975_1_216 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec56481_1975_1_130 ec56481_1975_1_130 → @Eq.{1} Prop (f ec56481_1975_1_130) (f ec56481_1975_1_130) :=
  @ec56481_1975_1_19 ec56481_1975_1_130 ec56481_1975_1_130

@[reducible] noncomputable def ec56481_1975_1_219 :
    Real → Real :=
  ec56481_1975_1_90 ec56481_1975_1_164

@[reducible] noncomputable def ec56481_1975_1_228 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec56481_1975_1_53))))) ec56481_1975_1_128

@[reducible] noncomputable def ec56481_1975_1_241 :
    Nat → Real :=
  @ec56481_1975_1_44 (@ec56481_1975_1_34 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec56481_1975_1_166

theorem ec56481_1975_1_252 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec56481_1975_1_73 ec56481_1975_1_128 (nat_lit 4) (nat_lit 1) :=
  @Mathlib.Meta.NormNum.IsNat.to_isNNRat.{0} Real ec56481_1975_1_73 ec56481_1975_1_128 (nat_lit 4) ec56481_1975_1_129

@[reducible] noncomputable def ec56481_1975_1_253 :
    Real :=
  ec56481_1975_1_198 ec56481_1975_1_100

@[reducible] noncomputable def ec56481_1975_1_255 :
    Real :=
  ec56481_1975_1_141 ec56481_1975_1_100 ec56481_1975_1_127

@[reducible] noncomputable def ec56481_1975_1_264 :
    Real :=
  ec56481_1975_1_241 ec56481_1975_1_49

@[reducible] noncomputable def ec56481_1975_1_265 :
    Real :=
  ec56481_1975_1_241 ec56481_1975_1_56

@[reducible] noncomputable def ec56481_1975_1_276 :
    Real :=
  ec56481_1975_1_141 ec56481_1975_1_128 ec56481_1975_1_127

theorem ec56481_1975_1_281 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec56481_1975_1_128 ec56481_1975_1_130) ec56481_1975_1_128 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec56481_1975_1_128 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec56481_1975_1_130)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec56481_1975_1_128) :=
  @ec56481_1975_1_5 ec56481_1975_1_128 ec56481_1975_1_130 ec56481_1975_1_128

theorem ec56481_1975_1_288 :
    @Eq.{1} Real ec56481_1975_1_130 ec56481_1975_1_130 :=
  @Eq.symm.{1} Real ec56481_1975_1_130 ec56481_1975_1_130 (@rfl.{1} Real ec56481_1975_1_130)

theorem ec56481_1975_1_359 :
    @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec56481_1975_1_53) (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec56481_1975_1_53))))) ec56481_1975_1_128) (nat_lit 1) (Nat.succ (nat_lit 3)) :=
  @Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec56481_1975_1_53 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder ec56481_1975_1_51) ec56481_1975_1_128 (nat_lit 3) (nat_lit 1) ec56481_1975_1_252

theorem ec56481_1975_1_442 :
    @Eq.{1} Real (ec56481_1975_1_198 ec56481_1975_1_130) (@Nat.rawCast.{0} Real ec56481_1975_1_95 (nat_lit 4)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec56481_1975_1_198 ec56481_1975_1_130) (nat_lit 4) ec56481_1975_1_95 (@ec56481_1975_1_162 ec56481_1975_1_128 ec56481_1975_1_130 (nat_lit 4) (nat_lit 1) (nat_lit 4) ec56481_1975_1_160 ec56481_1975_1_129 ec56481_1975_1_126 ec56481_1975_1_22)

theorem ec56481_2270_1_0 :
    ∀ {a₁ a₂ : Int} (f : Int → Prop), @Eq.{1} Int a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Int Prop

@[reducible] noncomputable def ec56481_2270_1_1 :
    SubNegMonoid.{0} Int :=
  @AddGroup.toSubNegMonoid.{0} Int Int.instAddGroup

@[reducible] noncomputable def ec56481_2270_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2549759999))

@[reducible] noncomputable def ec56481_2270_1_4 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec56481_2270_1_5 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

@[reducible] noncomputable def ec56481_2270_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec56481_2270_1_8 :
    Nat → Int :=
  @Nat.cast.{0} Int instNatCastInt

@[reducible] noncomputable def ec56481_2270_1_10 :
    Int → Int → Prop :=
  @Dvd.dvd.{0} Int Int.instDvd

@[reducible] noncomputable def ec56481_2270_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec56481_2270_1_12 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

@[reducible] noncomputable def ec56481_2270_1_13 :
    Real → Real :=
  @Neg.neg.{0} Real Real.instNeg

@[reducible] noncomputable def ec56481_2270_1_15 :
    Real → Real :=
  @abs.{0} Real Real.lattice Real.instAddGroup

@[reducible] noncomputable def ec56481_2270_1_16 :
    [self : HSub.{0, 0, 0} Int Int Int] → Int → Int → Int :=
  @HSub.hSub.{0, 0, 0} Int Int Int

@[reducible] noncomputable def ec56481_2270_1_26 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec56481_2270_1_27 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec56481_2270_1_31 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec56481_2270_1_32 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))

@[reducible] noncomputable def ec56481_2270_1_35 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec56481_2270_1_40 :
    Int → Int → Int :=
  @ec56481_2270_1_16 (@instHSub.{0} Int Int.instSub)

@[reducible] noncomputable def ec56481_2270_1_41 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec56481_2270_1_50 :
    Int → Nat → Int :=
  @HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid)))

@[reducible] noncomputable def ec56481_2270_1_55 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@Zero.toOfNat0.{0} Int (@AddZero.toZero.{0} Int (@AddZeroClass.toAddZero.{0} Int (@AddMonoid.toAddZeroClass.{0} Int (@SubNegMonoid.toAddMonoid.{0} Int ec56481_2270_1_1)))))

@[reducible] noncomputable def ec56481_2270_1_60 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec56481_2270_1_32 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397))))))

@[reducible] noncomputable def ec56481_2270_1_61 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec56481_2270_1_62 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 400) (@instOfNatAtLeastTwo.{0} Real (nat_lit 400) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 399) (instOfNatNat (nat_lit 399))) (@Nat.instNeZeroSucc ec56481_2270_1_32)))

@[reducible] noncomputable def ec56481_2270_1_63 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 6) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec56481_2270_1_31 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))

@[reducible] noncomputable def ec56481_2270_1_69 :
    Real :=
  ec56481_2270_1_13 ec56481_2270_1_62

@[reducible] noncomputable def ec56481_2270_1_70 :
    Real :=
  ec56481_2270_1_13 ec56481_2270_1_60

@[reducible] noncomputable def ec56481_2270_1_85 :
    Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec56481_2270_1_61

@[reducible] noncomputable def ec56481_2270_1_114 :
    Real :=
  ec56481_2270_1_85 ec56481_2270_1_31

@[reducible] noncomputable def ec56481_2270_1_115 :
    Real :=
  ec56481_2270_1_85 ec56481_2270_1_27

namespace Labels

variable {g}

section

@[reducible] noncomputable def ec56481_3462_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12749))

@[reducible] noncomputable def ec56481_3462_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 383))

@[reducible] noncomputable def ec56481_3462_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec56481_3462_1_11 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec56481_3462_1_14 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec56481_3462_1_16 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec56481_3462_1_30 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec56481_3462_1_38 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec56481_3462_1_66 :
    Real :=
  ec56481_3462_1_30 ec56481_3462_1_38 ec56481_3462_1_11

@[reducible] noncomputable def ec56481_4011_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec56481_4011_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12671))

@[reducible] noncomputable def ec56481_4011_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 420749))

@[reducible] noncomputable def ec56481_4011_1_5 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec56481_4011_1_12 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec56481_4011_1_15 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec56481_4011_1_20 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec56481_4011_1_34 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec56481_4011_1_40 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec56481_4011_1_70 :
    Real :=
  ec56481_4011_1_34 ec56481_4011_1_40 ec56481_4011_1_12

@[reducible] noncomputable def ec56481_4104_1_0 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

@[reducible] noncomputable def ec56481_4104_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec56481_4104_1_12 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

@[reducible] noncomputable def ec56481_4104_1_14 :
    Real → Real :=
  @abs.{0} Real Real.lattice Real.instAddGroup

@[reducible] noncomputable def ec56481_4104_1_35 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec56481_4104_1_46 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec56481_4104_1_61 :
    Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

end

end Labels

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding masks by padded lists

At the target, multiply every mask on the left by the elements of the
padding list. At a helper, first take a small representative modulo
`ℓ^s`. This encoding preserves approximate matches. For a product of
masks the chosen representative may differ from the product of the two
representatives. The padding list supplies a transport between congruent
small representatives in both directions.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

variable {L : ℝ}

@[reducible] noncomputable def ec69537_1574_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 98303999))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open Real

variable {L f : ℝ}

@[reducible] noncomputable def ec82752_1634_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec82752_1634_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799))

@[reducible] noncomputable def ec82752_1634_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 149))

@[reducible] noncomputable def ec82752_1634_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4095))

@[reducible] noncomputable def ec82752_1634_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec82752_1634_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31512985599))

@[reducible] noncomputable def ec82752_1634_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec82752_1634_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63025970899))

@[reducible] noncomputable def ec82752_1634_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639999))

theorem ec82752_1634_1_33 :
    ∀ {f g : Int → Int}, @Eq.{1} (Int → Int) f g → ∀ (a : Int), @Eq.{1} Int (f a) (g a) :=
  @congrFun'.{1, 1} Int Int

@[reducible] noncomputable def ec82752_1634_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec82752_1634_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec82752_1634_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec82752_1634_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec82752_1634_1_42 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec82752_1634_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

@[reducible] noncomputable def ec82752_1634_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec82752_1634_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 249))

@[reducible] noncomputable def ec82752_1634_1_50 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec82752_1634_1_55 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 38399))

@[reducible] noncomputable def ec82752_1634_1_57 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec82752_1634_1_58 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

theorem ec82752_1634_1_75 :
    ∀ {a₁ a₂ : Int} (f : Int → Int → Int), @Eq.{1} Int a₁ a₂ → @Eq.{1} (Int → Int) (f a₁) (f a₂) :=
  @congrArg.{1, 1} Int (Int → Int)

@[reducible] noncomputable def ec82752_1634_1_151 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real Real.lattice))

theorem ec82752_1634_1_167 :
    ∀ {α : Type} {t e : α}, @Eq.{1} α (@ite.{1} α True instDecidableTrue t e) t :=
  @if_pos.{1} True instDecidableTrue (@of_eq_true True (@Eq.refl.{1} Prop True))

theorem ec82752_2503_1_7 :
    ∀ {f g : Int → Int}, @Eq.{1} (Int → Int) f g → ∀ (a : Int), @Eq.{1} Int (f a) (g a) :=
  @congrFun'.{1, 1} Int Int

@[reducible] noncomputable def ec82752_2503_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

theorem ec82752_2503_1_13 :
    ∀ {f g : Real → Prop}, @Eq.{1} (Real → Prop) f g → ∀ (a : Real), @Eq.{1} Prop (f a) (g a) :=
  @congrFun'.{1, 1} Real Prop

@[reducible] noncomputable def ec82752_2503_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

theorem ec82752_2503_1_23 :
    ∀ {a₁ a₂ : Int} (f : Int → Prop), @Eq.{1} Int a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Int Prop

@[reducible] noncomputable def ec82752_2503_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

theorem ec82752_2503_1_34 :
    ∀ {a₁ a₂ : Int} (f : Int → Int → Int), @Eq.{1} Int a₁ a₂ → @Eq.{1} (Int → Int) (f a₁) (f a₂) :=
  @congrArg.{1, 1} Int (Int → Int)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_DigitScales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The digit-scale interface

Internal form after extracting a common exceptional polynomial and a
fixed digit format on a hypothetical unbounded set.

We choose finite-obstruction parameters such as degree, radius and
saving factors in terms of `s`, `E`, `u` and `#α`, before the number
of variables, degree of `q`, weight bound factor `K`, etc. In
contrast the obstruction *list length* can depend on those data.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

/-- Prescribed factors `q` (with total degree used in the translation costs)
and weight budgets `K` for residuals. -/
structure Plan (σ α : Type) where
  q : α → MvPolynomial σ ℤ
  K : α → ℝ
  K_nn : ∀ a, 0 ≤ K a

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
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

open OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

variable {σ α : Type}

/-- Column order. -/
def J (u : ℝ) (T : ℕ) : ℕ := ⌊2 * u * T⌋₊

namespace Plan

variable (g : Plan σ α)

def L (T j : ℕ) (a : α) : ℕ := ⌈g.K a * T + 2 * j * (g.q a).totalDegree⌉₊ + j

end Plan

open scoped NNReal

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

@[reducible] noncomputable def ec96553_2064_1_0 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

@[reducible] noncomputable def ec96553_2064_1_28 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec96553_2064_1_38 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec96553_2064_1_40 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec96553_2064_1_54 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec96553_2064_1_178 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec96553_2064_1_204 :
    Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec96553_2064_1_54

@[reducible] noncomputable def ec96553_2064_1_222 :
    Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ec96553_2064_1_54

@[reducible] noncomputable def ec96553_2064_1_237 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec96553_2064_1_240 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec96553_2064_1_255 :
    Real :=
  ec96553_2064_1_0 ec96553_2064_1_237

@[reducible] noncomputable def ec96553_2064_1_312 :
    Real :=
  ec96553_2064_1_204 ec96553_2064_1_255

@[reducible] noncomputable def ec96553_2064_1_314 :
    Real :=
  ec96553_2064_1_178 ec96553_2064_1_240 ec96553_2064_1_28

variable (T : ℕ)

@[reducible] noncomputable def ec96553_3747_1_2 :
    OfNat.{0} Real (nat_lit 2) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec96553_3747_1_9 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec96553_3747_1_36 :
    (inst : PartialOrder.{0} Real) → @FloorSemiring.{0} Real Real.semiring inst → Real → Nat :=
  @Nat.ceil.{0} Real Real.semiring

@[reducible] noncomputable def ec96553_3747_1_45 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec96553_3747_1_55 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

@[reducible] noncomputable def ec96553_3747_1_57 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec96553_3747_1_59 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec96553_3747_1_64 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 2) → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec96553_3747_1_67 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

@[reducible] noncomputable def ec96553_3747_1_73 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_86 :
    Nat → Real :=
  fun (T : Nat) ↦ ec96553_3747_1_57 T

@[reducible] noncomputable def ec96553_3747_1_92 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec96553_3747_1_95 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec96553_3747_1_96 :
    Nat.AtLeastTwo (nat_lit 2) → OfNat.{0} Real (nat_lit 2) :=
  ec96553_3747_1_64 Real.instNatCast

@[reducible] noncomputable def ec96553_3747_1_99 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec96553_3747_1_109 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec96553_3747_1_113 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec96553_3747_1_116 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec96553_3747_1_117 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec96553_3747_1_67

@[reducible] noncomputable def ec96553_3747_1_121 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

@[reducible] noncomputable def ec96553_3747_1_123 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec96553_3747_1_125 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec96553_3747_1_9

@[reducible] noncomputable def ec96553_3747_1_132 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

@[reducible] noncomputable def ec96553_3747_1_135 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec96553_3747_1_138 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec96553_3747_1_144 :
    Real :=
  @Rat.rawCast.{0} Real Real.instDivisionRing (Int.negOfNat (nat_lit 1)) (nat_lit 2)

@[reducible] noncomputable def ec96553_3747_1_147 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

@[reducible] noncomputable def ec96553_3747_1_164 :
    Real :=
  ec96553_3747_1_73 (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec96553_3747_1_168 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))

@[reducible] noncomputable def ec96553_3747_1_174 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec96553_3747_1_132

@[reducible] noncomputable def ec96553_3747_1_181 :
    AddMonoid.{0} Real :=
  @AddMonoidWithOne.toAddMonoid.{0} Real ec96553_3747_1_132

@[reducible] noncomputable def ec96553_3747_1_184 :
    Real → Real → Real :=
  ec96553_3747_1_95 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec96553_3747_1_191 :
    Real → Real → Real :=
  ec96553_3747_1_99 (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec96553_3747_1_213 :
    Int → Real :=
  @Int.rawCast.{0} Real ec96553_3747_1_147

@[reducible] noncomputable def ec96553_3747_1_215 :
    Real :=
  ec96553_3747_1_2 (ec96553_3747_1_96 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

@[reducible] noncomputable def ec96553_3747_1_228 :
    Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec96553_3747_1_231 :
    Nat → Real :=
  @Nat.cast.{0} Real ec96553_3747_1_174

@[reducible] noncomputable def ec96553_3747_1_256 :
    Real :=
  @NNRat.rawCast.{0} Real ec96553_3747_1_117 (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec96553_3747_1_273 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec96553_3747_1_9))

@[reducible] noncomputable def ec96553_3747_1_282 :
    Real :=
  ec96553_3747_1_213 (Int.negOfNat (nat_lit 1))

@[reducible] noncomputable def ec96553_3747_1_284 :
    Real :=
  ec96553_3747_1_213 (Int.negOfNat (nat_lit 2))

@[reducible] noncomputable def ec96553_3747_1_308 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec96553_3747_1_273

@[reducible] noncomputable def ec96553_3747_1_313 :
    Add.{0} Real :=
  @AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real ec96553_3747_1_181)

@[reducible] noncomputable def ec96553_3747_1_321 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec96553_3747_1_184 (ec96553_3747_1_86 T)

@[reducible] noncomputable def ec96553_3747_1_328 :
    Real :=
  ec96553_3747_1_308 (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_330 :
    Real :=
  ec96553_3747_1_45 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec96553_3747_1_9)))

@[reducible] noncomputable def ec96553_3747_1_331 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

@[reducible] noncomputable def ec96553_3747_1_333 :
    Real → Nat → Real :=
  ec96553_3747_1_92 (ec96553_3747_1_59 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec96553_3747_1_335 :
    Real :=
  ec96553_3747_1_308 (nat_lit 2)

@[reducible] noncomputable def ec96553_3747_1_349 :
    Real → Real → Real :=
  ec96553_3747_1_99 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

@[reducible] noncomputable def ec96553_3747_1_350 :
    Real → Real :=
  ec96553_3747_1_184 ec96553_3747_1_164

@[reducible] noncomputable def ec96553_3747_1_351 :
    Real → Real → Real :=
  ec96553_3747_1_99 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec96553_3747_1_125))

@[reducible] noncomputable def ec96553_3747_1_357 :
    Real → Real → Real :=
  ec96553_3747_1_95 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec96553_3747_1_125))

@[reducible] noncomputable def ec96553_3747_1_374 :
    Real :=
  ec96553_3747_1_73 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec96553_3747_1_168))

@[reducible] noncomputable def ec96553_3747_1_389 :
    Real → Real :=
  ec96553_3747_1_228 ec96553_3747_1_164

@[reducible] noncomputable def ec96553_3747_1_400 :
    Real → Nat → Real :=
  ec96553_3747_1_92 (ec96553_3747_1_59 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec96553_3747_1_9))))

@[reducible] noncomputable def ec96553_3747_1_410 :
    Nat → Real :=
  fun (T : Nat) ↦ ec96553_3747_1_321 T ec96553_3747_1_164

@[reducible] noncomputable def ec96553_3747_1_420 :
    Real → Real → Real :=
  ec96553_3747_1_99 (@instHAdd.{0} Real ec96553_3747_1_313)

@[reducible] noncomputable def ec96553_3747_1_427 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec96553_3747_1_113 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec96553_3747_1_431 :
    Real :=
  ec96553_3747_1_2 (ec96553_3747_1_96 (@Nat.instAtLeastTwoHAddOfNat ec96553_3747_1_138 (@Nat.instNeZeroSucc ec96553_3747_1_123)))

@[reducible] noncomputable def ec96553_3747_1_436 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec96553_3747_1_476 :
    Real :=
  ec96553_3747_1_55 ec96553_3747_1_431

@[reducible] noncomputable def ec96553_3747_1_521 :
    Real → Real :=
  ec96553_3747_1_351 ec96553_3747_1_328

@[reducible] noncomputable def ec96553_3747_1_525 :
    Real → Real :=
  ec96553_3747_1_184 ec96553_3747_1_431

@[reducible] noncomputable def ec96553_3747_1_623 :
    Real :=
  ec96553_3747_1_333 ec96553_3747_1_436 ec96553_3747_1_135

@[reducible] noncomputable def ec96553_3747_1_701 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec96553_3747_1_357 (ec96553_3747_1_400 (ec96553_3747_1_86 T) ec96553_3747_1_331)

@[reducible] noncomputable def ec96553_3747_1_816 :
    Nat → Real :=
  fun (T : Nat) ↦ ec96553_3747_1_701 T ec96553_3747_1_282

@[reducible] noncomputable def ec96553_3747_1_844 :
    Nat → Real :=
  fun (T : Nat) ↦ ec96553_3747_1_701 T ec96553_3747_1_328

@[reducible] noncomputable def ec96553_4398_1_21 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

@[reducible] noncomputable def ec96553_4398_1_22 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec96553_4398_1_32 :
    Nat → Real :=
  fun (T : Nat) ↦ ec96553_4398_1_22 T

@[reducible] noncomputable def ec96553_4398_1_39 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec96553_4398_1_41 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec96553_4398_1_42 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec96553_4398_1_43 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec96553_4398_1_54 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec96553_4398_1_83 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec96553_4398_1_101 :
    Real → Real → Real :=
  ec96553_4398_1_39 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec96553_4398_1_153 :
    Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec96553_4398_1_278 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec96553_4398_1_390 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec96553_4398_1_393 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec96553_4398_1_43)))

@[reducible] noncomputable def ec96553_4398_1_518 :
    Real :=
  ec96553_4398_1_278 ec96553_4398_1_390 ec96553_4398_1_42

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

open MvPolynomial Filter Probe

@[reducible] noncomputable def ec73979_1394_1_3 :
    [self : OfNat.{0} Real (nat_lit 2)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec73979_1394_1_6 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 4)] → OfNat.{0} Real (nat_lit 4) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 4)

@[reducible] noncomputable def ec73979_1394_1_11 :
    [self : OfNat.{0} Real (nat_lit 0)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec73979_1394_1_12 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 2)] → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec73979_1394_1_13 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec73979_1394_1_18 :
    [self : OfNat.{0} Real (nat_lit 8)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 8)

@[reducible] noncomputable def ec73979_1394_1_27 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

@[reducible] noncomputable def ec73979_1394_1_28 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec73979_1394_1_31 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

@[reducible] noncomputable def ec73979_1394_1_32 :
    [Pow.{0, 0} Real Nat] → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec73979_1394_1_35 :
    [self : OfNat.{0} Real (nat_lit 4)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4)

@[reducible] noncomputable def ec73979_1394_1_38 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 8)] → OfNat.{0} Real (nat_lit 8) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 8)

@[reducible] noncomputable def ec73979_1394_1_40 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec73979_1394_1_43 :
    [self : HAdd.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec73979_1394_1_44 :
    Nat → Real :=
  fun (P : Nat) ↦ ec73979_1394_1_28 P

@[reducible] noncomputable def ec73979_1394_1_46 :
    [Nat.AtLeastTwo (nat_lit 4)] → OfNat.{0} Real (nat_lit 4) :=
  @ec73979_1394_1_6 Real.instNatCast

@[reducible] noncomputable def ec73979_1394_1_49 :
    [self : HMul.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec73979_1394_1_51 :
    [self : HPow.{0, 0, 0} Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec73979_1394_1_53 :
    Nat → Real :=
  fun (T : Nat) ↦ ec73979_1394_1_28 T

@[reducible] noncomputable def ec73979_1394_1_57 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec73979_1394_1_59 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec73979_1394_1_62 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec73979_1394_1_13

@[reducible] noncomputable def ec73979_1394_1_66 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec73979_1394_1_71 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec73979_1394_1_73 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

@[reducible] noncomputable def ec73979_1394_1_75 :
    Real → Real → Real :=
  @ec73979_1394_1_49 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec73979_1394_1_78 :
    Real → Real → Real :=
  @ec73979_1394_1_43 (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec73979_1394_1_86 :
    Int → Real :=
  @Int.rawCast.{0} Real ec73979_1394_1_73

@[reducible] noncomputable def ec73979_1394_1_89 :
    Real :=
  @ec73979_1394_1_35 (@ec73979_1394_1_46 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

@[reducible] noncomputable def ec73979_1394_1_93 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_1394_1_13))

@[reducible] noncomputable def ec73979_1394_1_98 :
    Real :=
  ec73979_1394_1_86 (Int.negOfNat (nat_lit 8))

@[reducible] noncomputable def ec73979_1394_1_99 :
    Real :=
  ec73979_1394_1_86 (Int.negOfNat (nat_lit 1))

@[reducible] noncomputable def ec73979_1394_1_102 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec73979_1394_1_93

@[reducible] noncomputable def ec73979_1394_1_104 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec73979_1394_1_75 (ec73979_1394_1_53 T)

@[reducible] noncomputable def ec73979_1394_1_108 :
    Real :=
  ec73979_1394_1_102 (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_110 :
    Real :=
  ec73979_1394_1_102 (nat_lit 2)

@[reducible] noncomputable def ec73979_1394_1_111 :
    Real :=
  ec73979_1394_1_102 (nat_lit 4)

@[reducible] noncomputable def ec73979_1394_1_115 :
    Real :=
  @ec73979_1394_1_11 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec73979_1394_1_13)))

@[reducible] noncomputable def ec73979_1394_1_116 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_118 :
    Real → Nat → Real :=
  @ec73979_1394_1_51 (@ec73979_1394_1_32 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec73979_1394_1_119 :
    Real :=
  ec73979_1394_1_102 (nat_lit 8)

@[reducible] noncomputable def ec73979_1394_1_121 :
    Real → Real → Real :=
  @ec73979_1394_1_49 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec73979_1394_1_62))

@[reducible] noncomputable def ec73979_1394_1_122 :
    Real → Real :=
  ec73979_1394_1_75 ec73979_1394_1_71

@[reducible] noncomputable def ec73979_1394_1_123 :
    Real → Real → Real :=
  @ec73979_1394_1_43 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

@[reducible] noncomputable def ec73979_1394_1_125 :
    Real → Real → Real :=
  @ec73979_1394_1_43 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec73979_1394_1_62))

@[reducible] noncomputable def ec73979_1394_1_130 :
    Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ec73979_1394_1_71

@[reducible] noncomputable def ec73979_1394_1_134 :
    Nat → Nat → Real :=
  fun (P T : Nat) ↦ ec73979_1394_1_104 T (ec73979_1394_1_44 P)

@[reducible] noncomputable def ec73979_1394_1_137 :
    Real → Nat → Real :=
  @ec73979_1394_1_51 (@ec73979_1394_1_32 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec73979_1394_1_13))))

@[reducible] noncomputable def ec73979_1394_1_148 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec73979_1394_1_150 :
    Real :=
  @ec73979_1394_1_35 (@ec73979_1394_1_46 (@Nat.instAtLeastTwoHAddOfNat ec73979_1394_1_57 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec73979_1394_1_151 :
    Real :=
  @ec73979_1394_1_18 (@ec73979_1394_1_38 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))

@[reducible] noncomputable def ec73979_1394_1_155 :
    Real :=
  @ec73979_1394_1_3 (@ec73979_1394_1_12 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec73979_1394_1_174 :
    Real → Real :=
  ec73979_1394_1_75 ec73979_1394_1_151

@[reducible] noncomputable def ec73979_1394_1_198 :
    Real :=
  ec73979_1394_1_118 ec73979_1394_1_148 ec73979_1394_1_59

@[reducible] noncomputable def ec73979_1394_1_232 :
    Nat → Real → Real :=
  fun (P : Nat) ↦ ec73979_1394_1_121 (ec73979_1394_1_137 (ec73979_1394_1_44 P) ec73979_1394_1_116)

@[reducible] noncomputable def ec73979_1394_1_235 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec73979_1394_1_121 (ec73979_1394_1_137 (ec73979_1394_1_53 T) ec73979_1394_1_116)

@[reducible] noncomputable def ec73979_1394_1_264 :
    Nat → Real :=
  fun (P : Nat) ↦ ec73979_1394_1_232 P ec73979_1394_1_99

@[reducible] noncomputable def ec73979_1394_1_271 :
    Nat → Real :=
  fun (P : Nat) ↦ ec73979_1394_1_232 P ec73979_1394_1_108

variable {ι : Type}

@[reducible] noncomputable def ec73979_3284_1_0 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 2)] → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec73979_3284_1_2 :
    [self : OfNat.{0} Real (nat_lit 2)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec73979_3284_1_4 :
    [self : OfNat.{0} Real (nat_lit 0)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec73979_3284_1_5 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec73979_3284_1_10 :
    (ι : Type) → Fintype.{0} ι → Finset.{0} ι :=
  fun (ι : Type) (ec_h1 : Fintype.{0} ι) ↦ @Finset.univ.{0} ι ec_h1

@[reducible] noncomputable def ec73979_3284_1_12 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec73979_3284_1_13 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

@[reducible] noncomputable def ec73979_3284_1_15 :
    [self : OfNat.{0} Real (nat_lit 4)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4)

@[reducible] noncomputable def ec73979_3284_1_17 :
    [Pow.{0, 0} Real Nat] → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec73979_3284_1_21 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 4)] → OfNat.{0} Real (nat_lit 4) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 4)

@[reducible] noncomputable def ec73979_3284_1_28 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

@[reducible] noncomputable def ec73979_3284_1_31 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec73979_3284_1_34 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec73979_3284_1_40 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec73979_3284_1_42 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int Int.instCommSemiring

@[reducible] noncomputable def ec73979_3284_1_43 :
    [self : HAdd.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec73979_3284_1_45 :
    [self : HMul.{0, 0, 0} Nat Nat Nat] → Nat → Nat → Nat :=
  @HMul.hMul.{0, 0, 0} Nat Nat Nat

@[reducible] noncomputable def ec73979_3284_1_47 :
    [self : HPow.{0, 0, 0} Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec73979_3284_1_49 :
    [self : HMul.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec73979_3284_1_51 :
    Nat → Real :=
  fun (T : Nat) ↦ ec73979_3284_1_12 T

@[reducible] noncomputable def ec73979_3284_1_55 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat.{0} Real (nat_lit 2) :=
  @ec73979_3284_1_0 Real.instNatCast

@[reducible] noncomputable def ec73979_3284_1_56 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec73979_3284_1_28

@[reducible] noncomputable def ec73979_3284_1_59 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec73979_3284_1_60 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec73979_3284_1_5

@[reducible] noncomputable def ec73979_3284_1_62 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec73979_3284_1_65 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec73979_3284_1_72 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec73979_3284_1_77 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec73979_3284_1_86 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec73979_3284_1_90 :
    Real → Real → Real :=
  @ec73979_3284_1_49 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec73979_3284_1_93 :
    AddZero.{0} Real :=
  @AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid))

@[reducible] noncomputable def ec73979_3284_1_94 :
    CommMagma.{0} Nat :=
  @NonUnitalNonAssocCommSemiring.toCommMagma.{0} Nat (@NonUnitalCommSemiring.toNonUnitalNonAssocCommSemiring.{0} Nat (@CommSemiring.toNonUnitalCommSemiring.{0} Nat Nat.instCommSemiring))

@[reducible] noncomputable def ec73979_3284_1_101 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec73979_3284_1_56

@[reducible] noncomputable def ec73979_3284_1_103 :
    Nat → Nat → Nat :=
  @ec73979_3284_1_45 (@instHMul.{0} Nat instMulNat)

@[reducible] noncomputable def ec73979_3284_1_114 :
    Nat → Nat → Nat :=
  fun (T : Nat) ↦ ec73979_3284_1_103 T

@[reducible] noncomputable def ec73979_3284_1_117 :
    Real :=
  @ec73979_3284_1_2 (@ec73979_3284_1_55 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

@[reducible] noncomputable def ec73979_3284_1_120 :
    Real → Real → Real :=
  @ec73979_3284_1_49 (@instHMul.{0} Real (@Semigroup.toMul.{0} Real Real.instSemigroup))

@[reducible] noncomputable def ec73979_3284_1_121 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec73979_3284_1_101

@[reducible] noncomputable def ec73979_3284_1_122 :
    Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec73979_3284_1_126 :
    Real :=
  @NNRat.rawCast.{0} Real ec73979_3284_1_56 (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec73979_3284_1_128 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec73979_3284_1_5))

@[reducible] noncomputable def ec73979_3284_1_146 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec73979_3284_1_128

@[reducible] noncomputable def ec73979_3284_1_151 :
    Nat → Real :=
  @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec73979_3284_1_34)))

@[reducible] noncomputable def ec73979_3284_1_152 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec73979_3284_1_90 (ec73979_3284_1_51 T)

@[reducible] noncomputable def ec73979_3284_1_159 :
    Real :=
  @Nat.rawCast.{0} Real ec73979_3284_1_121 (nat_lit 2)

@[reducible] noncomputable def ec73979_3284_1_160 :
    Nat → Real :=
  fun (T : Nat) ↦ ec73979_3284_1_151 T

@[reducible] noncomputable def ec73979_3284_1_162 :
    Real → Nat → Real :=
  @ec73979_3284_1_47 (@ec73979_3284_1_17 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

@[reducible] noncomputable def ec73979_3284_1_165 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_166 :
    Real :=
  @ec73979_3284_1_4 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec73979_3284_1_5)))

@[reducible] noncomputable def ec73979_3284_1_167 :
    Real :=
  ec73979_3284_1_146 (nat_lit 1)

@[reducible] noncomputable def ec73979_3284_1_168 :
    Real :=
  ec73979_3284_1_146 (nat_lit 4)

@[reducible] noncomputable def ec73979_3284_1_169 :
    Real :=
  ec73979_3284_1_146 (nat_lit 2)

@[reducible] noncomputable def ec73979_3284_1_172 :
    Nat → Nat → Nat :=
  @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid)))

@[reducible] noncomputable def ec73979_3284_1_175 :
    (ι : Type) → Fintype.{0} ι → ι → Prop :=
  fun (ι : Type) (ec_h1 : Fintype.{0} ι) ↦ @Membership.mem.{0, 0} ι (Finset.{0} ι) (@SetLike.instMembership.{0, 0} (Finset.{0} ι) ι (@Finset.instSetLike.{0} ι)) (ec73979_3284_1_10 ι ec_h1)

@[reducible] noncomputable def ec73979_3284_1_176 :
    Real → Real → Real :=
  @ec73979_3284_1_43 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec73979_3284_1_60))

@[reducible] noncomputable def ec73979_3284_1_179 :
    Real → Real → Real :=
  @ec73979_3284_1_49 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec73979_3284_1_60))

@[reducible] noncomputable def ec73979_3284_1_190 :
    Nat → Nat → Nat :=
  @ec73979_3284_1_45 (@instHMul.{0} Nat (@CommMagma.toMul.{0} Nat ec73979_3284_1_94))

@[reducible] noncomputable def ec73979_3284_1_198 :
    Real → Nat → Real :=
  @ec73979_3284_1_47 (@ec73979_3284_1_17 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec73979_3284_1_5))))

@[reducible] noncomputable def ec73979_3284_1_205 :
    Real :=
  @ec73979_3284_1_15 (@ec73979_3284_1_21 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec73979_3284_1_59)))

@[reducible] noncomputable def ec73979_3284_1_207 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec73979_3284_1_208 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec73979_3284_1_59 (@Nat.instNeZeroSucc ec73979_3284_1_77)))

@[reducible] noncomputable def ec73979_3284_1_214 :
    Real :=
  @ec73979_3284_1_2 (@ec73979_3284_1_55 (@Nat.instAtLeastTwoHAddOfNat ec73979_3284_1_77 (@Nat.instNeZeroSucc ec73979_3284_1_65)))

@[reducible] noncomputable def ec73979_3284_1_239 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ @ec73979_3284_1_49 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec73979_3284_1_34)))) (ec73979_3284_1_160 T)

@[reducible] noncomputable def ec73979_3284_1_274 :
    Real :=
  ec73979_3284_1_162 ec73979_3284_1_207 ec73979_3284_1_72

@[reducible] noncomputable def ec73979_3284_1_308 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec73979_3284_1_179 (ec73979_3284_1_198 (ec73979_3284_1_51 T) ec73979_3284_1_165)

@[reducible] noncomputable def ec73979_3284_1_313 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec73979_3284_1_179 (ec73979_3284_1_198 (ec73979_3284_1_160 T) ec73979_3284_1_165)

@[reducible] noncomputable def ec73979_3284_1_346 :
    Nat → Real :=
  fun (T : Nat) ↦ ec73979_3284_1_313 T ec73979_3284_1_168

@[reducible] noncomputable def ec73979_3284_1_483 :
    (p : Nat) → [Field.{0} (ZMod p)] → Semifield.{0} (ZMod p) :=
  fun (p : Nat) ↦ @Field.toSemifield.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_484 :
    (p : Nat) → [Zero.{0} (ZMod p)] → OfNat.{0} (ZMod p) (nat_lit 0) :=
  fun (p : Nat) ↦ @Zero.toOfNat0.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_489 :
    (p : Nat) → [inst : Ring.{0} (ZMod p)] → @Algebra.{0, 0} Int (ZMod p) Int.instCommSemiring (@Ring.toSemiring.{0} (ZMod p) inst) :=
  fun (p : Nat) ↦ @Ring.toIntAlgebra.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_490 :
    (p : Nat) → [Semiring.{0} (ZMod p)] → MulZeroClass.{0} (ZMod p) :=
  fun (p : Nat) ↦ @instMulZeroClassOfSemiring.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_491 :
    (p : Nat) → [self : Semiring.{0} (ZMod p)] → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @Semiring.toNonAssocSemiring.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_492 :
    (p : Nat) → [self : Field.{0} (ZMod p)] → DivisionRing.{0} (ZMod p) :=
  fun (p : Nat) ↦ @Field.toDivisionRing.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_493 :
    (p : Nat) → [self : MulZeroClass.{0} (ZMod p)] → Zero.{0} (ZMod p) :=
  fun (p : Nat) ↦ @MulZeroClass.toZero.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_495 :
    (p : Nat) → ZMod p → ZMod p → Prop :=
  fun (p : Nat) ↦ @Ne.{1} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_497 :
    (p : Nat) → [self : DivisionRing.{0} (ZMod p)] → Ring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @DivisionRing.toRing.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_499 :
    (p : Nat) → [self : Semifield.{0} (ZMod p)] → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @Semifield.toCommSemiring.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_500 :
    (p : Nat) → [self : CommSemiring.{0} (ZMod p)] → Semiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @CommSemiring.toSemiring.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_503 :
    (p : Nat) → [self : OfNat.{0} (ZMod p) (nat_lit 0)] → ZMod p :=
  fun (p : Nat) ↦ @OfNat.ofNat.{0} (ZMod p) (nat_lit 0)

@[reducible] noncomputable def ec73979_3284_1_508 :
    (p : Nat) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)

@[reducible] noncomputable def ec73979_3284_1_541 :
    (p : Nat) → @Algebra.{0, 0} (ZMod p) (ZMod p) (ec73979_3284_1_508 p) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_508 p)) :=
  fun (p : Nat) ↦ @Algebra.id.{0} (ZMod p) (ec73979_3284_1_508 p)

@[reducible] noncomputable def ec73979_3284_1_542 :
    (p : Nat) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @ec73979_3284_1_500 p (ec73979_3284_1_508 p)

@[reducible] noncomputable def ec73979_3284_1_574 :
    (p : Nat) → NonAssocSemiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @ec73979_3284_1_491 p (ec73979_3284_1_542 p)

@[reducible] noncomputable def ec73979_3284_1_654 :
    (p : Nat) → Fact (Nat.Prime p) → Field.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ZMod.instField p hp

@[reducible] noncomputable def ec73979_3284_1_718 :
    (p : Nat) → Fact (Nat.Prime p) → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_499 p (@ec73979_3284_1_483 p (ec73979_3284_1_654 p hp))

@[reducible] noncomputable def ec73979_3284_1_720 :
    (p : Nat) → Fact (Nat.Prime p) → Semiring.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_500 p (ec73979_3284_1_718 p hp)

@[reducible] noncomputable def ec73979_3284_1_736 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @Semiring.toMonoid.{0} (ZMod p) (ec73979_3284_1_720 p hp)

@[reducible] noncomputable def ec73979_3284_1_797 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_736 p hp

@[reducible] noncomputable def ec73979_3284_1_965 :
    (p : Nat) → Fact (Nat.Prime p) → Monoid.{0} (ZMod p) :=
  fun (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_797 p hp

@[reducible] noncomputable def ec73979_3284_1_1887 :
    (p : Nat) → [self : Semifield.{0} (ZMod p)] → CommSemiring.{0} (ZMod p) :=
  fun (p : Nat) ↦ @Semifield.toCommSemiring.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_1888 :
    (p : Nat) → [Field.{0} (ZMod p)] → Semifield.{0} (ZMod p) :=
  fun (p : Nat) ↦ @Field.toSemifield.{0} (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_1894 :
    (ι : Type) → Fintype.{0} ι → ι → Prop :=
  fun (ι : Type) (ec_h1 : Fintype.{0} ι) ↦ ec73979_3284_1_175 ι ec_h1

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real

variable {L : ℝ}

@[reducible] noncomputable def ec27420_2864_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 249))

@[reducible] noncomputable def ec27420_2864_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19660799))

@[reducible] noncomputable def ec27420_2864_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec27420_2864_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec27420_2864_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 399))

@[reducible] noncomputable def ec27420_2864_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec27420_2864_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

theorem ec27420_2864_1_24 :
    ∀ {a₁ a₂ : Prop} (f : Prop → Prop), @Eq.{1} Prop a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Prop Prop

@[reducible] noncomputable def ec27420_3653_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec27420_3653_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 98303999))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real

theorem ec91734_1105_1_7 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

@[reducible] noncomputable def ec91734_1105_1_20 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

@[reducible] noncomputable def ec91734_1105_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec91734_1105_1_24 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

theorem ec91734_1105_1_34 :
    @PosMulStrictMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

theorem ec91734_1105_1_35 :
    @PosMulMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing

theorem ec91734_1105_1_38 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

@[reducible] noncomputable def ec91734_1105_1_40 :
    Mul.{0} Real :=
  @MulZeroClass.toMul.{0} Real ec91734_1105_1_24

@[reducible] noncomputable def ec91734_1105_1_45 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

@[reducible] noncomputable def ec91734_1105_1_55 :
    Zero.{0} Real :=
  @MulZeroClass.toZero.{0} Real ec91734_1105_1_24

@[reducible] noncomputable def ec91734_1105_1_63 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

theorem ec91734_1105_1_71 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec91734_1105_1_45) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec91734_1105_1_45 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec91734_1105_1_45

@[reducible] noncomputable def ec91734_1105_1_73 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec91734_1105_1_45

theorem ec91734_1105_1_166 :
    ∀ {b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec91734_1105_1_20) ec91734_1105_1_63 b → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec91734_1105_1_20) ec91734_1105_1_63 b :=
  @le_of_lt.{0} Real ec91734_1105_1_20 ec91734_1105_1_63

@[reducible] noncomputable def ec91734_1105_1_192 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder))))

@[reducible] noncomputable def ec91734_1105_1_205 :
    LE.{0} Real :=
  @Preorder.toLE.{0} Real ec91734_1105_1_192

theorem ec91734_1105_1_270 :
    @MulPosReflectLT.{0} Real (@MulZeroClass.toMul.{0} Real ec91734_1105_1_24) (@MulZeroClass.toZero.{0} Real ec91734_1105_1_24) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @MulPosReflectLE.toMulPosReflectLT.{0} Real ec91734_1105_1_24 Real.partialOrder (@MulPosStrictMono.toMulPosReflectLE.{0} Real ec91734_1105_1_40 ec91734_1105_1_55 Real.linearOrder (@IsStrictOrderedRing.toMulPosStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing))

theorem ec91734_1105_1_272 :
    @PosMulReflectLT.{0} Real (@MulZeroClass.toMul.{0} Real ec91734_1105_1_24) (@MulZeroClass.toZero.{0} Real ec91734_1105_1_24) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @PosMulReflectLE.toPosMulReflectLT.{0} Real ec91734_1105_1_24 Real.partialOrder (@PosMulStrictMono.toPosMulReflectLE.{0} Real ec91734_1105_1_40 ec91734_1105_1_55 Real.linearOrder ec91734_1105_1_34)

namespace Range

variable {P}
  {u : ℝ}

@[reducible] noncomputable def ec91734_1896_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12095953305343))

@[reducible] noncomputable def ec91734_1896_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 615231))

@[reducible] noncomputable def ec91734_1896_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec91734_1974_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec91734_1974_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 234881023999))

@[reducible] noncomputable def ec91734_2081_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12386255949004799))

@[reducible] noncomputable def ec91734_2081_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 629997555))

@[reducible] noncomputable def ec91734_2081_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec91734_2081_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec91734_2190_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 222167039999))

@[reducible] noncomputable def ec91734_2190_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 740556799))

@[reducible] noncomputable def ec91734_2190_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec91734_2190_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1934))

@[reducible] noncomputable def ec91734_2190_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49999))

@[reducible] noncomputable def ec91734_2311_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 58982399))

@[reducible] noncomputable def ec91734_2311_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639))

@[reducible] noncomputable def ec91734_2311_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec91734_2311_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec91734_2311_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec91734_2311_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31999))

@[reducible] noncomputable def ec91734_2311_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255999999))

@[reducible] noncomputable def ec91734_2311_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec91734_2311_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec91734_2311_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def ec91734_2524_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec91734_2524_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec91734_2524_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999999))

@[reducible] noncomputable def ec91734_2524_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec91734_2524_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 989999))

@[reducible] noncomputable def ec91734_2642_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec91734_2642_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2064376029183999))

@[reducible] noncomputable def ec91734_2642_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 619312808753561599))

@[reducible] noncomputable def ec91734_2642_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec91734_2642_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15749939199))

@[reducible] noncomputable def ec91734_2864_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec91734_2864_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 14591))

@[reducible] noncomputable def ec91734_2864_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec91734_2864_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec91734_2864_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec91734_2864_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 163839))

@[reducible] noncomputable def ec91734_2864_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec91734_2864_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec91734_2864_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec91734_2864_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2559))

@[reducible] noncomputable def ec91734_2864_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec91734_2864_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec91734_2864_1_51 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec91734_2864_1_53 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 399))

@[reducible] noncomputable def ec91734_2864_1_55 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec91734_2864_1_58 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec91734_2864_1_59 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec91734_3117_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 434457687600969744488857599))

theorem ec91734_3117_1_2 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec91734_3117_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

theorem ec91734_3117_1_9 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

theorem ec91734_3117_1_10 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

theorem ec91734_3117_1_11 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec91734_3117_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

theorem ec91734_3117_1_15 :
    ∀ {a b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec91734_3117_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 28823037615171174399))

theorem ec91734_3117_1_18 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec91734_3117_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec91734_3117_1_26 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

@[reducible] noncomputable def ec91734_3117_1_29 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

theorem ec91734_3117_1_30 :
    ∀ {a b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_right.{0} Real Real.instCommSemiring

theorem ec91734_3117_1_32 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

theorem ec91734_3117_1_33 :
    ∀ (a₁ : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) b) :=
  @Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing

theorem ec91734_3117_1_34 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring

theorem ec91734_3117_1_35 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

theorem ec91734_3117_1_38 :
    ∀ (b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring

theorem ec91734_3117_1_41 :
    ∀ {a b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring

theorem ec91734_3117_1_43 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

theorem ec91734_3117_1_48 :
    @Eq.{1} Nat (nat_lit 10000) (nat_lit 10000) :=
  @Eq.refl.{1} Nat (nat_lit 10000)

theorem ec91734_3117_1_50 :
    ∀ {a₂ b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring

theorem ec91734_3117_1_52 :
    ∀ {a₁ a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) d :=
  @Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring

theorem ec91734_3117_1_53 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

theorem ec91734_3117_1_54 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

theorem ec91734_3117_1_55 :
    ∀ {a b : Real} (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) b)) (nat_lit 0) :=
  @Mathlib.Tactic.Ring.Common.add_overlap_pf_zero.{0} Real Real.instCommSemiring

theorem ec91734_3117_1_56 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

theorem ec91734_3117_1_57 :
    ∀ {a b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) b a → @Ne.{1} Real a b :=
  @LT.lt.ne'.{0} Real Real.instPreorder

theorem ec91734_3117_1_58 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec91734_3117_1_60 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

theorem ec91734_3117_1_65 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

theorem ec91734_3117_1_68 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

theorem ec91734_3117_1_71 :
    @Eq.{1} Int (Int.negOfNat (nat_lit 10000)) (Int.negOfNat (nat_lit 10000)) :=
  @Eq.refl.{1} Int (Int.negOfNat (nat_lit 10000))

theorem ec91734_3117_1_84 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

theorem ec91734_3117_1_85 :
    ∀ {a b c : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) b c → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a b) c :=
  @Mathlib.Tactic.Linarith.add_lt_of_neg_of_le.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

@[reducible] noncomputable def ec91734_3117_1_88 :
    SubNegMonoid.{0} Real :=
  @AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)

theorem ec91734_3117_1_100 :
    ∀ {a b : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) b a) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  @Mathlib.Tactic.Linarith.mul_nonpos.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing

@[reducible] noncomputable def ec91734_3117_1_101 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec91734_3117_1_60

@[reducible] noncomputable def ec91734_3117_1_106 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

theorem ec91734_3117_1_111 :
    ∀ {a b : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) a b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  @Mathlib.Tactic.Linarith.sub_nonpos_of_le.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing

theorem ec91734_3117_1_147 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec91734_3117_1_101) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec91734_3117_1_101 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec91734_3117_1_101

@[reducible] noncomputable def ec91734_3117_1_153 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec91734_3117_1_101

theorem ec91734_3117_1_154 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec91734_3117_1_101) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec91734_3117_1_101))) :=
  @Nat.cast_one.{0} Real ec91734_3117_1_101

theorem ec91734_3117_1_452 :
    @PosMulReflectLT.{0} Real (@MulZeroClass.toMul.{0} Real ec91734_3117_1_29) (@MulZeroClass.toZero.{0} Real ec91734_3117_1_29) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @PosMulReflectLE.toPosMulReflectLT.{0} Real ec91734_3117_1_29 Real.partialOrder (@PosMulStrictMono.toPosMulReflectLE.{0} Real (@MulZeroClass.toMul.{0} Real ec91734_3117_1_29) (@MulZeroClass.toZero.{0} Real ec91734_3117_1_29) Real.linearOrder (@IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing))

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Central translation of the padding list

Expand from a small box to a scale where the target translation can
be realized by matching. Return along the translated boxes. The
connections to the padding list then give simultaneous central
translations respecting the helper congruences. All channels use
the same list, independent of the values to be translated.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real

@[reducible] noncomputable def ec86419_1889_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25362430))

theorem ec86419_1889_1_1 :
    ∀ {a b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a c :=
  @LE.le.trans.{0} Real Real.instPreorder

theorem ec86419_1889_1_4 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

theorem ec86419_1889_1_6 :
    @Eq.{1} Nat (nat_lit 20) (nat_lit 20) :=
  @Eq.refl.{1} Nat (nat_lit 20)

theorem ec86419_1889_1_7 :
    ∀ {a b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_right.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec86419_1889_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

theorem ec86419_1889_1_10 :
    ∀ {a₁ a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) d :=
  @Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring

theorem ec86419_1889_1_11 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring

theorem ec86419_1889_1_12 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec86419_1889_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 30500627273775841279))

@[reducible] noncomputable def ec86419_1889_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1662152278015))

theorem ec86419_1889_1_19 :
    ∀ {a₃ b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₃ b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) a₃) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_left.{0} Real Real.instCommSemiring

theorem ec86419_1889_1_20 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

theorem ec86419_1889_1_21 :
    ∀ (b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring

theorem ec86419_1889_1_23 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

theorem ec86419_1889_1_26 :
    ∀ {a b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec86419_1889_1_44 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

@[reducible] noncomputable def ec86419_1889_1_62 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec86419_1889_1_44

theorem ec86419_1889_1_66 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec86419_1889_1_44) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec86419_1889_1_44 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec86419_1889_1_44

variable {L v : ℝ}
  {e : ℕ}

@[reducible] noncomputable def ec86419_2359_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639))

@[reducible] noncomputable def ec86419_2359_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec86419_2359_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31999))

@[reducible] noncomputable def ec86419_2359_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec86419_2359_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec86419_2359_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec86419_2359_1_36 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec86419_2359_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec86419_2359_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 399))

@[reducible] noncomputable def ec86419_2359_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec86419_2359_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec86419_2359_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec86419_2359_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 749))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open Real Filter

/-! ## Three scales besides those internal to `CentralTransport` -/

@[reducible] noncomputable def ec53021_1634_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec53021_1634_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 610271231315199))

@[reducible] noncomputable def ec53021_1634_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31039999))

@[reducible] noncomputable def ec53021_1634_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec53021_1634_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4607))

@[reducible] noncomputable def ec53021_1634_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 150449))

@[reducible] noncomputable def ec53021_1634_1_51 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec53021_2221_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53021_2221_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 155910143999))

@[reducible] noncomputable def ec53021_2221_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 799539199))

@[reducible] noncomputable def ec53021_2221_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec53021_2381_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5437))

@[reducible] noncomputable def ec53021_2381_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49151))

@[reducible] noncomputable def ec53021_2381_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1634549))

@[reducible] noncomputable def ec53021_2381_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec53021_2566_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1124549))

@[reducible] noncomputable def ec53021_2566_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 33791))

@[reducible] noncomputable def ec53021_2566_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

variable {P}

namespace Plan

@[reducible] noncomputable def ec53021_2689_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 29999))

@[reducible] noncomputable def ec53021_2689_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 589823999999))

@[reducible] noncomputable def ec53021_2689_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53021_2797_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec53021_2797_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 318749))

@[reducible] noncomputable def ec53021_2797_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9599))

@[reducible] noncomputable def ec53021_2924_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7265))

@[reducible] noncomputable def ec53021_2924_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 383))

@[reducible] noncomputable def ec53021_2924_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 13439))

@[reducible] noncomputable def ec53021_2924_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec53021_2924_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 267749))

@[reducible] noncomputable def ec53021_2924_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec53021_3195_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec53021_3195_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383))

@[reducible] noncomputable def ec53021_3195_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53021_3195_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec53021_3195_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1209599))

@[reducible] noncomputable def ec53021_3195_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec53021_3195_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec53021_3195_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 57599))

@[reducible] noncomputable def ec53021_3195_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec53021_3195_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec53021_3195_1_42 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2559))

@[reducible] noncomputable def ec53021_3195_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 70399))

@[reducible] noncomputable def ec53021_3195_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec53021_3195_1_51 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec53021_3195_1_52 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec53021_3397_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9830399))

@[reducible] noncomputable def ec53021_3397_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53021_3397_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 83199))

@[reducible] noncomputable def ec53021_3397_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 799))

@[reducible] noncomputable def ec53021_3397_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec53021_3611_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec53021_3611_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53021_3611_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 556799))

@[reducible] noncomputable def ec53021_3611_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 275199))

@[reducible] noncomputable def ec53021_3611_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec53021_3611_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec53021_3611_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4799))

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

@[reducible] noncomputable def ec53021_7088_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec53021_7088_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4249))

@[reducible] noncomputable def ec53021_7088_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 29749))

@[reducible] noncomputable def ec53021_7088_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 895))

theorem ec53021_7088_1_19 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Prop), @Eq.{1} Nat a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Nat Prop

@[reducible] noncomputable def ec53021_7088_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec53021_7088_1_69 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

theorem ec53021_7088_1_819 :
    ∀ (q m n : Nat), @Eq.{1} Nat (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) q (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) m n)) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat (@MulOne.toMul.{0} Nat (@MulOneClass.toMulOne.{0} Nat (@Monoid.toMulOneClass.{0} Nat Nat.instMonoid)))) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) q m) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) q n)) :=
  fun (q : Nat) ↦ @pow_add.{0} Nat Nat.instMonoid q

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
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
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable (T : ℕ)

@[reducible] noncomputable def ec24948_3334_1_3 :
    OfNat.{0} Real (nat_lit 2) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec24948_3334_1_6 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec24948_3334_1_9 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec24948_3334_1_21 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

@[reducible] noncomputable def ec24948_3334_1_29 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec24948_3334_1_39 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 2) → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec24948_3334_1_49 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

@[reducible] noncomputable def ec24948_3334_1_79 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

@[reducible] noncomputable def ec24948_3334_1_81 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec24948_3334_1_82 :
    Nat → Real :=
  fun (T : Nat) ↦ @Nat.cast.{0} Real Real.instNatCast T

@[reducible] noncomputable def ec24948_3334_1_84 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec24948_3334_1_91 :
    Real → Real :=
  @abs.{0} Real Real.lattice Real.instAddGroup

@[reducible] noncomputable def ec24948_3334_1_94 :
    HDiv.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec24948_3334_1_96 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec24948_3334_1_99 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec24948_3334_1_49

@[reducible] noncomputable def ec24948_3334_1_103 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec24948_3334_1_105 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec24948_3334_1_118 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec24948_3334_1_9

@[reducible] noncomputable def ec24948_3334_1_119 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec24948_3334_1_123 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

@[reducible] noncomputable def ec24948_3334_1_132 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec24948_3334_1_138 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec24948_3334_1_139 :
    Real :=
  @Rat.rawCast.{0} Real Real.instDivisionRing (Int.negOfNat (nat_lit 1)) (nat_lit 2)

@[reducible] noncomputable def ec24948_3334_1_153 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

@[reducible] noncomputable def ec24948_3334_1_164 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec24948_3334_1_99

@[reducible] noncomputable def ec24948_3334_1_169 :
    Int → Real :=
  @Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing))

@[reducible] noncomputable def ec24948_3334_1_170 :
    Real → Real → Real :=
  ec24948_3334_1_96 (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec24948_3334_1_174 :
    Real → Real → Real :=
  ec24948_3334_1_84 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec24948_3334_1_182 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec24948_3334_1_123

@[reducible] noncomputable def ec24948_3334_1_189 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real ec24948_3334_1_99

@[reducible] noncomputable def ec24948_3334_1_206 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

@[reducible] noncomputable def ec24948_3334_1_216 :
    Int → Real :=
  @Int.rawCast.{0} Real ec24948_3334_1_153

@[reducible] noncomputable def ec24948_3334_1_223 :
    Real :=
  @NNRat.rawCast.{0} Real ec24948_3334_1_99 (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec24948_3334_1_249 :
    Real → Real → Real :=
  ec24948_3334_1_94 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec24948_3334_1_282 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_3334_1_9))

@[reducible] noncomputable def ec24948_3334_1_283 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec24948_3334_1_164

@[reducible] noncomputable def ec24948_3334_1_288 :
    Nat → Real :=
  fun (T : Nat) ↦ @Nat.cast.{0} Real ec24948_3334_1_182 T

@[reducible] noncomputable def ec24948_3334_1_292 :
    Real :=
  ec24948_3334_1_216 (Int.negOfNat (nat_lit 2))

@[reducible] noncomputable def ec24948_3334_1_293 :
    Real :=
  ec24948_3334_1_216 (Int.negOfNat (nat_lit 3))

@[reducible] noncomputable def ec24948_3334_1_295 :
    Real :=
  ec24948_3334_1_216 (Int.negOfNat (nat_lit 1))

@[reducible] noncomputable def ec24948_3334_1_307 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec24948_3334_1_282

@[reducible] noncomputable def ec24948_3334_1_351 :
    Real → Real → Real :=
  ec24948_3334_1_84 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)))

@[reducible] noncomputable def ec24948_3334_1_359 :
    Real :=
  ec24948_3334_1_307 (nat_lit 3)

@[reducible] noncomputable def ec24948_3334_1_360 :
    Real :=
  ec24948_3334_1_6 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec24948_3334_1_9)))

@[reducible] noncomputable def ec24948_3334_1_366 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_369 :
    Real :=
  ec24948_3334_1_307 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_370 :
    Real :=
  @Nat.rawCast.{0} Real ec24948_3334_1_283 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_374 :
    Real :=
  ec24948_3334_1_307 (nat_lit 2)

@[reducible] noncomputable def ec24948_3334_1_382 :
    Real → Real → Real :=
  ec24948_3334_1_84 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec24948_3334_1_118))

@[reducible] noncomputable def ec24948_3334_1_386 :
    Real → Real → Real :=
  ec24948_3334_1_96 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

@[reducible] noncomputable def ec24948_3334_1_411 :
    Real → Real → Real :=
  ec24948_3334_1_96 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec24948_3334_1_118))

@[reducible] noncomputable def ec24948_3334_1_452 :
    Real → Nat → Real :=
  ec24948_3334_1_81 (ec24948_3334_1_29 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec24948_3334_1_9))))

@[reducible] noncomputable def ec24948_3334_1_491 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec24948_3334_1_502 :
    Real :=
  ec24948_3334_1_3 (ec24948_3334_1_39 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec24948_3334_1_132 (@Nat.instNeZeroSucc ec24948_3334_1_103)))

@[reducible] noncomputable def ec24948_3334_1_517 :
    Real :=
  Real.exp ec24948_3334_1_502

@[reducible] noncomputable def ec24948_3334_1_526 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec24948_3334_1_351 (ec24948_3334_1_288 T)

@[reducible] noncomputable def ec24948_3334_1_534 :
    Real :=
  ec24948_3334_1_21 ec24948_3334_1_502

@[reducible] noncomputable def ec24948_3334_1_551 :
    Real → Real :=
  ec24948_3334_1_411 ec24948_3334_1_374

@[reducible] noncomputable def ec24948_3334_1_554 :
    Real → Real :=
  ec24948_3334_1_411 ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_572 :
    Real → Real :=
  ec24948_3334_1_174 ec24948_3334_1_502

@[reducible] noncomputable def ec24948_3334_1_618 :
    Nat → Real :=
  ec24948_3334_1_81 (ec24948_3334_1_29 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec24948_3334_1_491

@[reducible] noncomputable def ec24948_3334_1_628 :
    Real :=
  ec24948_3334_1_170 ec24948_3334_1_502 ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_668 :
    Real :=
  ec24948_3334_1_618 ec24948_3334_1_105

@[reducible] noncomputable def ec24948_3334_1_673 :
    Real :=
  ec24948_3334_1_618 ec24948_3334_1_119

@[reducible] noncomputable def ec24948_3334_1_732 :
    Real → Real → Real :=
  fun (A : Real) ↦ ec24948_3334_1_382 (ec24948_3334_1_452 A ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_759 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec24948_3334_1_382 (ec24948_3334_1_452 (ec24948_3334_1_82 T) ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_822 :
    Real → Real :=
  fun (A : Real) ↦ ec24948_3334_1_732 A ec24948_3334_1_374

@[reducible] noncomputable def ec24948_3334_1_824 :
    Real → Real :=
  fun (A : Real) ↦ ec24948_3334_1_732 A ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_914 :
    Real → Real :=
  ec24948_3334_1_382 (ec24948_3334_1_452 ec24948_3334_1_517 ec24948_3334_1_366)

@[reducible] noncomputable def ec24948_3334_1_966 :
    Real → Real → Real :=
  fun (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_824 A)

@[reducible] noncomputable def ec24948_3334_1_999 :
    Real :=
  ec24948_3334_1_914 ec24948_3334_1_295

@[reducible] noncomputable def ec24948_3334_1_1021 :
    Real :=
  ec24948_3334_1_914 ec24948_3334_1_369

@[reducible] noncomputable def ec24948_3334_1_1182 :
    Nat → Real → Real :=
  fun (T : Nat) (A : Real) ↦ ec24948_3334_1_759 T (ec24948_3334_1_824 A)

@[reducible] noncomputable def ec24948_3334_1_1246 :
    Nat → Real → Real → Real :=
  fun (T : Nat) (A : Real) ↦ ec24948_3334_1_411 (ec24948_3334_1_1182 T A)

@[reducible] noncomputable def ec24948_4418_1_5 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec24948_4418_1_7 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec24948_4418_1_21 :
    Real → Real :=
  @Neg.neg.{0} Real Real.instNeg

@[reducible] noncomputable def ec24948_4418_1_24 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

@[reducible] noncomputable def ec24948_4418_1_25 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec24948_4418_1_30 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec24948_4418_1_57 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

@[reducible] noncomputable def ec24948_4418_1_58 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec24948_4418_1_60 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_4418_1_25 T

@[reducible] noncomputable def ec24948_4418_1_61 :
    Real → Real :=
  @abs.{0} Real Real.lattice Real.instAddGroup

@[reducible] noncomputable def ec24948_4418_1_62 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec24948_4418_1_64 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec24948_4418_1_80 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec24948_4418_1_82 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec24948_4418_1_97 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec24948_4418_1_7

@[reducible] noncomputable def ec24948_4418_1_103 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec24948_4418_1_109 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec24948_4418_1_121 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec24948_4418_1_123 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

@[reducible] noncomputable def ec24948_4418_1_145 :
    Real → Real → Real :=
  ec24948_4418_1_62 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec24948_4418_1_158 :
    Real :=
  Real.exp ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_160 :
    Real → Real → Real :=
  ec24948_4418_1_58 (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec24948_4418_1_168 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

@[reducible] noncomputable def ec24948_4418_1_190 :
    Int → Real :=
  @Int.rawCast.{0} Real ec24948_4418_1_123

@[reducible] noncomputable def ec24948_4418_1_215 :
    Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec24948_4418_1_243 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_4418_1_7))

@[reducible] noncomputable def ec24948_4418_1_249 :
    Real :=
  ec24948_4418_1_190 (Int.negOfNat (nat_lit 2))

@[reducible] noncomputable def ec24948_4418_1_260 :
    Real :=
  ec24948_4418_1_190 (Int.negOfNat (nat_lit 1))

@[reducible] noncomputable def ec24948_4418_1_294 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec24948_4418_1_243

@[reducible] noncomputable def ec24948_4418_1_323 :
    Real :=
  ec24948_4418_1_5 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec24948_4418_1_7)))

@[reducible] noncomputable def ec24948_4418_1_325 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_328 :
    Real :=
  ec24948_4418_1_294 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_329 :
    Real :=
  ec24948_4418_1_294 (nat_lit 2)

@[reducible] noncomputable def ec24948_4418_1_344 :
    Real → Real → Real :=
  ec24948_4418_1_58 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec24948_4418_1_97))

@[reducible] noncomputable def ec24948_4418_1_354 :
    Real → Real → Real :=
  ec24948_4418_1_62 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec24948_4418_1_97))

@[reducible] noncomputable def ec24948_4418_1_361 :
    Real → Real → Real :=
  ec24948_4418_1_58 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

@[reducible] noncomputable def ec24948_4418_1_408 :
    Real → Nat → Real :=
  ec24948_4418_1_64 (ec24948_4418_1_30 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec24948_4418_1_7))))

@[reducible] noncomputable def ec24948_4418_1_435 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec24948_4418_1_109 (@Nat.instNeZeroSucc ec24948_4418_1_103)))

@[reducible] noncomputable def ec24948_4418_1_438 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec24948_4418_1_439 :
    Real :=
  ec24948_4418_1_160 ec24948_4418_1_121 ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_443 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 390) (@instOfNatAtLeastTwo.{0} Real (nat_lit 390) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 389) (instOfNatNat (nat_lit 389))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 388) (instOfNatNat (nat_lit 388))))))

@[reducible] noncomputable def ec24948_4418_1_452 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 300) (@instOfNatAtLeastTwo.{0} Real (nat_lit 300) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 299) (instOfNatNat (nat_lit 299))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 298) (instOfNatNat (nat_lit 298))))))

@[reducible] noncomputable def ec24948_4418_1_475 :
    Real :=
  ec24948_4418_1_24 ec24948_4418_1_435

@[reducible] noncomputable def ec24948_4418_1_477 :
    Real :=
  ec24948_4418_1_21 ec24948_4418_1_452

@[reducible] noncomputable def ec24948_4418_1_479 :
    Real :=
  ec24948_4418_1_21 ec24948_4418_1_443

@[reducible] noncomputable def ec24948_4418_1_501 :
    Real → Real :=
  ec24948_4418_1_344 ec24948_4418_1_328

@[reducible] noncomputable def ec24948_4418_1_561 :
    Nat → Real :=
  ec24948_4418_1_64 (ec24948_4418_1_30 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec24948_4418_1_438

@[reducible] noncomputable def ec24948_4418_1_609 :
    Real :=
  ec24948_4418_1_561 ec24948_4418_1_82

@[reducible] noncomputable def ec24948_4418_1_610 :
    Real :=
  ec24948_4418_1_561 ec24948_4418_1_80

@[reducible] noncomputable def ec24948_4418_1_750 :
    Real → Real :=
  ec24948_4418_1_354 (ec24948_4418_1_408 ec24948_4418_1_158 ec24948_4418_1_325)

@[reducible] noncomputable def ec24948_4418_1_834 :
    Real :=
  ec24948_4418_1_750 ec24948_4418_1_260

@[reducible] noncomputable def ec24948_4418_1_856 :
    Real :=
  ec24948_4418_1_750 ec24948_4418_1_328

@[reducible] noncomputable def ec24948_5067_1_1 :
    OfNat.{0} Real (nat_lit 3) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 3)

@[reducible] noncomputable def ec24948_5067_1_6 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 4) → OfNat.{0} Real (nat_lit 4) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 4)

@[reducible] noncomputable def ec24948_5067_1_7 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 3) → OfNat.{0} Real (nat_lit 3) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 3)

@[reducible] noncomputable def ec24948_5067_1_12 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec24948_5067_1_15 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec24948_5067_1_27 :
    OfNat.{0} Real (nat_lit 10) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

@[reducible] noncomputable def ec24948_5067_1_42 :
    OfNat.{0} Real (nat_lit 4) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4)

@[reducible] noncomputable def ec24948_5067_1_44 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec24948_5067_1_45 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec24948_5067_1_48 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 10) → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10)

@[reducible] noncomputable def ec24948_5067_1_52 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec24948_5067_1_54 :
    Nat.AtLeastTwo (nat_lit 4) → OfNat.{0} Real (nat_lit 4) :=
  ec24948_5067_1_6 Real.instNatCast

@[reducible] noncomputable def ec24948_5067_1_59 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec24948_5067_1_61 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec24948_5067_1_63 :
    Nat → Real :=
  fun (T : Nat) ↦ @Nat.cast.{0} Real Real.instNatCast T

@[reducible] noncomputable def ec24948_5067_1_66 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec24948_5067_1_15

@[reducible] noncomputable def ec24948_5067_1_74 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec24948_5067_1_78 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec24948_5067_1_81 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec24948_5067_1_88 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec24948_5067_1_97 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

@[reducible] noncomputable def ec24948_5067_1_102 :
    Real → Real → Real :=
  ec24948_5067_1_61 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec24948_5067_1_113 :
    Real → Real → Real :=
  ec24948_5067_1_52 (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec24948_5067_1_121 :
    Real :=
  ec24948_5067_1_42 (ec24948_5067_1_54 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

@[reducible] noncomputable def ec24948_5067_1_128 :
    Int → Real :=
  @Int.rawCast.{0} Real ec24948_5067_1_97

@[reducible] noncomputable def ec24948_5067_1_140 :
    Real :=
  ec24948_5067_1_42 (ec24948_5067_1_54 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

@[reducible] noncomputable def ec24948_5067_1_154 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5067_1_15))

@[reducible] noncomputable def ec24948_5067_1_180 :
    Real :=
  ec24948_5067_1_128 (Int.negOfNat (nat_lit 1))

@[reducible] noncomputable def ec24948_5067_1_186 :
    Real :=
  ec24948_5067_1_128 (Int.negOfNat (nat_lit 12))

@[reducible] noncomputable def ec24948_5067_1_198 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec24948_5067_1_154

@[reducible] noncomputable def ec24948_5067_1_234 :
    Real :=
  ec24948_5067_1_12 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec24948_5067_1_15)))

@[reducible] noncomputable def ec24948_5067_1_235 :
    Real :=
  ec24948_5067_1_198 (nat_lit 4)

@[reducible] noncomputable def ec24948_5067_1_239 :
    Real :=
  ec24948_5067_1_198 (nat_lit 11)

@[reducible] noncomputable def ec24948_5067_1_240 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_243 :
    Real :=
  ec24948_5067_1_198 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_245 :
    Real :=
  ec24948_5067_1_198 (nat_lit 12)

@[reducible] noncomputable def ec24948_5067_1_247 :
    Real :=
  ec24948_5067_1_198 (nat_lit 10)

@[reducible] noncomputable def ec24948_5067_1_256 :
    Real → Real → Real :=
  ec24948_5067_1_61 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec24948_5067_1_66))

@[reducible] noncomputable def ec24948_5067_1_257 :
    Real → Real → Real :=
  ec24948_5067_1_52 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

@[reducible] noncomputable def ec24948_5067_1_269 :
    Real → Real → Real :=
  ec24948_5067_1_52 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec24948_5067_1_66))

@[reducible] noncomputable def ec24948_5067_1_306 :
    Real → Nat → Real :=
  ec24948_5067_1_59 (ec24948_5067_1_44 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec24948_5067_1_15))))

@[reducible] noncomputable def ec24948_5067_1_328 :
    Real :=
  ec24948_5067_1_27 (ec24948_5067_1_48 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec24948_5067_1_332 :
    Real :=
  ec24948_5067_1_1 (ec24948_5067_1_7 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc ec24948_5067_1_81)))

@[reducible] noncomputable def ec24948_5067_1_388 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_5067_1_102 ec24948_5067_1_332 (ec24948_5067_1_63 T)

@[reducible] noncomputable def ec24948_5067_1_423 :
    Real :=
  ec24948_5067_1_59 (ec24948_5067_1_44 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec24948_5067_1_328 ec24948_5067_1_78

@[reducible] noncomputable def ec24948_5067_1_425 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec24948_5067_1_102 (ec24948_5067_1_388 T)

@[reducible] noncomputable def ec24948_5067_1_463 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec24948_5067_1_256 (ec24948_5067_1_306 (ec24948_5067_1_63 T) ec24948_5067_1_240)

@[reducible] noncomputable def ec24948_5067_1_519 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_5067_1_463 T ec24948_5067_1_243

@[reducible] noncomputable def ec24948_5651_1_2 :
    OfNat.{0} Real (nat_lit 2) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec24948_5651_1_5 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

@[reducible] noncomputable def ec24948_5651_1_19 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

@[reducible] noncomputable def ec24948_5651_1_20 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

@[reducible] noncomputable def ec24948_5651_1_23 :
    OfNat.{0} Real (nat_lit 4) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4)

@[reducible] noncomputable def ec24948_5651_1_25 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec24948_5651_1_31 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 4) → OfNat.{0} Real (nat_lit 4) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 4)

@[reducible] noncomputable def ec24948_5651_1_39 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 2) → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

@[reducible] noncomputable def ec24948_5651_1_47 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec24948_5651_1_50 :
    OfNat.{0} Real (nat_lit 3) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 3)

@[reducible] noncomputable def ec24948_5651_1_65 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec24948_5651_1_67 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int Int.instCommSemiring

@[reducible] noncomputable def ec24948_5651_1_74 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec24948_5651_1_75 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec24948_5651_1_84 :
    Nat.AtLeastTwo (nat_lit 4) → OfNat.{0} Real (nat_lit 4) :=
  ec24948_5651_1_31 Real.instNatCast

@[reducible] noncomputable def ec24948_5651_1_88 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec24948_5651_1_89 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_5651_1_20 T

@[reducible] noncomputable def ec24948_5651_1_96 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec24948_5651_1_98 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec24948_5651_1_110 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec24948_5651_1_112 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec24948_5651_1_121 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec24948_5651_1_125 :
    Real :=
  ec24948_5651_1_5 (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec24948_5651_1_131 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec24948_5651_1_145 :
    Real → Real → Real :=
  ec24948_5651_1_74 (@instHMul.{0} Real Real.instMul)

@[reducible] noncomputable def ec24948_5651_1_149 :
    Real → Real → Real :=
  ec24948_5651_1_75 (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec24948_5651_1_174 :
    Real :=
  ec24948_5651_1_23 (ec24948_5651_1_84 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

@[reducible] noncomputable def ec24948_5651_1_182 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec24948_5651_1_65))

@[reducible] noncomputable def ec24948_5651_1_211 :
    Nat → Real :=
  @Nat.cast.{0} Real ec24948_5651_1_182

@[reducible] noncomputable def ec24948_5651_1_220 :
    Nat → Real → Real :=
  fun (T : Nat) ↦ ec24948_5651_1_145 (ec24948_5651_1_89 T)

@[reducible] noncomputable def ec24948_5651_1_237 :
    Real → Nat → Real :=
  ec24948_5651_1_88 (ec24948_5651_1_25 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

theorem ec24948_5651_1_239 :
    Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec24948_5651_1_112 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instAtLeastTwoHAddOfNat ec24948_5651_1_112 (@Nat.instNeZeroSucc ec24948_5651_1_121)

@[reducible] noncomputable def ec24948_5651_1_250 :
    Real → Real :=
  ec24948_5651_1_145 ec24948_5651_1_131

@[reducible] noncomputable def ec24948_5651_1_279 :
    Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ec24948_5651_1_131

@[reducible] noncomputable def ec24948_5651_1_319 :
    Real :=
  ec24948_5651_1_23 (ec24948_5651_1_84 (@Nat.instAtLeastTwoHAddOfNat ec24948_5651_1_110 (@Nat.instNeZeroSucc ec24948_5651_1_112)))

@[reducible] noncomputable def ec24948_5651_1_339 :
    Real :=
  ec24948_5651_1_2 (ec24948_5651_1_39 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec24948_5651_1_121 (@Nat.instNeZeroSucc ec24948_5651_1_96)))

@[reducible] noncomputable def ec24948_5651_1_406 :
    Real → Real :=
  ec24948_5651_1_145 ec24948_5651_1_339

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


