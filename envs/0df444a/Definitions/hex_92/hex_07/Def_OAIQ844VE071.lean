-- Prove2me | Definitions.hex_92.hex_07.Def_OAIQ844VE071
-- name    : OAIQ844VE071
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:12:39.626423+00:00
-- url     : https://prove2.me/theorems/92074629-77db-56ab-84aa-c09c47772302
-- title:
--   Definitions bundle OAIQ844VE071 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 733 declarations of OpenAI's Lean: 454 definitions, 2 inductive types or structures and 277 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.Inputs`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_271`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_477`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_479`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_488`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_566`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_297`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_322`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_60`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_65`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_66`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_67`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_2503_1_68`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2689_1_22`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2797_1_23`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_34`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_39`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_40`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_2924_1_64`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_366`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_577`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_583` and 416 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CertifiedProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CertifiedProbes.lean), [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean), [`EffectiveVojta_Obstruction_CongruentLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean), [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TranslationPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TranslationPath.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE028`, `OAIQ844VE029`, `OAIQ844VE030`, `OAIQ844VE031`, `OAIQ844VE032`, `OAIQ844VE036`, `OAIQ844VE038`, `OAIQ844VE039` and `OAIQ844VE040` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE085`, `OAIQ844VE092`, `OAIQ844VE093`, `OAIQ844VE094`, `OAIQ844VE095`, `OAIQ844VE097` and `OAIQ844VE098`.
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
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_70.hex_1f.Def_OAIQ844VE029
import Definitions.hex_7e.hex_c1.Def_OAIQ844VE030
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031
import Definitions.hex_ae.hex_ab.Def_OAIQ844VE032
import Definitions.hex_3d.hex_1f.Def_OAIQ844VE036
import Definitions.hex_4c.hex_bc.Def_OAIQ844VE038
import Definitions.hex_1d.hex_8d.Def_OAIQ844VE039
import Definitions.hex_7f.hex_7a.Def_OAIQ844VE040

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CertifiedProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The obstruction for one target

This variant of the arithmetic obstruction in the manuscript uses the cost bounds
for the abc inequality. It uses `⌈exp (1000 X)⌉` labels with one helper per
simulation prime. At a fixed height `H`, probes of polynomially bounded size
must exist for arbitrarily large `T`. This avoids tracking a cutoff on `T`
in the interval `[H, 2 H]`.

The argument uses two probes at every label. At helpers, it compares their
differences. At the target, it bounds the first probe at infinity and the second
at all finite primes. No disjointness or rank condition is required. Certificates
include agreement of jets at the target, with no restriction on the certificate
primes modulo four.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Filter
open Real (exp log)

/-- Small integer vectors at the target and helpers.
`Q` and the divisibility condition are for polarization. -/
structure Inputs (P : ProbeParameters) where
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ P.σ.n
  z : Fin P.σ.N → Axis → ℤ
  small : ∀ x, |(z P.star x : ℝ)| ≤ exp (2 * P.H / P.K)
  tiny : ∀ i, i ≠ P.star → ∀ x, |(z i x : ℝ)| ≤ exp (exp (-390 * P.X) * P.H)
  sim : ∀ i, i ≠ P.star → ∀ x, (P.prime i : ℤ) ^ P.s ∣ z i x - z P.star x

attribute [instance] Inputs.axisFin Inputs.axisDec Inputs.axisNe

/-- Two probes per label, with height control, gain at the target,
and simulation. First probe indexed by `false`, second by `true`. -/
structure Probes (P : ProbeParameters) (T : ℕ) where
  Row : Type
  Col : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [rowDec : DecidableEq Row]
  [colDec : DecidableEq Col]
  [rowNe : Nonempty Row]
  [colNe : Nonempty Col]
  aspect : log (Fintype.card Row) ≤ P.σ.n + log (Fintype.card Col)
  probe : Fin P.σ.N → Bool → Matrix Row Col ℤ
  small : ∀ a r c, |(probe P.star a r c : ℝ)| ≤ exp (3 * T * P.H)
  tiny : ∀ i, i ≠ P.star → ∀ a r c,
    |(probe i a r c : ℝ)| ≤ exp (exp (-160 * P.X) * T * P.H)
  gain : ∃ (e : ℝ) (d : ℤ), d ≠ 0 ∧
    (∀ r c, |(probe P.star false r c : ℝ)| ≤ exp e) ∧
    (∀ r c, d ∣ probe P.star true r c) ∧
    e + P.σ.zeta * T * P.H ≤ log |(d : ℝ)|
  sim : ∀ i, i ≠ P.star → ∀ r c, (P.prime i : ℤ) ^ P.prec T ∣
    (probe i false r c - probe i true r c) -
      (probe P.star false r c - probe P.star true r c)

attribute [instance] Probes.rowFin Probes.colFin
  Probes.rowDec Probes.colDec Probes.rowNe Probes.colNe

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

open OAI.NumberTheory.ABC Decoder Transport Real

open Hermite Filter

variable {P : ProbeParameters}
  {f : ℝ}
  {m ν : ℕ}

theorem ec85815_2805_1_119 :
    ∀ (f : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_2805_1_102 f))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_2805_1_102 f)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_2805_1_102 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_2805_1_102 f))) (And (@LT.lt.{0} Real Real.instLT (ec85815_2805_1_102 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_2805_1_102 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_2805_1_102 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_2805_1_102 f))) (@LE.le.{0} Real Real.instLE (ec85815_2805_1_102 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_2805_1_102 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_2805_1_102 f)

theorem ec85815_2805_1_163 :
    ∀ (f : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_2805_1_102 f)) :=
  fun (f : Real) ↦ (ec85815_2805_1_119 f).2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules f ec85815_2805_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1

@[reducible] noncomputable def ec85815_3236_1_53 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_3236_1_7 f)

@[reducible] noncomputable def ec85815_3236_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_3236_1_31

@[reducible] noncomputable def ec85815_3236_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_3236_1_36

@[reducible] noncomputable def ec85815_3236_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_3236_1_31

@[reducible] noncomputable def ec85815_3236_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec85815_3236_1_36

theorem ec85815_3236_1_102 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec85815_3236_1_124 :
    ∀ (m ν : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_34 m) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_30 ν) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_34 m) → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_30 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_34 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_30 ν) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_34 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_3236_1_30 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_34 m) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_30 ν) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_34 m) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_30 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_34 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_30 ν) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_34 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_30 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_34 m) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_34 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_30 ν) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_30 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_34 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_30 ν)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_34 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_30 ν)))))))))))))) :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_3236_1_34 m) (ec85815_3236_1_30 ν)

@[reducible] noncomputable def ec85815_3236_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_3236_1_68 ec85815_3236_1_35

theorem ec85815_3236_1_146 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec85815_3236_1_190 :
    ∀ (f : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_169 f))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_169 f)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_169 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_169 f))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_169 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_169 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_169 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_169 f))) (@LE.le.{0} Real Real.instLE (ec85815_3236_1_169 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_3236_1_169 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_3236_1_169 f)

theorem ec85815_3236_1_193 :
    ∀ (f y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_3236_1_168 f) → @LE.le.{0} Real Real.instLE (ec85815_3236_1_168 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_168 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_3236_1_168 f) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_3236_1_168 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_3236_1_168 f)

@[reducible] noncomputable def ec85815_4058_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4058_1_21

@[reducible] noncomputable def ec85815_4058_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_4058_1_21

theorem ec85815_4058_1_114 :
    ∀ (f : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_4058_1_101 f))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4058_1_101 f)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4058_1_101 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4058_1_101 f))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4058_1_101 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_4058_1_101 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4058_1_101 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4058_1_101 f))) (@LE.le.{0} Real Real.instLE (ec85815_4058_1_101 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_4058_1_101 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_4058_1_101 f)

theorem ec85815_4058_1_122 :
    @Eq.{1} Real ec85815_4058_1_70 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec85815_4058_1_70 ec85815_4058_1_57 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_4058_1_42)

theorem ec85815_4058_1_145 :
    @LE.le.{0} Real Real.instLE ec85815_4058_1_70 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec85815_4058_1_70 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4058_1_122

theorem ec85815_4452_1_79 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

@[reducible] noncomputable def ec85815_4452_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_4452_1_51

@[reducible] noncomputable def ec85815_4452_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec85815_4452_1_51

@[reducible] noncomputable def ec85815_4452_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec85815_4452_1_50

@[reducible] noncomputable def ec85815_4452_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4452_1_61

@[reducible] noncomputable def ec85815_4452_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4452_1_51

@[reducible] noncomputable def ec85815_4452_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4452_1_51

@[reducible] noncomputable def ec85815_4452_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4452_1_52

@[reducible] noncomputable def ec85815_4452_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec85815_4452_1_61

@[reducible] noncomputable def ec85815_4452_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_4452_1_51

theorem ec85815_4452_1_125 :
    ∀ (t : Int), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@abs.{0} Real Real.lattice Real.instAddGroup (ec85815_4452_1_59 t)) :=
  fun (t : Int) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.false (ec85815_4452_1_59 t)).1

@[reducible] noncomputable def ec85815_4452_1_154 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_97 m)

theorem ec85815_4452_1_338 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec85815_4452_1_438 :
    ∀ (f : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_413 f))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_413 f)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_413 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_413 f))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4452_1_413 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_413 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_413 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_413 f))) (@LE.le.{0} Real Real.instLE (ec85815_4452_1_413 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_413 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_4452_1_413 f)

theorem ec85815_4452_1_446 :
    ∀ (f : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_412 f))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_412 f)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_412 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_412 f))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4452_1_412 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_412 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_412 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_412 f))) (@LE.le.{0} Real Real.instLE (ec85815_4452_1_412 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_4452_1_412 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_4452_1_412 f)

@[reducible] noncomputable def ec85815_4452_1_465 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_4452_1_455

@[reducible] noncomputable def ec85815_4452_1_466 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec85815_4452_1_455

@[reducible] noncomputable def ec85815_4452_1_470 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec85815_4452_1_455

@[reducible] noncomputable def ec85815_4452_1_474 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4452_1_455

@[reducible] noncomputable def ec85815_4452_1_478 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4452_1_455

@[reducible] noncomputable def ec85815_4452_1_479 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec85815_4452_1_455

theorem ec85815_4452_1_489 :
    ∀ (m : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) ec85815_4452_1_415 (ec85815_4452_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_415 (ec85815_4452_1_57 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec85815_4452_1_415 (ec85815_4452_1_57 m)

theorem ec85815_4452_1_517 :
    ∀ (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_4452_1_415 D) D Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4452_1_415 D Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

@[reducible] noncomputable def ec85815_4452_1_547 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4452_1_522

@[reducible] noncomputable def ec85815_4452_1_595 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_204 ec85815_4452_1_466

@[reducible] noncomputable def ec85815_4452_1_617 :
    Int → Real :=
  fun (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_277 t) ec85815_4452_1_465

theorem ec85815_4452_1_660 :
    ∀ (m : Nat) (t : Int), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec85815_4452_1_569 m) (ec85815_4452_1_207 t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_569 m) (ec85815_4452_1_207 t)) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec85815_4452_1_569 m) (ec85815_4452_1_207 t)

theorem ec85815_4452_1_743 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_4452_1_437 (ec85815_4452_1_453 f)) (ec85815_4452_1_453 f) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4452_1_437 (ec85815_4452_1_453 f) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

theorem ec85815_4452_1_791 :
    ∀ (m : Nat) (t : Int) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec85815_4452_1_734 m t)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec85815_4452_1_734 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec85815_4452_1_734 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_79 (nat_lit 2) (ec85815_4452_1_734 m t)

theorem ec85815_4452_1_843 :
    ∀ (D : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_4452_1_530 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) D)) :=
  fun (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4452_1_530 D) D Bool.false (nat_lit 2) (nat_lit 0) (ec85815_4452_1_517 D)

theorem ec85815_4452_1_1083 :
    ∀ (f : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_4452_1_755 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1000) (ec85815_4452_1_453 f))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4452_1_755 f) (ec85815_4452_1_453 f) Bool.false (nat_lit 1000) (nat_lit 0) (ec85815_4452_1_743 f)

theorem ec85815_4452_1_1824 :
    ∀ (m : Nat) (t : Int) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec85815_4452_1_734 m t)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec85815_4452_1_734 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec85815_4452_1_734 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_791 m t

@[reducible] noncomputable def ec85815_4452_1_1826 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_763 m t

@[reducible] noncomputable def ec85815_4452_1_1853 :
    Nat → Int → Real :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_763 m t

@[reducible] noncomputable def ec85815_4825_1_45 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec85815_4825_1_14 f)

@[reducible] noncomputable def ec85815_4825_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4825_1_32

@[reducible] noncomputable def ec85815_4825_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_4825_1_26

@[reducible] noncomputable def ec85815_4825_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4825_1_26

@[reducible] noncomputable def ec85815_4825_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_4825_1_32

theorem ec85815_4825_1_76 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec85815_4825_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4825_1_57 ec85815_4825_1_31

theorem ec85815_4825_1_104 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec85815_4825_1_107 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec85815_4825_1_104.1

theorem ec85815_4825_1_143 :
    ∀ (f : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_4825_1_125 f))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_125 f)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_125 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4825_1_125 f))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_125 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_4825_1_125 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_125 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_4825_1_125 f))) (@LE.le.{0} Real Real.instLE (ec85815_4825_1_125 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_4825_1_125 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_4825_1_125 f)

theorem ec85815_4825_1_247 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_4825_1_130 (ec85815_4825_1_145 f)) (ec85815_4825_1_145 f) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4825_1_130 (ec85815_4825_1_145 f) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

@[reducible] noncomputable def ec85815_5235_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5235_1_14

theorem ec85815_5526_1_21 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 5)

theorem ec85815_5526_1_124 :
    ∀ (b : Nat), @LT.lt.{0} Nat instLTNat ec85815_5526_1_112 b → And (@LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast ec85815_5526_1_112) (@Nat.cast.{0} Real Real.instNatCast b)) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast ec85815_5526_1_112) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@Nat.cast.{0} Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec85815_5526_1_112

@[reducible] noncomputable def ec85815_5526_1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5526_1_66

@[reducible] noncomputable def ec85815_5526_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5526_1_71

@[reducible] noncomputable def ec85815_5526_1_141 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_5526_1_71

@[reducible] noncomputable def ec85815_5526_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec85815_5526_1_66

@[reducible] noncomputable def ec85815_5526_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5526_1_71

@[reducible] noncomputable def ec85815_5526_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec85815_5526_1_70

theorem ec85815_5526_1_199 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec85815_5526_1_294 :
    ∀ (m ν : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_67 m) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_63 ν) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_67 m) → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_63 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5526_1_67 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_63 ν) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5526_1_67 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_63 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_67 m) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_63 ν) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_67 m) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_63 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_67 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_63 ν) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_67 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_63 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_67 m) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_67 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_63 ν) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_63 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_67 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_63 ν)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_67 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_63 ν)))))))))))))) :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν)

@[reducible] noncomputable def ec85815_5526_1_361 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_144 ec85815_5526_1_70

theorem ec85815_5526_1_369 :
    ∀ (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5526_1_99)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5526_1_99)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_5526_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) f → @LE.le.{0} Real Real.instLE f (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f ec85815_5526_1_99) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (f : Real) ↦ (ec85815_5526_1_54 f ec85815_5526_1_99 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec85815_5526_1_374 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec85815_5526_1_381 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec85815_5526_1_374.1

@[reducible] noncomputable def ec85815_5526_1_404 :
    Nat → Nat → Real :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_129 m) (ec85815_5526_1_133 ν)

@[reducible] noncomputable def ec85815_5526_1_428 :
    Nat → Nat → Nat :=
  fun (m ν : Nat) ↦ @Fintype.card.{0} (OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ec85815_5526_1_250 m ν)

theorem ec85815_5526_1_506 :
    ∀ (f : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_5526_1_479 f))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_479 f)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_479 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_5526_1_479 f))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5526_1_479 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_5526_1_479 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_479 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_5526_1_479 f))) (@LE.le.{0} Real Real.instLE (ec85815_5526_1_479 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_5526_1_479 f)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_5526_1_479 f)

@[reducible] noncomputable def ec85815_5526_1_615 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5526_1_594

theorem ec85815_5526_1_677 :
    @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_215 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec85815_5526_1_215 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec85815_5526_1_215 ec85815_5526_1_134 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_5526_1_112))

theorem ec85815_5526_1_911 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_5526_1_581) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec85815_5526_1_581 Bool.false (nat_lit 1000000) (nat_lit 1) ec85815_5526_1_540

theorem ec85815_6426_1_90 :
    ∀ (ν : Nat), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_46 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_6426_1_46 ν)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_46 ν) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_46 ν))) (And (@LT.lt.{0} Real Real.instLT (ec85815_6426_1_46 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_46 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_6426_1_46 ν) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_46 ν))) (@LE.le.{0} Real Real.instLE (ec85815_6426_1_46 ν) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec85815_6426_1_46 ν)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec85815_6426_1_46 ν)

theorem ec85815_6426_1_135 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec85815_6426_1_181 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec85815_6426_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Inv.inv.{0} Real Real.instInv ec85815_6426_1_215) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 2) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_6426_1_215 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

open OAI.NumberTheory.ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open BoxAux

attribute [local instance] s_ne_zero

variable {P : ProbeParameters}

/-! ## Batching and composition -/

/-! ## The padded list -/

@[reducible] noncomputable def ec47247_6950_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_6950_1_47

@[reducible] noncomputable def ec47247_6950_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_6950_1_45

@[reducible] noncomputable def ec47247_6950_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec47247_6950_1_43

@[reducible] noncomputable def ec47247_6950_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec47247_6950_1_41

@[reducible] noncomputable def ec47247_6950_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec47247_6950_1_47

@[reducible] noncomputable def ec47247_6950_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec47247_6950_1_47

@[reducible] noncomputable def ec47247_6950_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_6950_1_48

@[reducible] noncomputable def ec47247_6950_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec47247_6950_1_45

theorem ec47247_6950_1_166 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec47247_6950_1_239 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_6950_1_104 ec47247_6950_1_41

theorem ec47247_6950_1_294 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec47247_6950_1_297 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec47247_6950_1_294.1

@[reducible] noncomputable def ec47247_6950_1_427 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec47247_6950_1_414

@[reducible] noncomputable def ec47247_6950_1_429 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec47247_6950_1_414

@[reducible] noncomputable def ec47247_6950_1_431 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec47247_6950_1_414

@[reducible] noncomputable def ec47247_6950_1_434 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec47247_6950_1_414

@[reducible] noncomputable def ec47247_6950_1_500 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec47247_6950_1_480

@[reducible] noncomputable def ec47247_6950_1_527 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec47247_6950_1_143 ec47247_6950_1_434

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

theorem ec26791_1024_1_70 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec26791_1024_1_150 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec26791_1024_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_1024_1_205 ec26791_1024_1_20) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec26791_1024_1_20) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec26791_1024_1_20) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_1024_1_205 ec26791_1024_1_20 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec26791_1024_1_349 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_1024_1_254) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec26791_1024_1_254 Bool.false (nat_lit 10000000000) (nat_lit 1) ec26791_1024_1_236

theorem ec26791_1900_1_77 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec26791_1900_1_165 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec26791_1900_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_1900_1_221 ec26791_1900_1_30) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec26791_1900_1_30) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec26791_1900_1_30) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_1900_1_221 ec26791_1900_1_30 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec26791_1900_1_382 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_1900_1_277) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec26791_1900_1_277 Bool.false (nat_lit 10000000000) (nat_lit 1) ec26791_1900_1_256

theorem ec26791_1964_1_86 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec26791_1964_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec26791_1964_1_17)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_1964_1_64 ec26791_1964_1_17 Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_1964_1_41 ec26791_1964_1_9 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

theorem ec26791_2035_1_77 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec26791_2035_1_164 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec26791_2035_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_2035_1_219 ec26791_2035_1_26) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec26791_2035_1_26) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec26791_2035_1_26) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_2035_1_219 ec26791_2035_1_26 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec26791_2035_1_382 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_2035_1_277) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec26791_2035_1_277 Bool.false (nat_lit 10000000000) (nat_lit 1) ec26791_2035_1_257

theorem ec26791_2104_1_92 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec26791_2104_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec26791_2104_1_13)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_2104_1_68 ec26791_2104_1_13 Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_2104_1_37 ec26791_2104_1_7 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

theorem ec26791_2686_1_78 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec26791_2686_1_165 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec26791_2686_1_257 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_2686_1_221 ec26791_2686_1_22) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec26791_2686_1_22) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec26791_2686_1_22) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_2686_1_221 ec26791_2686_1_22 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec26791_2686_1_382 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec26791_2686_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec26791_2686_1_276 Bool.false (nat_lit 10000000000) (nat_lit 1) ec26791_2686_1_257

theorem ec26791_2786_1_147 :
    ∀ (k n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec26791_2786_1_140 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_2786_1_140 k) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) n k) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) d k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_2786_1_140

theorem ec26791_2786_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_2786_1_140 ec26791_2786_1_46) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec26791_2786_1_46) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec26791_2786_1_46) :=
  ec26791_2786_1_147 ec26791_2786_1_46 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec26791_2786_1_308 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec26791_2786_1_205) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec26791_2786_1_55)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec26791_2786_1_205 ec26791_2786_1_55 Bool.false (nat_lit 10000000000) (nat_lit 0) ec26791_2786_1_176

theorem ec26791_3356_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_3356_1_46 ec26791_3356_1_15) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec26791_3356_1_15) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec26791_3356_1_15) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_3356_1_46 ec26791_3356_1_15 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec26791_4107_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_4107_1_36 ec26791_4107_1_12) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec26791_4107_1_12) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec26791_4107_1_12) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_4107_1_36 ec26791_4107_1_12 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec26791_4174_1_54 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_4174_1_37 ec26791_4174_1_11) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec26791_4174_1_11) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec26791_4174_1_11) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_4174_1_37 ec26791_4174_1_11 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec26791_4298_1_21 :
    ∀ (k n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec26791_4298_1_20 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec26791_4298_1_20 k) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) n k) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) d k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec26791_4298_1_20

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

@[reducible] noncomputable def ec99356_656_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_656_1_17

@[reducible] noncomputable def ec99356_656_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_656_1_17

@[reducible] noncomputable def ec99356_656_1_22 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_656_1_12

@[reducible] noncomputable def ec99356_656_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_656_1_12

theorem ec99356_656_1_25 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99356_656_1_17), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 s ec99356_656_1_17 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec99356_656_1_17

@[reducible] noncomputable def ec99356_656_1_26 :
    Nat :=
  ec99356_656_1_19 (nat_lit 1)

@[reducible] noncomputable def ec99356_656_1_27 :
    Nat :=
  ec99356_656_1_20 (nat_lit 1)

theorem ec99356_656_1_28 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99356_656_1_17) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99356_656_1_17 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_656_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec99356_656_1_17

@[reducible] noncomputable def ec99356_656_1_33 :
    Nat :=
  ec99356_656_1_22 (nat_lit 1)

@[reducible] noncomputable def ec99356_656_1_35 :
    Nat :=
  ec99356_656_1_23 (nat_lit 1)

theorem ec99356_656_1_36 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99356_656_1_17) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99356_656_1_17 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_656_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec99356_656_1_17

theorem ec99356_656_1_37 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99356_656_1_17) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec99356_656_1_17

@[reducible] noncomputable def ec99356_656_1_43 :
    Nat :=
  Nat.add (nat_lit 0) ec99356_656_1_26

@[reducible] noncomputable def ec99356_656_1_46 :
    Nat :=
  ec99356_656_1_22 ec99356_656_1_1

@[reducible] noncomputable def ec99356_656_1_48 :
    Nat :=
  ec99356_656_1_20 ec99356_656_1_2

@[reducible] noncomputable def ec99356_656_1_49 :
    Nat :=
  Nat.add (nat_lit 0) ec99356_656_1_33

@[reducible] noncomputable def ec99356_656_1_50 :
    Nat :=
  ec99356_656_1_19 ec99356_656_1_2

@[reducible] noncomputable def ec99356_656_1_51 :
    Nat :=
  Nat.mul (nat_lit 2) ec99356_656_1_27

@[reducible] noncomputable def ec99356_656_1_52 :
    Nat :=
  Nat.mul (nat_lit 69) ec99356_656_1_35

@[reducible] noncomputable def ec99356_656_1_58 :
    Nat :=
  Nat.mul (nat_lit 100) ec99356_656_1_46

@[reducible] noncomputable def ec99356_656_1_61 :
    Nat :=
  Nat.mul (nat_lit 2) ec99356_656_1_48

@[reducible] noncomputable def ec99356_656_1_62 :
    Nat :=
  Nat.add (nat_lit 0) ec99356_656_1_50

@[reducible] noncomputable def ec99356_656_1_64 :
    Nat :=
  ec99356_656_1_5 ec99356_656_1_43

@[reducible] noncomputable def ec99356_656_1_65 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec99356_656_1_49

@[reducible] noncomputable def ec99356_656_1_67 :
    Nat :=
  ec99356_656_1_5 ec99356_656_1_62

theorem ec99356_656_1_70 :
    ∀ (e : Int), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec99356_656_1_39 → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec99356_656_1_39 (ec99356_656_1_18 e))) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec99356_656_1_39 (ec99356_656_1_18 e))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec99356_656_1_18 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99356_656_1_39))) (And (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec99356_656_1_18 e)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec99356_656_1_39 (ec99356_656_1_18 e)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec99356_656_1_39 → @LE.le.{0} Real Real.instLE ec99356_656_1_39 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec99356_656_1_18 e)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec99356_656_1_39 (ec99356_656_1_18 e)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (e : Int) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec99356_656_1_39 (ec99356_656_1_18 e)).2

theorem ec99356_656_1_71 :
    ∀ (e : Int), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec99356_656_1_39 (ec99356_656_1_18 e))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (ec99356_656_1_18 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99356_656_1_39)) :=
  fun (e : Int) ↦ (ec99356_656_1_70 e).2.1

theorem ec99356_656_1_72 :
    ∀ (e : Int), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_16 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_41 e)) :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99356_656_1_16 e) (ec99356_656_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_natAbs e)

@[reducible] noncomputable def ec99356_656_1_74 :
    Nat :=
  Nat.add ec99356_656_1_61 ec99356_656_1_26

@[reducible] noncomputable def ec99356_656_1_76 :
    Nat :=
  Nat.add ec99356_656_1_51 ec99356_656_1_50

@[reducible] noncomputable def ec99356_656_1_80 :
    Nat :=
  Nat.add ec99356_656_1_52 ec99356_656_1_58

theorem ec99356_656_1_82 :
    @Eq.{1} Real ec99356_656_1_81 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec99356_656_1_81 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec99356_656_1_81

theorem ec99356_656_1_83 :
    ∀ (y a b c : Real), @Eq.{1} Real ec99356_656_1_81 a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec99356_656_1_81 y) c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec99356_656_1_81

@[reducible] noncomputable def ec99356_656_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99356_656_1_81

@[reducible] noncomputable def ec99356_656_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_656_1_85

@[reducible] noncomputable def ec99356_656_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_656_1_85

@[reducible] noncomputable def ec99356_656_1_91 :
    Nat :=
  ec99356_656_1_88 (nat_lit 1)

@[reducible] noncomputable def ec99356_656_1_93 :
    Nat :=
  ec99356_656_1_87 (nat_lit 1)

@[reducible] noncomputable def ec99356_656_1_95 :
    Nat :=
  ec99356_656_1_88 ec99356_656_1_4

@[reducible] noncomputable def ec99356_656_1_97 :
    Nat :=
  ec99356_656_1_87 ec99356_656_1_4

@[reducible] noncomputable def ec99356_656_1_98 :
    Int → Real :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec99356_656_1_92 e)

@[reducible] noncomputable def ec99356_656_1_100 :
    Real → Real :=
  ec99356_656_1_29 ec99356_656_1_81

@[reducible] noncomputable def ec99356_656_1_101 :
    Nat :=
  Nat.mul (nat_lit 69) ec99356_656_1_97

@[reducible] noncomputable def ec99356_656_1_103 :
    Nat :=
  ec99356_656_1_88 ec99356_656_1_15

@[reducible] noncomputable def ec99356_656_1_104 :
    Nat :=
  Nat.add (nat_lit 0) ec99356_656_1_95

@[reducible] noncomputable def ec99356_656_1_105 :
    Nat :=
  ec99356_656_1_87 ec99356_656_1_15

@[reducible] noncomputable def ec99356_656_1_106 :
    Nat :=
  ec99356_656_1_88 ec99356_656_1_31

@[reducible] noncomputable def ec99356_656_1_107 :
    Nat :=
  Nat.mul (nat_lit 100) ec99356_656_1_103

@[reducible] noncomputable def ec99356_656_1_108 :
    Nat :=
  ec99356_656_1_87 ec99356_656_1_31

@[reducible] noncomputable def ec99356_656_1_110 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1310)) ec99356_656_1_104

@[reducible] noncomputable def ec99356_656_1_112 :
    Nat :=
  ec99356_656_1_88 ec99356_656_1_53

@[reducible] noncomputable def ec99356_656_1_113 :
    Nat :=
  Nat.mul (nat_lit 100) ec99356_656_1_106

@[reducible] noncomputable def ec99356_656_1_114 :
    Nat :=
  ec99356_656_1_87 ec99356_656_1_53

@[reducible] noncomputable def ec99356_656_1_115 :
    Real :=
  ec99356_656_1_100 ec99356_656_1_21

@[reducible] noncomputable def ec99356_656_1_116 :
    Nat :=
  ec99356_656_1_87 ec99356_656_1_63

@[reducible] noncomputable def ec99356_656_1_118 :
    Nat :=
  ec99356_656_1_88 ec99356_656_1_63

@[reducible] noncomputable def ec99356_656_1_120 :
    Nat :=
  ec99356_656_1_88 ec99356_656_1_66

@[reducible] noncomputable def ec99356_656_1_121 :
    Nat :=
  ec99356_656_1_87 ec99356_656_1_66

@[reducible] noncomputable def ec99356_656_1_123 :
    Nat :=
  ec99356_656_1_88 ec99356_656_1_68

@[reducible] noncomputable def ec99356_656_1_124 :
    Nat :=
  ec99356_656_1_87 ec99356_656_1_68

@[reducible] noncomputable def ec99356_656_1_125 :
    Nat :=
  Nat.mul (nat_lit 69) ec99356_656_1_124

@[reducible] noncomputable def ec99356_656_1_126 :
    Nat :=
  ec99356_656_1_87 ec99356_656_1_73

@[reducible] noncomputable def ec99356_656_1_127 :
    Nat :=
  ec99356_656_1_88 ec99356_656_1_73

theorem ec99356_656_1_128 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 ec99356_656_1_117 ec99356_656_1_17 ec99356_656_1_117 :=
  ec99356_656_1_25 ec99356_656_1_117

theorem ec99356_656_1_130 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 ec99356_656_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99356_656_1_17 ec99356_656_1_117) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_656_1_17 d) :=
  ec99356_656_1_28 ec99356_656_1_117

theorem ec99356_656_1_131 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 ec99356_656_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99356_656_1_17 ec99356_656_1_117) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_656_1_17 d) :=
  ec99356_656_1_36 ec99356_656_1_117

@[reducible] noncomputable def ec99356_656_1_132 :
    Nat :=
  ec99356_656_1_88 ec99356_656_1_75

@[reducible] noncomputable def ec99356_656_1_134 :
    Nat :=
  ec99356_656_1_87 ec99356_656_1_75

theorem ec99356_656_1_135 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_656_1_12 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119

theorem ec99356_656_1_137 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_656_1_12 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119

theorem ec99356_656_1_138 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119 ec99356_656_1_12 ec99356_656_1_119 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119

theorem ec99356_656_1_139 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 (ec99356_656_1_122 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99356_656_1_17 (ec99356_656_1_122 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_656_1_17 d) :=
  fun (A : Real) ↦ ec99356_656_1_36 (ec99356_656_1_122 A)

@[reducible] noncomputable def ec99356_656_1_140 :
    Nat :=
  ec99356_656_1_87 ec99356_656_1_79

theorem ec99356_656_1_142 :
    ∀ (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 (ec99356_656_1_122 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99356_656_1_17 (ec99356_656_1_122 A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_656_1_17 d) :=
  fun (A : Real) ↦ ec99356_656_1_28 (ec99356_656_1_122 A)

theorem ec99356_656_1_143 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 (ec99356_656_1_122 A) ec99356_656_1_17 (ec99356_656_1_122 A) :=
  fun (A : Real) ↦ ec99356_656_1_25 (ec99356_656_1_122 A)

@[reducible] noncomputable def ec99356_656_1_144 :
    Nat :=
  ec99356_656_1_88 ec99356_656_1_79

@[reducible] noncomputable def ec99356_656_1_145 :
    Nat :=
  Nat.mul (nat_lit 2) ec99356_656_1_140

@[reducible] noncomputable def ec99356_656_1_146 :
    Int → Real :=
  fun (e : Int) ↦ ec99356_656_1_100 (ec99356_656_1_78 e)

@[reducible] noncomputable def ec99356_656_1_147 :
    Nat :=
  Nat.add ec99356_656_1_105 ec99356_656_1_91

theorem ec99356_656_1_148 :
    ∀ (A : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99356_656_1_99 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) A)) :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec99356_656_1_99 A) A Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99356_656_1_77 A Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

@[reducible] noncomputable def ec99356_656_1_149 :
    Nat :=
  ec99356_656_1_7 ec99356_656_1_147

@[reducible] noncomputable def ec99356_656_1_150 :
    Nat :=
  Nat.add ec99356_656_1_93 ec99356_656_1_112

@[reducible] noncomputable def ec99356_656_1_151 :
    Nat :=
  Nat.add ec99356_656_1_108 ec99356_656_1_103

@[reducible] noncomputable def ec99356_656_1_152 :
    Nat :=
  ec99356_656_1_7 ec99356_656_1_150

@[reducible] noncomputable def ec99356_656_1_153 :
    Nat :=
  Nat.add ec99356_656_1_101 ec99356_656_1_113

@[reducible] noncomputable def ec99356_656_1_154 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1899)) ec99356_656_1_151

theorem ec99356_656_1_155 :
    ∀ (e : Int), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_96 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_90 e)) :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99356_656_1_96 e) (ec99356_656_1_90 e) (ec99356_656_1_59 e)

@[reducible] noncomputable def ec99356_656_1_156 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18)) ec99356_656_1_153

@[reducible] noncomputable def ec99356_656_1_157 :
    Nat :=
  Nat.add ec99356_656_1_114 ec99356_656_1_118

@[reducible] noncomputable def ec99356_656_1_158 :
    Nat :=
  ec99356_656_1_7 ec99356_656_1_157

@[reducible] noncomputable def ec99356_656_1_159 :
    Nat :=
  Nat.add ec99356_656_1_125 ec99356_656_1_107

@[reducible] noncomputable def ec99356_656_1_161 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec99356_656_1_159

@[reducible] noncomputable def ec99356_656_1_162 :
    Nat :=
  Nat.add ec99356_656_1_121 ec99356_656_1_123

@[reducible] noncomputable def ec99356_656_1_163 :
    Nat :=
  Nat.add ec99356_656_1_116 ec99356_656_1_127

@[reducible] noncomputable def ec99356_656_1_164 :
    Nat :=
  ec99356_656_1_7 ec99356_656_1_163

@[reducible] noncomputable def ec99356_656_1_165 :
    Nat :=
  ec99356_656_1_8 ec99356_656_1_162

@[reducible] noncomputable def ec99356_656_1_166 :
    Nat :=
  Nat.add ec99356_656_1_145 ec99356_656_1_120

@[reducible] noncomputable def ec99356_656_1_167 :
    Nat :=
  Nat.add ec99356_656_1_126 ec99356_656_1_132

@[reducible] noncomputable def ec99356_656_1_168 :
    Nat :=
  ec99356_656_1_7 ec99356_656_1_167

@[reducible] noncomputable def ec99356_656_1_169 :
    Nat :=
  ec99356_656_1_8 ec99356_656_1_166

@[reducible] noncomputable def ec99356_656_1_170 :
    Nat :=
  Nat.add ec99356_656_1_134 ec99356_656_1_144

@[reducible] noncomputable def ec99356_656_1_171 :
    Nat :=
  ec99356_656_1_7 ec99356_656_1_170

@[reducible] noncomputable def ec99356_656_1_172 :
    Nat :=
  Nat.add ec99356_656_1_110 ec99356_656_1_156

theorem ec99356_656_1_174 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 ec99356_656_1_117 ec99356_656_1_2 ec99356_656_1_57 :=
  ec99356_656_1_37 ec99356_656_1_117 ec99356_656_1_2 ec99356_656_1_77 ec99356_656_1_57 ec99356_656_1_128

theorem ec99356_656_1_175 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119 ec99356_656_1_1 ec99356_656_1_60 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119 ec99356_656_1_1 ec99356_656_1_81 ec99356_656_1_60 ec99356_656_1_138

theorem ec99356_656_1_176 :
    ∀ (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99356_656_1_17 (ec99356_656_1_122 A) ec99356_656_1_2 (ec99356_656_1_111 A) :=
  fun (A : Real) ↦ ec99356_656_1_37 (ec99356_656_1_122 A) ec99356_656_1_2 A (ec99356_656_1_111 A) (ec99356_656_1_143 A)

@[reducible] noncomputable def ec99356_656_1_179 :
    Nat :=
  Nat.add ec99356_656_1_169 ec99356_656_1_149

@[reducible] noncomputable def ec99356_656_1_180 :
    Nat :=
  Nat.add ec99356_656_1_168 ec99356_656_1_154

@[reducible] noncomputable def ec99356_656_1_181 :
    Nat :=
  Nat.add ec99356_656_1_171 ec99356_656_1_152

@[reducible] noncomputable def ec99356_656_1_183 :
    Nat :=
  Nat.add ec99356_656_1_161 ec99356_656_1_172

@[reducible] noncomputable def ec99356_656_1_185 :
    Nat :=
  Nat.add ec99356_656_1_158 ec99356_656_1_180

@[reducible] noncomputable def ec99356_656_1_186 :
    Nat :=
  Nat.add ec99356_656_1_164 ec99356_656_1_179

@[reducible] noncomputable def ec99356_656_1_188 :
    Nat :=
  Nat.add ec99356_656_1_165 ec99356_656_1_181

theorem ec99356_656_1_189 :
    ∀ (e : Int), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec99356_656_1_38 e) ec99356_656_1_81) (ec99356_656_1_146 e) :=
  fun (e : Int) ↦ ec99356_656_1_45 e ec99356_656_1_81 (ec99356_656_1_78 e) ec99356_656_1_115 (ec99356_656_1_146 e) (ec99356_656_1_42 e) ec99356_656_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec99356_656_1_81 (ec99356_656_1_78 e) ec99356_656_1_21 (ec99356_656_1_78 e) (ec99356_656_1_84 e))

theorem ec99356_656_1_193 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_85 (ec99356_656_1_192 e A) :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A)

theorem ec99356_656_1_195 :
    ∀ (e : Int) (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_656_1_85 d) :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A)

theorem ec99356_656_1_196 :
    ∀ (e : Int) (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_656_1_85 d) :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A)

theorem ec99356_656_1_197 :
    ∀ (e : Int) (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) d t :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A)

theorem ec99356_656_1_198 :
    ∀ (e : Int) (A : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add k l) (Bool.or s t) :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99356_656_1_194 e A)

theorem ec99356_656_1_199 :
    ∀ (e : Int) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add k l) Bool.false :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99356_656_1_194 e A)

theorem ec99356_656_1_200 :
    ∀ (e : Int) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add k l) Bool.false :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99356_656_1_194 e A)

theorem ec99356_656_1_201 :
    ∀ (e : Int) (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec99356_656_1_194 e A)

theorem ec99356_656_1_202 :
    ∀ (e : Int) (A x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99356_656_1_194 e A)

theorem ec99356_656_1_203 :
    ∀ (e : Int) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add k l) Bool.true :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec99356_656_1_194 e A)

theorem ec99356_656_1_204 :
    ∀ (e : Int) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add k l) Bool.false :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec99356_656_1_194 e A)

theorem ec99356_656_1_205 :
    ∀ (e : Int) (A : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.mul (Nat.succ n) k) s :=
  fun (e : Int) (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99356_656_1_194 e A)

@[reducible] noncomputable def ec99356_656_1_206 :
    Nat :=
  Nat.add ec99356_656_1_183 ec99356_656_1_188

@[reducible] noncomputable def ec99356_656_1_207 :
    Nat :=
  Nat.add ec99356_656_1_186 ec99356_656_1_185

theorem ec99356_656_1_208 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_79 (ec99356_656_1_191 e A) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_197 e A ec99356_656_1_79 A (ec99356_656_1_191 e A) (ec99356_656_1_193 e A)

theorem ec99356_656_1_209 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_656_1_81 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec99356_656_1_12 ec99356_656_1_119 (Nat.add ec99356_656_1_65 ec99356_656_1_80) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_656_1_81 (nat_lit 0) (ec99356_656_1_23 ec99356_656_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99356_656_1_136) (ec99356_656_1_135 ec99356_656_1_1 ec99356_656_1_81 ec99356_656_1_60 ec99356_656_1_138) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99356_656_1_136 ec99356_656_1_65 ec99356_656_1_80 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99356_656_1_136 ec99356_656_1_49 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec99356_656_1_136 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_656_1_21 (nat_lit 0) ec99356_656_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99356_656_1_136) (ec99356_656_1_137 (nat_lit 1) ec99356_656_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec99356_656_1_175) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_656_1_21 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99356_656_1_136 ec99356_656_1_40 ec99356_656_1_86 ec99356_656_1_52 ec99356_656_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99356_656_1_136 ec99356_656_1_21 ec99356_656_1_35 (nat_lit 69) (ec99356_656_1_135 (nat_lit 1) ec99356_656_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec99356_656_1_175)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99356_656_1_136 ec99356_656_1_81 ec99356_656_1_46 (nat_lit 100) (ec99356_656_1_137 ec99356_656_1_1 ec99356_656_1_81 ec99356_656_1_60 ec99356_656_1_138)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

theorem ec99356_656_1_210 :
    ∀ (e : Int), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_96 e) :=
  fun (e : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_90 e) (ec99356_656_1_96 e) ((ec99356_656_1_70 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec99356_656_1_17 ec99356_656_1_117 (Nat.add ec99356_656_1_64 ec99356_656_1_76) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_656_1_77 (nat_lit 0) ec99356_656_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec99356_656_1_129) (ec99356_656_1_131 ec99356_656_1_2 ec99356_656_1_77 ec99356_656_1_57 ec99356_656_1_128) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99356_656_1_129 ec99356_656_1_64 ec99356_656_1_76 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99356_656_1_129 ec99356_656_1_43 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99356_656_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_656_1_21 (nat_lit 0) ec99356_656_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec99356_656_1_129) (ec99356_656_1_130 (nat_lit 1) ec99356_656_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec99356_656_1_174) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec99356_656_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99356_656_1_21) ec99356_656_1_77 ec99356_656_1_51 ec99356_656_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99356_656_1_129 ec99356_656_1_21 ec99356_656_1_27 (nat_lit 2) (ec99356_656_1_131 (nat_lit 1) ec99356_656_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec99356_656_1_174)) (ec99356_656_1_130 ec99356_656_1_2 ec99356_656_1_77 ec99356_656_1_57 ec99356_656_1_128) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec99356_656_1_77 ec99356_656_1_21 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99356_656_1_96 e) (ec99356_656_1_90 e) (ec99356_656_1_59 e))

theorem ec99356_656_1_211 :
    ∀ (e : Int), @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_96 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_16 e)) :=
  fun (e : Int) (he : @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99356_656_1_96 e) (ec99356_656_1_16 e) (ec99356_656_1_177 e he) (ec99356_656_1_210 e)

theorem ec99356_656_1_212 :
    ∀ (e : Int), @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → ∀ (A : Real), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp A) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_41 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp A)) :=
  fun (e : Int) (he : @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (A : Real) (he' : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp A)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec99356_656_1_41 e) (Real.exp A) he' (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_16 e) (ec99356_656_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_96 e) (ec99356_656_1_16 e) (ec99356_656_1_210 e) (ec99356_656_1_177 e he)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99356_656_1_16 e) (ec99356_656_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_natAbs e)))

theorem ec99356_656_1_213 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_75 (ec99356_656_1_190 e A) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_197 e A ec99356_656_1_75 (ec99356_656_1_10 A) (ec99356_656_1_190 e A) (ec99356_656_1_208 e A)

theorem ec99356_656_1_214 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_73 (ec99356_656_1_187 e A) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_197 e A ec99356_656_1_73 (ec99356_656_1_55 e) (ec99356_656_1_187 e A) (ec99356_656_1_213 e A)

theorem ec99356_656_1_215 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_68 (ec99356_656_1_184 e A) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_197 e A ec99356_656_1_68 (ec99356_656_1_38 e) (ec99356_656_1_184 e A) (ec99356_656_1_214 e A)

theorem ec99356_656_1_216 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_66 (ec99356_656_1_182 e) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_197 e A ec99356_656_1_66 (ec99356_656_1_99 A) (ec99356_656_1_182 e) (ec99356_656_1_215 e A)

theorem ec99356_656_1_217 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_63 (ec99356_656_1_178 e) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_197 e A ec99356_656_1_63 (ec99356_656_1_32 e) (ec99356_656_1_178 e) (ec99356_656_1_216 e A)

theorem ec99356_656_1_218 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_53 (ec99356_656_1_173 e) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_197 e A ec99356_656_1_53 (ec99356_656_1_102 e) (ec99356_656_1_173 e) (ec99356_656_1_217 e A)

theorem ec99356_656_1_219 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_31 (ec99356_656_1_160 e) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_197 e A ec99356_656_1_31 ec99356_656_1_81 (ec99356_656_1_160 e) (ec99356_656_1_218 e A)

theorem ec99356_656_1_220 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_15 (ec99356_656_1_133 e) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_197 e A ec99356_656_1_15 (ec99356_656_1_92 e) (ec99356_656_1_133 e) (ec99356_656_1_219 e A)

theorem ec99356_656_1_221 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A)) (ec99356_656_1_92 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_656_1_85 ec99356_656_1_15) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_195 e A ec99356_656_1_15 (ec99356_656_1_92 e) (ec99356_656_1_133 e) (ec99356_656_1_219 e A)

theorem ec99356_656_1_222 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_4 (ec99356_656_1_109 e) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_197 e A ec99356_656_1_4 ec99356_656_1_21 (ec99356_656_1_109 e) (ec99356_656_1_220 e A)

theorem ec99356_656_1_223 :
    ∀ (e : Int) (A : Real), @LE.le.{0} Real Real.instLE ec99356_656_1_81 (ec99356_656_1_92 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_108 ec99356_656_1_103) Bool.false :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_199 e A ec99356_656_1_81 (ec99356_656_1_92 e) ec99356_656_1_108 ec99356_656_1_103 (ec99356_656_1_196 e A ec99356_656_1_31 ec99356_656_1_81 (ec99356_656_1_160 e) (ec99356_656_1_218 e A)) (ec99356_656_1_221 e A)

theorem ec99356_656_1_224 :
    ∀ (e : Int), @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.mul (Nat.succ (nat_lit 6899)) ec99356_656_1_157) Bool.false :=
  fun (e : Int) (he : @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (A : Real) ↦ ec99356_656_1_205 e A ec99356_656_1_157 Bool.false (nat_lit 6899) (ec99356_656_1_199 e A (ec99356_656_1_102 e) (ec99356_656_1_32 e) ec99356_656_1_114 ec99356_656_1_118 (ec99356_656_1_196 e A ec99356_656_1_53 (ec99356_656_1_102 e) (ec99356_656_1_173 e) (ec99356_656_1_217 e A)) (ec99356_656_1_195 e A ec99356_656_1_63 (ec99356_656_1_32 e) (ec99356_656_1_178 e) (ec99356_656_1_216 e A)) (ec99356_656_1_211 e he))

theorem ec99356_656_1_225 :
    ∀ (e : Int) (A : Real), @Eq.{1} Real (ec99356_656_1_102 e) (ec99356_656_1_94 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_93 ec99356_656_1_112) Bool.false :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_200 e A (ec99356_656_1_94 e) (ec99356_656_1_102 e) ec99356_656_1_93 ec99356_656_1_112 (ec99356_656_1_196 e A (nat_lit 1) (ec99356_656_1_94 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 233644)) (ec99356_656_1_222 e A)) (ec99356_656_1_195 e A ec99356_656_1_53 (ec99356_656_1_102 e) (ec99356_656_1_173 e) (ec99356_656_1_217 e A))

theorem ec99356_656_1_226 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_93 ec99356_656_1_112) Bool.false :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_225 e A (ec99356_656_1_155 e)

theorem ec99356_656_1_227 :
    ∀ (e : Int), @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → ∀ (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) ec99356_656_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_158 ec99356_656_1_180) (Bool.or Bool.false Bool.false) :=
  fun (e : Int) (he : @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (A : Real) ↦ ec99356_656_1_198 e A ec99356_656_1_158 ec99356_656_1_180 Bool.false Bool.false (ec99356_656_1_224 e he A)

theorem ec99356_656_1_228 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.mul (Nat.succ (nat_lit 6899)) ec99356_656_1_150) Bool.false :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_205 e A ec99356_656_1_150 Bool.false (nat_lit 6899) (ec99356_656_1_226 e A)

theorem ec99356_656_1_229 :
    ∀ (e : Int) (A : Real), @LT.lt.{0} Real Real.instLT ec99356_656_1_40 ec99356_656_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_101 ec99356_656_1_113) Bool.true :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_203 e A ec99356_656_1_40 ec99356_656_1_86 ec99356_656_1_101 ec99356_656_1_113 (ec99356_656_1_202 e A ec99356_656_1_21 ec99356_656_1_97 (nat_lit 69) (ec99356_656_1_196 e A ec99356_656_1_4 ec99356_656_1_21 (ec99356_656_1_109 e) (ec99356_656_1_220 e A))) (ec99356_656_1_201 e A ec99356_656_1_81 ec99356_656_1_106 (nat_lit 100) (ec99356_656_1_195 e A ec99356_656_1_31 ec99356_656_1_81 (ec99356_656_1_160 e) (ec99356_656_1_218 e A)))

theorem ec99356_656_1_230 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_101 ec99356_656_1_113) Bool.true :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_229 e A OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec99356_656_1_231 :
    ∀ (e : Int) (A : Real), @Eq.{1} Real (ec99356_656_1_94 e) (ec99356_656_1_92 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_105 ec99356_656_1_91) Bool.false :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_200 e A (ec99356_656_1_92 e) (ec99356_656_1_94 e) ec99356_656_1_105 ec99356_656_1_91 (ec99356_656_1_196 e A ec99356_656_1_15 (ec99356_656_1_92 e) (ec99356_656_1_133 e) (ec99356_656_1_219 e A)) (ec99356_656_1_195 e A (nat_lit 1) (ec99356_656_1_94 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 233644)) (ec99356_656_1_222 e A))

theorem ec99356_656_1_232 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_105 ec99356_656_1_91) Bool.false :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_231 e A (ec99356_656_1_71 e)

theorem ec99356_656_1_233 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.mul (Nat.succ (nat_lit 18)) ec99356_656_1_153) Bool.true :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_205 e A ec99356_656_1_153 Bool.true (nat_lit 18) (ec99356_656_1_230 e A)

theorem ec99356_656_1_234 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.mul (Nat.succ (nat_lit 6899)) ec99356_656_1_147) Bool.false :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_205 e A ec99356_656_1_147 Bool.false (nat_lit 6899) (ec99356_656_1_232 e A)

theorem ec99356_656_1_235 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_171 ec99356_656_1_152) (Bool.or Bool.false Bool.false) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_198 e A ec99356_656_1_171 ec99356_656_1_152 Bool.false Bool.false (ec99356_656_1_205 e A ec99356_656_1_170 Bool.false (nat_lit 6899) (ec99356_656_1_204 e A (ec99356_656_1_10 A) A ec99356_656_1_134 ec99356_656_1_144 (ec99356_656_1_196 e A ec99356_656_1_75 (ec99356_656_1_10 A) (ec99356_656_1_190 e A) (ec99356_656_1_208 e A)) (ec99356_656_1_195 e A ec99356_656_1_79 A (ec99356_656_1_191 e A) (ec99356_656_1_193 e A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false A).2)) (ec99356_656_1_228 e A)

theorem ec99356_656_1_236 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_169 ec99356_656_1_149) (Bool.or Bool.false Bool.false) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_198 e A ec99356_656_1_169 ec99356_656_1_149 Bool.false Bool.false (ec99356_656_1_205 e A ec99356_656_1_166 Bool.false (nat_lit 3449) (ec99356_656_1_200 e A (ec99356_656_1_3 A) (ec99356_656_1_99 A) ec99356_656_1_145 ec99356_656_1_120 (ec99356_656_1_202 e A A ec99356_656_1_140 (nat_lit 2) (ec99356_656_1_196 e A ec99356_656_1_79 A (ec99356_656_1_191 e A) (ec99356_656_1_193 e A))) (ec99356_656_1_195 e A ec99356_656_1_66 (ec99356_656_1_99 A) (ec99356_656_1_182 e) (ec99356_656_1_215 e A)) (ec99356_656_1_148 A))) (ec99356_656_1_234 e A)

theorem ec99356_656_1_237 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_110 ec99356_656_1_156) (Bool.or Bool.true Bool.true) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_198 e A ec99356_656_1_110 ec99356_656_1_156 Bool.true Bool.true (ec99356_656_1_205 e A ec99356_656_1_104 Bool.true (nat_lit 1310) (ec99356_656_1_203 e A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_656_1_21 (nat_lit 0) ec99356_656_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99356_656_1_194 e A)) (ec99356_656_1_195 e A ec99356_656_1_4 ec99356_656_1_21 (ec99356_656_1_109 e) (ec99356_656_1_220 e A)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec99356_656_1_233 e A)

theorem ec99356_656_1_238 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_164 ec99356_656_1_179) (Bool.or Bool.false Bool.false) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_198 e A ec99356_656_1_164 ec99356_656_1_179 Bool.false Bool.false (ec99356_656_1_205 e A ec99356_656_1_163 Bool.false (nat_lit 6899) (ec99356_656_1_204 e A (ec99356_656_1_32 e) (ec99356_656_1_55 e) ec99356_656_1_116 ec99356_656_1_127 (ec99356_656_1_196 e A ec99356_656_1_63 (ec99356_656_1_32 e) (ec99356_656_1_178 e) (ec99356_656_1_216 e A)) (ec99356_656_1_195 e A ec99356_656_1_73 (ec99356_656_1_55 e) (ec99356_656_1_187 e A) (ec99356_656_1_213 e A)) (ec99356_656_1_72 e))) (ec99356_656_1_236 e A)

theorem ec99356_656_1_239 :
    ∀ (e : Int) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) ec99356_656_1_185 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add ec99356_656_1_186 ec99356_656_1_185) (Bool.or Bool.false Bool.false) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_198 e A ec99356_656_1_186 ec99356_656_1_185 Bool.false Bool.false (ec99356_656_1_238 e A)

theorem ec99356_656_1_240 :
    ∀ (e : Int) (A : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add k l) (Bool.or s t) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_198 e A

theorem ec99356_656_1_241 :
    ∀ (e : Int) (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_656_1_85 d) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_195 e A

theorem ec99356_656_1_243 :
    ∀ (e : Int) (A : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.mul (Nat.succ n) k) s :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_205 e A

theorem ec99356_656_1_244 :
    ∀ (e : Int) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) ec99356_656_1_73 (ec99356_656_1_187 e A) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_214 e A

theorem ec99356_656_1_245 :
    ∀ (e : Int) (A : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 233644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 233644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 233644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_656_1_85 d) :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_196 e A

theorem ec99356_656_1_246 :
    ∀ (e : Int) (A x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99356_656_1_194 e A) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99356_656_1_194 e A) (Nat.add k l) Bool.true :=
  fun (e : Int) (A : Real) ↦ ec99356_656_1_203 e A

theorem ec99356_656_1_247 :
    ∀ (e : Int), @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → ∀ (A : Real), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp A) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99356_656_1_41 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp A)) :=
  fun (e : Int) (he : @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (A : Real) (he' : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp A)) ↦ ec99356_656_1_212 e he A he'

theorem ec99356_656_1_249 :
    ∀ (e : Int), @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → ∀ (A : Real), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp A) → Not (@LE.le.{0} Real Real.instLE (ec99356_656_1_38 e) (ec99356_656_1_99 A)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_38 e) :=
  fun (e : Int) (he : @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (A : Real) (he' : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp A)) (h : Not (@LE.le.{0} Real Real.instLE (ec99356_656_1_38 e) (ec99356_656_1_99 A))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_99 A) (ec99356_656_1_38 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec99356_656_1_17 (ec99356_656_1_122 A) (Nat.add ec99356_656_1_67 ec99356_656_1_74) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_99 A) (nat_lit 0) ec99356_656_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec99356_656_1_141 A)) (ec99356_656_1_139 A (nat_lit 1) (ec99356_656_1_99 A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99356_656_1_176 A)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec99356_656_1_141 A) ec99356_656_1_67 ec99356_656_1_74 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec99356_656_1_141 A) ec99356_656_1_62 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec99356_656_1_141 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero A (nat_lit 0) ec99356_656_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec99356_656_1_141 A)) (ec99356_656_1_142 A ec99356_656_1_2 A (ec99356_656_1_111 A) (ec99356_656_1_143 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_10 A) A (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_55 e) (ec99356_656_1_10 A) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_32 e) (ec99356_656_1_55 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_102 e) (ec99356_656_1_32 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_94 e) (ec99356_656_1_102 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_656_1_92 e) (ec99356_656_1_94 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec99356_656_1_38 e) ec99356_656_1_56).2.2.2.2.1 (ec99356_656_1_24 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99356_656_1_81 ec99356_656_1_209)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99356_656_1_94 e) (ec99356_656_1_92 e) (ec99356_656_1_71 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec99356_656_1_102 e) (ec99356_656_1_94 e) (ec99356_656_1_155 e))) (ec99356_656_1_211 e he)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99356_656_1_32 e) (ec99356_656_1_55 e) (ec99356_656_1_72 e))) (ec99356_656_1_247 e he A he')) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec99356_656_1_10 A) A (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false A).2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec99356_656_1_141 A) (ec99356_656_1_3 A) (ec99356_656_1_99 A) ec99356_656_1_61 ec99356_656_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec99356_656_1_141 A) A ec99356_656_1_48 (nat_lit 2) (ec99356_656_1_139 A ec99356_656_1_2 A (ec99356_656_1_111 A) (ec99356_656_1_143 A))) (ec99356_656_1_142 A (nat_lit 1) (ec99356_656_1_99 A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99356_656_1_176 A)) (ec99356_656_1_148 A)))) (ec99356_656_1_248 e A h)

theorem ec99356_656_1_250 :
    ∀ (e : Int), @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → ∀ (A : Real), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp A) → Not (@LE.le.{0} Real Real.instLE (ec99356_656_1_38 e) (ec99356_656_1_99 A)) → False :=
  fun (e : Int) (he : @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (A : Real) (he' : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp A)) (h : Not (@LE.le.{0} Real Real.instLE (ec99356_656_1_38 e) (ec99356_656_1_99 A))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 233644) ec99356_656_1_85 (ec99356_656_1_192 e A) (Nat.add ec99356_656_1_206 ec99356_656_1_207) (ec99356_656_1_240 e A ec99356_656_1_206 ec99356_656_1_207 Bool.true Bool.false (ec99356_656_1_240 e A ec99356_656_1_183 ec99356_656_1_188 Bool.true Bool.true (ec99356_656_1_240 e A ec99356_656_1_161 ec99356_656_1_172 Bool.true Bool.true (ec99356_656_1_243 e A ec99356_656_1_159 Bool.true (nat_lit 49) (ec99356_656_1_246 e A (ec99356_656_1_54 e) (ec99356_656_1_98 e) ec99356_656_1_125 ec99356_656_1_107 (ec99356_656_1_202 e A (ec99356_656_1_38 e) ec99356_656_1_124 (nat_lit 69) (ec99356_656_1_245 e A ec99356_656_1_68 (ec99356_656_1_38 e) (ec99356_656_1_242 e A) (ec99356_656_1_244 e A))) (ec99356_656_1_201 e A (ec99356_656_1_92 e) ec99356_656_1_103 (nat_lit 100) (ec99356_656_1_221 e A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec99356_656_1_38 e) ec99356_656_1_40 ec99356_656_1_86 (ec99356_656_1_54 e) (ec99356_656_1_98 e) (ec99356_656_1_44 e (nat_lit 69) ec99356_656_1_21 (ec99356_656_1_38 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99356_656_1_78 e) (ec99356_656_1_38 e) (ec99356_656_1_78 e) (ec99356_656_1_45 e ec99356_656_1_21 (ec99356_656_1_78 e) ec99356_656_1_21 (ec99356_656_1_78 e) (ec99356_656_1_42 e) ec99356_656_1_34 (ec99356_656_1_84 e)) (ec99356_656_1_42 e))) (ec99356_656_1_44 e (nat_lit 100) ec99356_656_1_81 (ec99356_656_1_92 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99356_656_1_69 e ec99356_656_1_81) (ec99356_656_1_92 e) (ec99356_656_1_146 e) (ec99356_656_1_189 e) (ec99356_656_1_189 e))) (ec99356_656_1_249 e he A he' h) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))) (ec99356_656_1_237 e A)) (ec99356_656_1_240 e A ec99356_656_1_165 ec99356_656_1_181 Bool.true Bool.false (ec99356_656_1_243 e A ec99356_656_1_162 Bool.true (nat_lit 3449) (ec99356_656_1_246 e A (ec99356_656_1_99 A) (ec99356_656_1_38 e) ec99356_656_1_121 ec99356_656_1_123 (ec99356_656_1_245 e A ec99356_656_1_66 (ec99356_656_1_99 A) (ec99356_656_1_182 e) (ec99356_656_1_215 e A)) (ec99356_656_1_241 e A ec99356_656_1_68 (ec99356_656_1_38 e) (ec99356_656_1_242 e A) (ec99356_656_1_244 e A)) (ec99356_656_1_248 e A h))) (ec99356_656_1_235 e A))) (ec99356_656_1_239 e A (ec99356_656_1_227 e he A (ec99356_656_1_240 e A ec99356_656_1_168 ec99356_656_1_154 Bool.false Bool.false (ec99356_656_1_243 e A ec99356_656_1_167 Bool.false (nat_lit 6899) (ec99356_656_1_199 e A (ec99356_656_1_55 e) (ec99356_656_1_10 A) ec99356_656_1_126 ec99356_656_1_132 (ec99356_656_1_245 e A ec99356_656_1_73 (ec99356_656_1_55 e) (ec99356_656_1_187 e A) (ec99356_656_1_213 e A)) (ec99356_656_1_241 e A ec99356_656_1_75 (ec99356_656_1_10 A) (ec99356_656_1_190 e A) (ec99356_656_1_208 e A)) (ec99356_656_1_247 e he A he'))) (ec99356_656_1_243 e A ec99356_656_1_151 Bool.false (nat_lit 1899) (ec99356_656_1_223 e A (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe ec99356_656_1_81 ec99356_656_1_21 (ec99356_656_1_38 e) ec99356_656_1_81 (ec99356_656_1_92 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join ec99356_656_1_115 ec99356_656_1_81 ec99356_656_1_115 (ec99356_656_1_83 ec99356_656_1_21 ec99356_656_1_115 ec99356_656_1_21 ec99356_656_1_115 ec99356_656_1_82 ec99356_656_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right ec99356_656_1_115)) ec99356_656_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99356_656_1_100 (ec99356_656_1_38 e)) (ec99356_656_1_92 e) (ec99356_656_1_146 e) (ec99356_656_1_83 (ec99356_656_1_38 e) ec99356_656_1_115 (ec99356_656_1_78 e) (ec99356_656_1_146 e) ec99356_656_1_82 (ec99356_656_1_42 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec99356_656_1_81 ec99356_656_1_21 (ec99356_656_1_78 e) (ec99356_656_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99356_656_1_78 e)))) (ec99356_656_1_189 e)) ec99356_656_1_209 ((ec99356_656_1_24 e).2 (ec99356_656_1_249 e he A he' h))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma bad_le {e : ℤ} (he : e ≠ 0) {A : ℝ} (he' : |(e : ℝ)| ≤ exp A) :
    (e.natAbs.primeFactors.card : ℝ) ≤ 2 * A := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99356_656_1_38 e) (ec99356_656_1_99 A)) (ec99356_656_1_250 e he A he'))

theorem ec99356_1262_1_8 :
    ∀ (L : Real), And (@LE.le.{0} Real Real.instLE (Real.exp L) (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (Real.exp L)))) (And (@LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (Real.exp L))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max.{0} Real Real.instMax (Real.exp L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@LE.le.{0} Real Real.instLE (Real.exp L) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (Real.exp L))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (Real.exp L)

theorem ec99356_1262_1_35 :
    ∀ (L : Real), @LE.le.{0} Real Real.instLE (Real.exp L) (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (Real.exp L))) :=
  fun (L : Real) ↦ (ec99356_1262_1_8 L).1

@[reducible] noncomputable def ec99356_1262_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_64

@[reducible] noncomputable def ec99356_1262_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99356_1262_1_38

@[reducible] noncomputable def ec99356_1262_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec99356_1262_1_42

@[reducible] noncomputable def ec99356_1262_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec99356_1262_1_46

@[reducible] noncomputable def ec99356_1262_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_50

@[reducible] noncomputable def ec99356_1262_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_50

@[reducible] noncomputable def ec99356_1262_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_64

@[reducible] noncomputable def ec99356_1262_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99356_1262_1_43

@[reducible] noncomputable def ec99356_1262_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99356_1262_1_38

@[reducible] noncomputable def ec99356_1262_1_81 :
    Nat :=
  ec99356_1262_1_76 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_91 :
    Nat :=
  ec99356_1262_1_77 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_94 :
    Nat :=
  ec99356_1262_1_69 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_84

@[reducible] noncomputable def ec99356_1262_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_88

@[reducible] noncomputable def ec99356_1262_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_89

@[reducible] noncomputable def ec99356_1262_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_87

@[reducible] noncomputable def ec99356_1262_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_89

@[reducible] noncomputable def ec99356_1262_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_93

@[reducible] noncomputable def ec99356_1262_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_93

@[reducible] noncomputable def ec99356_1262_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_82

@[reducible] noncomputable def ec99356_1262_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_87

@[reducible] noncomputable def ec99356_1262_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_92

@[reducible] noncomputable def ec99356_1262_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_88

@[reducible] noncomputable def ec99356_1262_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_85

@[reducible] noncomputable def ec99356_1262_1_119 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_92

@[reducible] noncomputable def ec99356_1262_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_82

@[reducible] noncomputable def ec99356_1262_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_85

@[reducible] noncomputable def ec99356_1262_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_84

@[reducible] noncomputable def ec99356_1262_1_134 :
    Nat :=
  ec99356_1262_1_77 ec99356_1262_1_33

@[reducible] noncomputable def ec99356_1262_1_135 :
    Nat :=
  Nat.add (nat_lit 0) ec99356_1262_1_81

@[reducible] noncomputable def ec99356_1262_1_137 :
    Nat :=
  ec99356_1262_1_101 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_139 :
    Nat :=
  Nat.mul (nat_lit 70) ec99356_1262_1_94

@[reducible] noncomputable def ec99356_1262_1_140 :
    Nat :=
  ec99356_1262_1_111 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_142 :
    Nat :=
  ec99356_1262_1_118 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_144 :
    Nat :=
  ec99356_1262_1_108 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_146 :
    Nat :=
  ec99356_1262_1_104 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_149 :
    Nat :=
  ec99356_1262_1_131 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_150 :
    Nat :=
  ec99356_1262_1_133 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_152 :
    Nat :=
  ec99356_1262_1_126 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_154 :
    Nat :=
  ec99356_1262_1_107 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_155 :
    Nat :=
  ec99356_1262_1_119 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_156 :
    Nat :=
  ec99356_1262_1_117 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_157 :
    Nat :=
  ec99356_1262_1_114 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_158 :
    Nat :=
  ec99356_1262_1_109 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_159 :
    Nat :=
  ec99356_1262_1_106 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_161 :
    Nat :=
  ec99356_1262_1_112 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_163 :
    Nat :=
  ec99356_1262_1_69 ec99356_1262_1_33

@[reducible] noncomputable def ec99356_1262_1_168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_160

@[reducible] noncomputable def ec99356_1262_1_173 :
    Nat :=
  Nat.mul (nat_lit 833) ec99356_1262_1_158

@[reducible] noncomputable def ec99356_1262_1_175 :
    Nat :=
  ec99356_1262_1_108 ec99356_1262_1_32

@[reducible] noncomputable def ec99356_1262_1_177 :
    Nat :=
  ec99356_1262_1_112 ec99356_1262_1_7

@[reducible] noncomputable def ec99356_1262_1_181 :
    Nat :=
  ec99356_1262_1_109 ec99356_1262_1_32

@[reducible] noncomputable def ec99356_1262_1_182 :
    Nat :=
  ec99356_1262_1_133 ec99356_1262_1_26

@[reducible] noncomputable def ec99356_1262_1_193 :
    Nat :=
  ec99356_1262_1_101 ec99356_1262_1_26

@[reducible] noncomputable def ec99356_1262_1_196 :
    Nat :=
  Nat.mul (nat_lit 7) ec99356_1262_1_137

@[reducible] noncomputable def ec99356_1262_1_200 :
    Nat :=
  ec99356_1262_1_168 (nat_lit 1)

@[reducible] noncomputable def ec99356_1262_1_201 :
    Nat :=
  Nat.mul (nat_lit 7) ec99356_1262_1_161

@[reducible] noncomputable def ec99356_1262_1_210 :
    Nat :=
  Nat.mul (nat_lit 100) ec99356_1262_1_134

@[reducible] noncomputable def ec99356_1262_1_217 :
    Nat :=
  ec99356_1262_1_106 ec99356_1262_1_7

@[reducible] noncomputable def ec99356_1262_1_227 :
    Nat :=
  ec99356_1262_1_133 ec99356_1262_1_51

@[reducible] noncomputable def ec99356_1262_1_229 :
    Nat :=
  ec99356_1262_1_106 ec99356_1262_1_58

@[reducible] noncomputable def ec99356_1262_1_231 :
    Nat :=
  Nat.mul (nat_lit 7) ec99356_1262_1_200

@[reducible] noncomputable def ec99356_1262_1_233 :
    Nat :=
  ec99356_1262_1_168 ec99356_1262_1_6

@[reducible] noncomputable def ec99356_1262_1_235 :
    Nat :=
  Nat.mul (nat_lit 2) ec99356_1262_1_181

@[reducible] noncomputable def ec99356_1262_1_237 :
    Nat :=
  Nat.mul (nat_lit 833) ec99356_1262_1_200

@[reducible] noncomputable def ec99356_1262_1_238 :
    Nat :=
  ec99356_1262_1_108 ec99356_1262_1_52

@[reducible] noncomputable def ec99356_1262_1_240 :
    Nat :=
  ec99356_1262_1_101 ec99356_1262_1_51

@[reducible] noncomputable def ec99356_1262_1_243 :
    Nat :=
  ec99356_1262_1_112 ec99356_1262_1_58

@[reducible] noncomputable def ec99356_1262_1_246 :
    Nat :=
  ec99356_1262_1_170 ec99356_1262_1_6

@[reducible] noncomputable def ec99356_1262_1_249 :
    Nat :=
  Nat.mul (nat_lit 256) ec99356_1262_1_217

@[reducible] noncomputable def ec99356_1262_1_252 :
    Nat :=
  Nat.mul (nat_lit 512) ec99356_1262_1_175

@[reducible] noncomputable def ec99356_1262_1_254 :
    Nat :=
  ec99356_1262_1_109 ec99356_1262_1_52

@[reducible] noncomputable def ec99356_1262_1_263 :
    Nat :=
  ec99356_1262_1_168 ec99356_1262_1_54

@[reducible] noncomputable def ec99356_1262_1_266 :
    Nat :=
  Nat.mul (nat_lit 595) ec99356_1262_1_243

@[reducible] noncomputable def ec99356_1262_1_268 :
    Nat :=
  Nat.mul (nat_lit 10) ec99356_1262_1_227

@[reducible] noncomputable def ec99356_1262_1_269 :
    Nat :=
  Nat.mul (nat_lit 10) ec99356_1262_1_229

@[reducible] noncomputable def ec99356_1262_1_272 :
    Nat :=
  ec99356_1262_1_170 ec99356_1262_1_90

@[reducible] noncomputable def ec99356_1262_1_274 :
    Nat :=
  ec99356_1262_1_168 ec99356_1262_1_90

@[reducible] noncomputable def ec99356_1262_1_275 :
    Nat :=
  Nat.mul (nat_lit 2) ec99356_1262_1_263

@[reducible] noncomputable def ec99356_1262_1_282 :
    Nat :=
  Nat.mul (nat_lit 256) ec99356_1262_1_272

@[reducible] noncomputable def ec99356_1262_1_298 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99356_1262_1_293

@[reducible] noncomputable def ec99356_1262_1_299 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99356_1262_1_293

theorem ec99356_1262_1_312 :
    ∀ (L : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99356_1262_1_256 L) :=
  fun (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp L) (ec99356_1262_1_256 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false L).1 (ec99356_1262_1_35 L)

@[reducible] noncomputable def ec99356_1262_1_319 :
    Nat :=
  Nat.add ec99356_1262_1_252 ec99356_1262_1_173

@[reducible] noncomputable def ec99356_1262_1_321 :
    Nat :=
  Nat.add ec99356_1262_1_182 ec99356_1262_1_240

@[reducible] noncomputable def ec99356_1262_1_331 :
    Nat :=
  Nat.add ec99356_1262_1_268 ec99356_1262_1_196

@[reducible] noncomputable def ec99356_1262_1_334 :
    Nat :=
  Nat.add ec99356_1262_1_269 ec99356_1262_1_201

@[reducible] noncomputable def ec99356_1262_1_335 :
    Nat :=
  Nat.add ec99356_1262_1_238 ec99356_1262_1_235

@[reducible] noncomputable def ec99356_1262_1_337 :
    Nat :=
  ec99356_1262_1_17 ec99356_1262_1_321

@[reducible] noncomputable def ec99356_1262_1_342 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec99356_1262_1_319

@[reducible] noncomputable def ec99356_1262_1_350 :
    Nat :=
  Nat.add ec99356_1262_1_249 ec99356_1262_1_266

@[reducible] noncomputable def ec99356_1262_1_354 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec99356_1262_1_334

@[reducible] noncomputable def ec99356_1262_1_355 :
    Nat :=
  ec99356_1262_1_1 ec99356_1262_1_335

@[reducible] noncomputable def ec99356_1262_1_365 :
    Nat :=
  ec99356_1262_1_17 ec99356_1262_1_350

@[reducible] noncomputable def ec99356_1262_1_372 :
    Nat :=
  Nat.add ec99356_1262_1_282 ec99356_1262_1_237

@[reducible] noncomputable def ec99356_1262_1_384 :
    Nat :=
  Nat.add ec99356_1262_1_275 ec99356_1262_1_274

@[reducible] noncomputable def ec99356_1262_1_385 :
    Nat :=
  ec99356_1262_1_17 ec99356_1262_1_372

theorem ec99356_1262_1_397 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362

theorem ec99356_1262_1_398 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_93 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362

theorem ec99356_1262_1_399 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362 ec99356_1262_1_93 ec99356_1262_1_362 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362

theorem ec99356_1262_1_400 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_93 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362

theorem ec99356_1262_1_401 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_396 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_396 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99356_1262_1_396

theorem ec99356_1262_1_404 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99356_1262_1_396

theorem ec99356_1262_1_406 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_396 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99356_1262_1_396

theorem ec99356_1262_1_411 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386

theorem ec99356_1262_1_412 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386

theorem ec99356_1262_1_413 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386 ec99356_1262_1_64 ec99356_1262_1_386 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386

theorem ec99356_1262_1_416 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_410 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99356_1262_1_410

theorem ec99356_1262_1_418 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99356_1262_1_410

theorem ec99356_1262_1_419 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389

theorem ec99356_1262_1_420 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389

theorem ec99356_1262_1_421 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 34068) ec99356_1262_1_86 ec99356_1262_1_389

@[reducible] noncomputable def ec99356_1262_1_433 :
    Nat :=
  Nat.add ec99356_1262_1_246 ec99356_1262_1_384

@[reducible] noncomputable def ec99356_1262_1_435 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2559)) ec99356_1262_1_433

theorem ec99356_1262_1_439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_160 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414

theorem ec99356_1262_1_441 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_160 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414

theorem ec99356_1262_1_442 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414 ec99356_1262_1_160 ec99356_1262_1_414 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414

theorem ec99356_1262_1_443 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414

theorem ec99356_1262_1_444 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_440 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99356_1262_1_440

theorem ec99356_1262_1_445 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_440 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_440 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_440 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec99356_1262_1_440

theorem ec99356_1262_1_446 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_440 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_440 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99356_1262_1_440

theorem ec99356_1262_1_447 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99356_1262_1_440

theorem ec99356_1262_1_448 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_440 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_440 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99356_1262_1_440

theorem ec99356_1262_1_449 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428 ec99356_1262_1_84 ec99356_1262_1_428 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428

theorem ec99356_1262_1_454 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_84 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428

theorem ec99356_1262_1_455 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428

theorem ec99356_1262_1_459 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430 ec99356_1262_1_87 ec99356_1262_1_430 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430

theorem ec99356_1262_1_462 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430

theorem ec99356_1262_1_463 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430

theorem ec99356_1262_1_467 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99356_1262_1_84 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428

theorem ec99356_1262_1_468 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430

theorem ec99356_1262_1_470 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_466 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99356_1262_1_466

theorem ec99356_1262_1_471 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_466 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99356_1262_1_466 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec99356_1262_1_466

theorem ec99356_1262_1_473 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99356_1262_1_466

theorem ec99356_1262_1_476 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec99356_1262_1_451

theorem ec99356_1262_1_478 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_451 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec99356_1262_1_451

theorem ec99356_1262_1_512 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_440 ec99356_1262_1_78 ec99356_1262_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99356_1262_1_440 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99356_1262_1_78) (Nat.mul n ec99356_1262_1_200) :=
  ec99356_1262_1_444 ec99356_1262_1_78 ec99356_1262_1_200

@[reducible] noncomputable def ec99356_1262_1_530 :
    Nat :=
  Nat.add ec99356_1262_1_385 ec99356_1262_1_435

theorem ec99356_1262_1_537 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362 ec99356_1262_1_52 ec99356_1262_1_286 :=
  ec99356_1262_1_397 ec99356_1262_1_52 ec99356_1262_1_43 ec99356_1262_1_286 ec99356_1262_1_399

theorem ec99356_1262_1_541 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386 ec99356_1262_1_33 ec99356_1262_1_190 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386 ec99356_1262_1_33 ec99356_1262_1_293 ec99356_1262_1_190 ec99356_1262_1_413

theorem ec99356_1262_1_546 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414 ec99356_1262_1_90 ec99356_1262_1_361 :=
  ec99356_1262_1_443 ec99356_1262_1_90 ec99356_1262_1_43 ec99356_1262_1_361 ec99356_1262_1_442

theorem ec99356_1262_1_547 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430 ec99356_1262_1_58 ec99356_1262_1_291 :=
  ec99356_1262_1_468 ec99356_1262_1_58 ec99356_1262_1_293 ec99356_1262_1_291 ec99356_1262_1_459

theorem ec99356_1262_1_550 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428 ec99356_1262_1_51 ec99356_1262_1_289 :=
  ec99356_1262_1_455 ec99356_1262_1_51 ec99356_1262_1_293 ec99356_1262_1_289 ec99356_1262_1_449

theorem ec99356_1262_1_555 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12808) ec99356_1262_1_93 ec99356_1262_1_362 ec99356_1262_1_32 ec99356_1262_1_204 :=
  ec99356_1262_1_397 ec99356_1262_1_32 ec99356_1262_1_42 ec99356_1262_1_204 ec99356_1262_1_537

theorem ec99356_1262_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99356_1262_1_84 ec99356_1262_1_428 ec99356_1262_1_26 ec99356_1262_1_218 :=
  ec99356_1262_1_455 ec99356_1262_1_26 ec99356_1262_1_38 ec99356_1262_1_218 ec99356_1262_1_550

theorem ec99356_1262_1_566 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99356_1262_1_87 ec99356_1262_1_430 ec99356_1262_1_7 ec99356_1262_1_178 :=
  ec99356_1262_1_468 ec99356_1262_1_7 ec99356_1262_1_42 ec99356_1262_1_178 ec99356_1262_1_547

theorem ec99356_1262_1_567 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414 ec99356_1262_1_54 ec99356_1262_1_292 :=
  ec99356_1262_1_443 ec99356_1262_1_54 ec99356_1262_1_38 ec99356_1262_1_292 ec99356_1262_1_546

theorem ec99356_1262_1_576 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414 ec99356_1262_1_6 ec99356_1262_1_221 :=
  ec99356_1262_1_443 ec99356_1262_1_6 ec99356_1262_1_46 ec99356_1262_1_221 ec99356_1262_1_567

theorem ec99356_1262_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88616) ec99356_1262_1_160 ec99356_1262_1_414) ec99356_1262_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99356_1262_1_160 (nat_lit 1)) :=
  ec99356_1262_1_441 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88616)) ec99356_1262_1_576

theorem ec99356_1262_1_598 :
    @LT.lt.{0} Real Real.instLT ec99356_1262_1_299 ec99356_1262_1_110 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec99356_1262_1_64 ec99356_1262_1_386 (Nat.add ec99356_1262_1_210 ec99356_1262_1_139) ec99356_1262_1_299 ec99356_1262_1_110 (Nat.mul (nat_lit 10) ec99356_1262_1_163) (Nat.mul (nat_lit 7) ec99356_1262_1_91) (ec99356_1262_1_416 ec99356_1262_1_293 ec99356_1262_1_163 (nat_lit 10) (ec99356_1262_1_412 ec99356_1262_1_33 ec99356_1262_1_293 ec99356_1262_1_190 ec99356_1262_1_413)) (ec99356_1262_1_418 ec99356_1262_1_78 ec99356_1262_1_91 (nat_lit 7) (ec99356_1262_1_411 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99356_1262_1_541)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec99356_1262_1_410 ec99356_1262_1_298 ec99356_1262_1_123 ec99356_1262_1_210 ec99356_1262_1_139 (ec99356_1262_1_418 ec99356_1262_1_293 ec99356_1262_1_134 (nat_lit 100) (ec99356_1262_1_411 ec99356_1262_1_33 ec99356_1262_1_293 ec99356_1262_1_190 ec99356_1262_1_413)) (ec99356_1262_1_416 ec99356_1262_1_78 ec99356_1262_1_94 (nat_lit 70) (ec99356_1262_1_412 (nat_lit 1) ec99356_1262_1_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99356_1262_1_541)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruentLabels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

theorem ec56481_1975_1_52 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

theorem ec56481_1975_1_174 :
    ∀ (k n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec56481_1975_1_166 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec56481_1975_1_166 k) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) n k) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) d k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec56481_1975_1_166

theorem ec56481_1975_1_377 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec56481_1975_1_265) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec56481_1975_1_60)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec56481_1975_1_265 ec56481_1975_1_60 Bool.false (nat_lit 10000000000) (nat_lit 0) (ec56481_1975_1_174 ec56481_1975_1_56 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

namespace Labels

variable {g}

section

theorem ec56481_3462_1_56 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec56481_3462_1_38 ec56481_3462_1_11) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec56481_3462_1_11) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec56481_3462_1_11) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec56481_3462_1_38 ec56481_3462_1_11 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec56481_4011_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec56481_4011_1_40 ec56481_4011_1_12) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec56481_4011_1_12) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec56481_4011_1_12) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec56481_4011_1_40 ec56481_4011_1_12 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec56481_4104_1_134 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec56481_4104_1_132 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec56481_4104_1_132 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec56481_4104_1_132

end

end Labels

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters}
  {L f : ℝ}

attribute [local instance] s_ne_zero

theorem ec82752_1634_1_67 :
    ∀ (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

theorem ec82752_1634_1_106 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec82752_1634_1_67 (nat_lit 0)

@[reducible] noncomputable def ec82752_1634_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec82752_1634_1_69

@[reducible] noncomputable def ec82752_1634_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec82752_1634_1_72

@[reducible] noncomputable def ec82752_1634_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec82752_1634_1_77

theorem ec82752_1634_1_119 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec82752_1634_1_106 (nat_lit 1)

@[reducible] noncomputable def ec82752_1634_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec82752_1634_1_72

@[reducible] noncomputable def ec82752_1634_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec82752_1634_1_72

@[reducible] noncomputable def ec82752_1634_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec82752_1634_1_66

@[reducible] noncomputable def ec82752_1634_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec82752_1634_1_69

theorem ec82752_1634_1_191 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec82752_1634_1_271 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec82752_1634_1_112 ec82752_1634_1_77

theorem ec82752_1634_1_323 :
    @LE.le.{0} Real Real.instLE ec82752_1634_1_175 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec82752_1634_1_175 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

theorem ec82752_1634_1_326 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

@[reducible] noncomputable def ec82752_1634_1_477 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec82752_1634_1_456

@[reducible] noncomputable def ec82752_1634_1_479 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec82752_1634_1_456

@[reducible] noncomputable def ec82752_1634_1_488 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec82752_1634_1_456

@[reducible] noncomputable def ec82752_1634_1_566 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec82752_1634_1_524

theorem ec82752_2503_1_40 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

@[reducible] noncomputable def ec82752_2503_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec82752_2503_1_33

@[reducible] noncomputable def ec82752_2503_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec82752_2503_1_28

@[reducible] noncomputable def ec82752_2503_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec82752_2503_1_33

@[reducible] noncomputable def ec82752_2503_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec82752_2503_1_29

@[reducible] noncomputable def ec82752_2503_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec82752_2503_1_31

@[reducible] noncomputable def ec82752_2503_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec82752_2503_1_252

@[reducible] noncomputable def ec82752_2503_1_263 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec82752_2503_1_252

@[reducible] noncomputable def ec82752_2503_1_265 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec82752_2503_1_252

@[reducible] noncomputable def ec82752_2503_1_297 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec82752_2503_1_288

@[reducible] noncomputable def ec82752_2503_1_322 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec82752_2503_1_98 ec82752_2503_1_262

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters}
  {L : ℝ}

attribute [local instance] s_ne_zero

theorem ec27420_2864_1_35 :
    ∀ (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

theorem ec27420_2864_1_48 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec27420_2864_1_35 (nat_lit 0)

@[reducible] noncomputable def ec27420_2864_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec27420_2864_1_36

@[reducible] noncomputable def ec27420_2864_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec27420_2864_1_31

@[reducible] noncomputable def ec27420_2864_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27420_2864_1_31

@[reducible] noncomputable def ec27420_2864_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec27420_2864_1_38

@[reducible] noncomputable def ec27420_2864_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27420_2864_1_33

@[reducible] noncomputable def ec27420_2864_1_288 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27420_2864_1_277

@[reducible] noncomputable def ec27420_2864_1_294 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec27420_2864_1_277

@[reducible] noncomputable def ec27420_2864_1_298 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec27420_2864_1_277

@[reducible] noncomputable def ec27420_2864_1_299 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec27420_2864_1_277

@[reducible] noncomputable def ec27420_2864_1_347 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27420_2864_1_324

@[reducible] noncomputable def ec27420_2864_1_386 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27420_2864_1_97 ec27420_2864_1_299

@[reducible] noncomputable def ec27420_3653_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec27420_3653_1_11

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec91734_1105_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec91734_1105_1_31

@[reducible] noncomputable def ec91734_1105_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec91734_1105_1_28

@[reducible] noncomputable def ec91734_1105_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_1105_1_25

@[reducible] noncomputable def ec91734_1105_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec91734_1105_1_27

@[reducible] noncomputable def ec91734_1105_1_297 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec91734_1105_1_288

theorem ec91734_1105_1_387 :
    @LE.le.{0} Real Real.instLE ec91734_1105_1_56 ec91734_1105_1_258 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec91734_1105_1_258 ec91734_1105_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91734_1105_1_258 ec91734_1105_1_56 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec91734_1105_1_450 :
    @LE.le.{0} Real Real.instLE ec91734_1105_1_56 ec91734_1105_1_25 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec91734_1105_1_56 ec91734_1105_1_258 ec91734_1105_1_25 ec91734_1105_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec91734_1105_1_25 ec91734_1105_1_258 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))

namespace Range

variable {P}
  {u : ℝ}

@[reducible] noncomputable def ec91734_1896_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_1896_1_13

@[reducible] noncomputable def ec91734_1974_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_1974_1_10

@[reducible] noncomputable def ec91734_1974_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91734_1974_1_10

@[reducible] noncomputable def ec91734_2081_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2081_1_15

theorem ec91734_2081_1_73 :
    ∀ (u : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2081_1_67 u))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2081_1_67 u))) (ec91734_2081_1_67 u)) :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2081_1_67 u)

@[reducible] noncomputable def ec91734_2190_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91734_2190_1_26

@[reducible] noncomputable def ec91734_2190_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2190_1_26

@[reducible] noncomputable def ec91734_2311_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2311_1_37

@[reducible] noncomputable def ec91734_2311_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec91734_2311_1_44

@[reducible] noncomputable def ec91734_2311_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2311_1_37

@[reducible] noncomputable def ec91734_2311_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2311_1_45

@[reducible] noncomputable def ec91734_2311_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2311_1_45

@[reducible] noncomputable def ec91734_2311_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec91734_2311_1_37

@[reducible] noncomputable def ec91734_2311_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2311_1_43

@[reducible] noncomputable def ec91734_2311_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91734_2311_1_45

theorem ec91734_2311_1_140 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec91734_2311_1_194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2311_1_82 ec91734_2311_1_44

theorem ec91734_2311_1_242 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec91734_2311_1_244 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec91734_2311_1_242.1

@[reducible] noncomputable def ec91734_2311_1_346 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2311_1_330

@[reducible] noncomputable def ec91734_2311_1_347 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2311_1_330

@[reducible] noncomputable def ec91734_2311_1_348 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91734_2311_1_330

@[reducible] noncomputable def ec91734_2311_1_349 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec91734_2311_1_330

@[reducible] noncomputable def ec91734_2311_1_354 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) ec91734_2311_1_330

@[reducible] noncomputable def ec91734_2311_1_408 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2311_1_385

@[reducible] noncomputable def ec91734_2311_1_430 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2311_1_137 ec91734_2311_1_349

@[reducible] noncomputable def ec91734_2524_1_33 :
    Real → Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2524_1_2 u)

@[reducible] noncomputable def ec91734_2524_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec91734_2524_1_29

@[reducible] noncomputable def ec91734_2524_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2524_1_27

@[reducible] noncomputable def ec91734_2524_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2524_1_27

@[reducible] noncomputable def ec91734_2524_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec91734_2524_1_28

@[reducible] noncomputable def ec91734_2524_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2524_1_31

@[reducible] noncomputable def ec91734_2524_1_299 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec91734_2524_1_289

@[reducible] noncomputable def ec91734_2524_1_301 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2524_1_289

@[reducible] noncomputable def ec91734_2524_1_302 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91734_2524_1_289

@[reducible] noncomputable def ec91734_2524_1_304 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec91734_2524_1_289

@[reducible] noncomputable def ec91734_2524_1_352 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2524_1_332

@[reducible] noncomputable def ec91734_2524_1_369 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2524_1_99 ec91734_2524_1_304

@[reducible] noncomputable def ec91734_2642_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2642_1_24

theorem ec91734_2864_1_80 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

@[reducible] noncomputable def ec91734_2864_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2864_1_73

@[reducible] noncomputable def ec91734_2864_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec91734_2864_1_73

@[reducible] noncomputable def ec91734_2864_1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2864_1_71

@[reducible] noncomputable def ec91734_2864_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2560) ec91734_2864_1_64

@[reducible] noncomputable def ec91734_2864_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec91734_2864_1_62

theorem ec91734_2864_1_139 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec91734_2864_1_80 (nat_lit 0)

@[reducible] noncomputable def ec91734_2864_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2864_1_71

@[reducible] noncomputable def ec91734_2864_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91734_2864_1_71

@[reducible] noncomputable def ec91734_2864_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2864_1_73

@[reducible] noncomputable def ec91734_2864_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2560) ec91734_2864_1_68

theorem ec91734_2864_1_151 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  ec91734_2864_1_80 (nat_lit 2)

@[reducible] noncomputable def ec91734_2864_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec91734_2864_1_73

theorem ec91734_2864_1_153 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0) (nat_lit 64)

@[reducible] noncomputable def ec91734_2864_1_155 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2864_1_70

@[reducible] noncomputable def ec91734_2864_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91734_2864_1_71

theorem ec91734_2864_1_223 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec91734_2864_1_444 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2864_1_132 ec91734_2864_1_62

theorem ec91734_2864_1_469 :
    And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

theorem ec91734_2864_1_475 :
    @LE.le.{0} Real Real.instLE ec91734_2864_1_249 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec91734_2864_1_249 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

theorem ec91734_2864_1_477 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec91734_2864_1_469.1

@[reducible] noncomputable def ec91734_2864_1_699 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2864_1_667

@[reducible] noncomputable def ec91734_2864_1_701 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec91734_2864_1_667

@[reducible] noncomputable def ec91734_2864_1_708 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2864_1_667

@[reducible] noncomputable def ec91734_2864_1_709 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec91734_2864_1_667

@[reducible] noncomputable def ec91734_2864_1_710 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91734_2864_1_667

@[reducible] noncomputable def ec91734_2864_1_826 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2864_1_792

@[reducible] noncomputable def ec91734_2864_1_882 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2864_1_249 ec91734_2864_1_709

@[reducible] noncomputable def ec91734_3117_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_3117_1_73

@[reducible] noncomputable def ec91734_3117_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_3117_1_73

@[reducible] noncomputable def ec91734_3117_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_3117_1_73

@[reducible] noncomputable def ec91734_3117_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec91734_3117_1_63

@[reducible] noncomputable def ec91734_3117_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_3117_1_76

@[reducible] noncomputable def ec91734_3117_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_3117_1_76

@[reducible] noncomputable def ec91734_3117_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_3117_1_66

theorem ec91734_3117_1_193 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec91734_3117_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_3117_1_117 ec91734_3117_1_63

theorem ec91734_3117_1_319 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

@[reducible] noncomputable def ec91734_3117_1_438 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91734_3117_1_430

@[reducible] noncomputable def ec91734_3117_1_446 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_3117_1_430

@[reducible] noncomputable def ec91734_3117_1_447 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_3117_1_430

@[reducible] noncomputable def ec91734_3117_1_491 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_3117_1_471

theorem ec91734_3117_1_571 :
    @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) ec91734_3117_1_113 :=
  @Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec91734_3117_1_113 (nat_lit 1) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial ec91734_3117_1_425 (@Eq.refl.{1} Bool (ec91734_3117_1_123 (nat_lit 1)))

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TranslationPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

attribute [local instance] s_ne_zero

variable {P : ProbeParameters}

@[reducible] noncomputable def ec86419_1889_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec86419_1889_1_34

@[reducible] noncomputable def ec86419_1889_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec86419_1889_1_34

variable {L v : ℝ}
  {e : ℕ}

theorem ec86419_2359_1_0 :
    ∀ (sy : Bool) (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn sy y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true

theorem ec86419_2359_1_38 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)

theorem ec86419_2359_1_64 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

@[reducible] noncomputable def ec86419_2359_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec86419_2359_1_53

@[reducible] noncomputable def ec86419_2359_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec86419_2359_1_52

@[reducible] noncomputable def ec86419_2359_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec86419_2359_1_53

@[reducible] noncomputable def ec86419_2359_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec86419_2359_1_53

@[reducible] noncomputable def ec86419_2359_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec86419_2359_1_52

@[reducible] noncomputable def ec86419_2359_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec86419_2359_1_54

theorem ec86419_2359_1_119 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  ec86419_2359_1_0 Bool.true (nat_lit 0) (nat_lit 8)

@[reducible] noncomputable def ec86419_2359_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec86419_2359_1_52

@[reducible] noncomputable def ec86419_2359_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec86419_2359_1_60

@[reducible] noncomputable def ec86419_2359_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec86419_2359_1_53

@[reducible] noncomputable def ec86419_2359_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec86419_2359_1_58

theorem ec86419_2359_1_195 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec86419_2359_1_360 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_2359_1_110 ec86419_2359_1_54

theorem ec86419_2359_1_423 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

@[reducible] noncomputable def ec86419_2359_1_602 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec86419_2359_1_577

@[reducible] noncomputable def ec86419_2359_1_604 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec86419_2359_1_577

@[reducible] noncomputable def ec86419_2359_1_608 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec86419_2359_1_577

@[reducible] noncomputable def ec86419_2359_1_610 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec86419_2359_1_577

@[reducible] noncomputable def ec86419_2359_1_616 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec86419_2359_1_577

@[reducible] noncomputable def ec86419_2359_1_723 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec86419_2359_1_692

@[reducible] noncomputable def ec86419_2359_1_749 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec86419_2359_1_216 ec86419_2359_1_604

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

@[reducible] noncomputable def ec53021_1634_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_1634_1_22

@[reducible] noncomputable def ec53021_1634_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53021_1634_1_22

@[reducible] noncomputable def ec53021_1634_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_1634_1_20

theorem ec53021_1634_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec53021_1634_1_123 ec53021_1634_1_43) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec53021_1634_1_43) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec53021_1634_1_43) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec53021_1634_1_123 ec53021_1634_1_43 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec53021_1634_1_299 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53021_1634_1_194) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000000000) ec53021_1634_1_48)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_1634_1_194 ec53021_1634_1_48 Bool.false (nat_lit 10000000000) (nat_lit 0) ec53021_1634_1_168

@[reducible] noncomputable def ec53021_2221_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2221_1_13

theorem ec53021_2221_1_43 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 64) (nat_lit 6) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec53021_2221_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_2221_1_88

@[reducible] noncomputable def ec53021_2221_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec53021_2221_1_88

@[reducible] noncomputable def ec53021_2381_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53021_2381_1_14

@[reducible] noncomputable def ec53021_2381_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_2381_1_11

@[reducible] noncomputable def ec53021_2381_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53021_2381_1_11

@[reducible] noncomputable def ec53021_2381_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_2381_1_14

@[reducible] noncomputable def ec53021_2381_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2381_1_11

theorem ec53021_2381_1_54 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_2381_1_55 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec53021_2381_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2381_1_41 ec53021_2381_1_13

@[reducible] noncomputable def ec53021_2381_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2381_1_33 ec53021_2381_1_16

theorem ec53021_2381_1_80 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

@[reducible] noncomputable def ec53021_2381_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2381_1_104

theorem ec53021_2381_1_125 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec53021_2381_1_98 ec53021_2381_1_25) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec53021_2381_1_25) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec53021_2381_1_25) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec53021_2381_1_98 ec53021_2381_1_25 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec53021_2381_1_131 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53021_2381_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53021_2381_1_32)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2381_1_104 ec53021_2381_1_32 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

theorem ec53021_2381_1_236 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_2381_1_140) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec53021_2381_1_140 Bool.false (nat_lit 10000000000) (nat_lit 1) ec53021_2381_1_125

@[reducible] noncomputable def ec53021_2566_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53021_2566_1_11

@[reducible] noncomputable def ec53021_2566_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_2566_1_11

theorem ec53021_2566_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec53021_2566_1_55 ec53021_2566_1_17) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec53021_2566_1_17) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec53021_2566_1_17) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec53021_2566_1_55 ec53021_2566_1_17 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

variable {P}

namespace Plan

@[reducible] noncomputable def ec53021_2689_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2689_1_10

@[reducible] noncomputable def ec53021_2797_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_2797_1_9

theorem ec53021_2797_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec53021_2797_1_44 ec53021_2797_1_17) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec53021_2797_1_17) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec53021_2797_1_17) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec53021_2797_1_44 ec53021_2797_1_17 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

@[reducible] noncomputable def ec53021_2924_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2924_1_15

@[reducible] noncomputable def ec53021_2924_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_2924_1_14

@[reducible] noncomputable def ec53021_2924_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_2924_1_15

theorem ec53021_2924_1_50 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec53021_2924_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_2924_1_39 ec53021_2924_1_19

theorem ec53021_2924_1_69 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

@[reducible] noncomputable def ec53021_2924_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_2924_1_98

theorem ec53021_2924_1_131 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53021_2924_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53021_2924_1_33)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_2924_1_98 ec53021_2924_1_33 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

theorem ec53021_3195_1_16 :
    ∀ (sy : Bool) (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn sy y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false

theorem ec53021_3195_1_76 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53021_3195_1_16 Bool.false (nat_lit 0)

theorem ec53021_3195_1_95 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0)

@[reducible] noncomputable def ec53021_3195_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_3195_1_55

@[reducible] noncomputable def ec53021_3195_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_3195_1_56

theorem ec53021_3195_1_106 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53021_3195_1_76 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_3195_1_56

theorem ec53021_3195_1_116 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53021_3195_1_95 (nat_lit 64)

@[reducible] noncomputable def ec53021_3195_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec53021_3195_1_53

@[reducible] noncomputable def ec53021_3195_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_3195_1_54

@[reducible] noncomputable def ec53021_3195_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec53021_3195_1_56

@[reducible] noncomputable def ec53021_3195_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_3195_1_55

theorem ec53021_3195_1_191 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec53021_3195_1_366 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3195_1_101 ec53021_3195_1_53

theorem ec53021_3195_1_374 :
    @LE.le.{0} Real Real.instLE ec53021_3195_1_208 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53021_3195_1_208 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

theorem ec53021_3195_1_381 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

@[reducible] noncomputable def ec53021_3195_1_577 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53021_3195_1_549

@[reducible] noncomputable def ec53021_3195_1_583 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_3195_1_549

@[reducible] noncomputable def ec53021_3195_1_585 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53021_3195_1_549

@[reducible] noncomputable def ec53021_3195_1_591 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_3195_1_549

@[reducible] noncomputable def ec53021_3195_1_592 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_3195_1_549

@[reducible] noncomputable def ec53021_3195_1_689 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_3195_1_657

@[reducible] noncomputable def ec53021_3195_1_746 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3195_1_208 ec53021_3195_1_577

theorem ec53021_3397_1_30 :
    ∀ (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

@[reducible] noncomputable def ec53021_3397_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_3397_1_24

@[reducible] noncomputable def ec53021_3397_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec53021_3397_1_31

@[reducible] noncomputable def ec53021_3397_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_3397_1_28

@[reducible] noncomputable def ec53021_3397_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_3397_1_24

@[reducible] noncomputable def ec53021_3397_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec53021_3397_1_28

@[reducible] noncomputable def ec53021_3397_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_3397_1_28

@[reducible] noncomputable def ec53021_3397_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_3397_1_33

theorem ec53021_3397_1_100 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec53021_3397_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3397_1_54 ec53021_3397_1_31

theorem ec53021_3397_1_179 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

@[reducible] noncomputable def ec53021_3397_1_263 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_3397_1_257

@[reducible] noncomputable def ec53021_3397_1_264 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_3397_1_257

@[reducible] noncomputable def ec53021_3397_1_266 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53021_3397_1_257

@[reducible] noncomputable def ec53021_3397_1_267 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53021_3397_1_257

@[reducible] noncomputable def ec53021_3397_1_268 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_3397_1_257

@[reducible] noncomputable def ec53021_3397_1_304 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_3397_1_288

@[reducible] noncomputable def ec53021_3397_1_324 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3397_1_108 ec53021_3397_1_266

theorem ec53021_3611_1_38 :
    ∀ (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

@[reducible] noncomputable def ec53021_3611_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_3611_1_43

@[reducible] noncomputable def ec53021_3611_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_3611_1_37

@[reducible] noncomputable def ec53021_3611_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_3611_1_39

@[reducible] noncomputable def ec53021_3611_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec53021_3611_1_39

@[reducible] noncomputable def ec53021_3611_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_3611_1_39

@[reducible] noncomputable def ec53021_3611_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec53021_3611_1_42

@[reducible] noncomputable def ec53021_3611_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec53021_3611_1_43

theorem ec53021_3611_1_109 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec53021_3611_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3611_1_82 ec53021_3611_1_42

theorem ec53021_3611_1_208 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

theorem ec53021_3611_1_284 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec53021_3611_1_274 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_3611_1_274 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_3611_1_274

@[reducible] noncomputable def ec53021_3611_1_301 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_3611_1_292

@[reducible] noncomputable def ec53021_3611_1_305 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53021_3611_1_292

@[reducible] noncomputable def ec53021_3611_1_306 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_3611_1_292

@[reducible] noncomputable def ec53021_3611_1_309 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53021_3611_1_292

@[reducible] noncomputable def ec53021_3611_1_348 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_3611_1_334

@[reducible] noncomputable def ec53021_3611_1_373 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3611_1_108 ec53021_3611_1_305

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

@[reducible] noncomputable def ec53021_7088_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec53021_7088_1_26

@[reducible] noncomputable def ec53021_7088_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53021_7088_1_26

@[reducible] noncomputable def ec53021_7088_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53021_7088_1_32

@[reducible] noncomputable def ec53021_7088_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_7088_1_26

@[reducible] noncomputable def ec53021_7088_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec53021_7088_1_34

@[reducible] noncomputable def ec53021_7088_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53021_7088_1_29

theorem ec53021_7088_1_97 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec53021_7088_1_67 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_7088_1_67 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53021_7088_1_67

theorem ec53021_7088_1_103 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec53021_7088_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_7088_1_70 ec53021_7088_1_32

theorem ec53021_7088_1_205 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

@[reducible] noncomputable def ec53021_7088_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53021_7088_1_269

theorem ec53021_7088_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec53021_7088_1_255 ec53021_7088_1_43) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) Bool.false (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 10) ec53021_7088_1_43) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (nat_lit 1) ec53021_7088_1_43) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec53021_7088_1_255 ec53021_7088_1_43 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem ec53021_7088_1_347 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53021_7088_1_269) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53021_7088_1_67)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53021_7088_1_269 ec53021_7088_1_67 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

theorem ec53021_7088_1_374 :
    ∀ (y : Real), @LE.le.{0} Real Real.instLE ec53021_7088_1_363 y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec53021_7088_1_363 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_7088_1_363) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec53021_7088_1_363

@[reducible] noncomputable def ec53021_7088_1_390 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec53021_7088_1_375

theorem ec53021_7088_1_472 :
    @LE.le.{0} Real Real.instLE ec53021_7088_1_67 ec53021_7088_1_269 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53021_7088_1_269 ec53021_7088_1_67 ec53021_7088_1_347

theorem ec53021_7088_1_474 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec53021_7088_1_67 ec53021_7088_1_274) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@bne.{0} Bool (@instBEqOfDecidableEq.{0} Bool instDecidableEqBool) Bool.false Bool.false) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (nat_lit 1) (nat_lit 1)) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (nat_lit 1) (nat_lit 4)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul ec53021_7088_1_67 ec53021_7088_1_274 Bool.false (nat_lit 1) (nat_lit 1) Bool.false (nat_lit 1) (nat_lit 4) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec53021_7088_1_258 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))

theorem ec53021_7088_1_486 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53021_7088_1_363) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec53021_7088_1_363 Bool.false (nat_lit 10000000000) (nat_lit 1) ec53021_7088_1_320

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


