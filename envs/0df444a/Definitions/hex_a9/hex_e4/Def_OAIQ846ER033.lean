-- Prove2me | Definitions.hex_a9.hex_e4.Def_OAIQ846ER033
-- name    : OAIQ846ER033
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T15:31:19.437738+00:00
-- url     : https://prove2.me/theorems/a9e409c4-bd0d-5f2c-869b-9ac857d9046a
-- title:
--   Definitions bundle OAIQ846ER033 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2107 declarations of OpenAI's Lean: 2097 definitions, 1 inductive type or structure, 8 theorems and 1 other declaration. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1014`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1022`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1028`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1031`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1039`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1051`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1058`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1061`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1066`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1092`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1094`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1095`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1096`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1101`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1102`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1105`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1110`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1111`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1113`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_1118`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_198`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_200`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_275`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_278`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_279`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_283`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_286`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_287`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_296`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_297`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_299`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_300`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_304`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_305`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_315`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_319`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_327`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_331`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_340` and 2058 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_DigitSum_Successor`, `ExtendedRiemannHypothesis_Marginal_ThirdRead`, `ExtendedRiemannHypothesis_Price_Envelope_Close`, `ExtendedRiemannHypothesis_Price_Envelope_Wire`, `ExtendedRiemannHypothesis_Price_HeightProfile`, `ExtendedRiemannHypothesis_Price_Height_Obstruction`, `ExtendedRiemannHypothesis_Primes_Hecke`, `ExtendedRiemannHypothesis_Read_FiniteRead`, `ExtendedRiemannHypothesis_Reflection_Fan_Binary`, `ExtendedRiemannHypothesis_Reflection_Mirror_FitTheorem`, `ExtendedRiemannHypothesis_Resonance_Geometry_Support`, `ExtendedRiemannHypothesis_Resonance_Propagate_Low`, `ExtendedRiemannHypothesis_Resonance_Secant_Accounting`, `ExtendedRiemannHypothesis_Resonance_Secant_Proof`, `ExtendedRiemannHypothesis_Resonance_Seed_Localize`.
--
--   **Imports.** It imports the bundles `OAIQ846ER013`, `OAIQ846ER014`, `OAIQ846ER016`, `OAIQ846ER017`, `OAIQ846ER022` and `OAIQ846ER023` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ846ER038`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.unboundedGain_of_digitCircuits_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.binary_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Kin_slope_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.price_secant_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.strip_cost_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.exists_split_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_e0.hex_88.Def_OAIQ846ER013
import Definitions.hex_1c.hex_d1.Def_OAIQ846ER014
import Definitions.hex_60.hex_cf.Def_OAIQ846ER016
import Definitions.hex_52.hex_af.Def_OAIQ846ER017
import Definitions.hex_20.hex_e2.Def_OAIQ846ER022
import Definitions.hex_3c.hex_a3.Def_OAIQ846ER023

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_FiniteRead
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-read API

We isolate the core finite-read conclusions for centered tensors. All prices are
cold, and the context label type is finite nonempty at each evaluation.

Only one read has to be evaluated at a time here. In particular we only state
convexity in the single scale. A simultaneous read of many signals on a common
profile is a single read in a product alphabet.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace ColdPrice

export FiniteRead (baseline_eq readCost_mask readCost_nonneg readCost_zero readCost_sub_le
  convexOn_readCost readCost_diag readCost_prod_fst readCost_prod_snd readCost_swap le_cost_read)

end ColdPrice

namespace ColdPrice.Valid

export ReadKnowledge (holds const of_read map add biadd sup)

end ColdPrice.Valid

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Successor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding a digit

The main result here is `Attainable.step`. We can update the accumulator by
multiplying in a digit tensor and adding its `z` signal to `w`.

For the ledger estimate we'd like to profit from the `o` signal, the one
with standalone saturation. Peel lets us replace `z` with `o` (scaled by
`β_j`) when estimating the new read cost. Now the short exact sequence
for a digit lets us split off the shallower read, already accounted for
at the previous step. And we can afford the interference of that shallower
read with our new digit, thanks to the triangularity estimate.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D : ℕ} {d : Digit s} {r : ReadFrame}

/-- Progress due from a digit's saturation. -/
noncomputable def due (Q : DigitPrime K) (D : ℕ)
    {s : Scale Q.q sa} (d : Digit s) : ℝ :=
  apertureMass * log Q.q - d.τ * (D + log Q.q)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Marginal_ThirdRead
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing a third read with the fresh context

Application of the marginal lemma. For a fresh z,
consider its three reads. Instead of the paper's choice of coordinates
(z and all-but-one shares in each list), we use redundant variables:
a tuple indexed by *all* the fresh labelings, giving coefficients for a
linear combination of those labelings. The resulting parametrization is
linear (for the shares) and surjective (unit vectors). Nothing is lost,
since pulling back a centered view along a surjective relabeling does not
change its price.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Marginal

variable {E ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν] {q e : ℕ}
local notation "G" => ZMod (q ^ e)

/-! ## Fresh labelings -/

/-! ## Copying the linear shares -/

/-- The information adjoined by a read. -/
def copies (s : ι → Finset Plane) (f : E → ι → G) : View Plane E :=
  View.copy 0 f ⊔ View.join fun i => View.copies (s i) (fun z => f z i)

/-! ## Third read -/

end Marginal

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Envelope_Wire
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.finPlaceEquiv_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.atPrime_ne_zero_iff _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.euler_twist _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_inv _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_one _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.unramified_twist _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_intHom _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.coe_toWhole _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.logAdd_ofMul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_mul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.ord_uniformizer _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.red_eq_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.residueEquiv_mk _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.Idele.count_ideal _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subgroup_fin _root_.OAI.NumberTheory.Transcendence.Arith.Place.mem_subring_fin _root_.OAI.NumberTheory.Transcendence.Arith.finPlace_pointAt _root_.OAI.NumberTheory.Transcendence.Arith.fin_mem_places _root_.OAI.NumberTheory.Transcendence.Arith.mem_overPlaces _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.Arith.overPlaces_pPlaces _root_.OAI.NumberTheory.Transcendence.Artin.mem_above _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire calibration by concatenation

Given a test tensor, we select a point winning on it (the product
formula inequality) while simultaneously attaining the correct
prices on **all wires**, at all places under consideration.

Use the spending trick of
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection`.
We have a compact point space and a family of winning-somewhere
scores, both equipped with translation actions. To select such a
point, it suffices to check that the (nonpositive) balance of a wire
is spendable: some sum of translates dominates a score, with
error arbitrarily small per term. Indeed take n copies exactly
end-to-end; the sum dominates the balance of one long wire
because of concatenation and additivity of distance. To pay also
for its archimedean contribution to the score is a bounded
additional cost (independent of n).

Our point transition here differs from using a single
translation-invariant local price; we use an entire compact space
of candidates acted on by all translations.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K]

namespace Envelope

variable {v : AbsoluteValue K ℝ} {H : ColdPrice K}

lemma admissible_shift {p : FlexPrice Plane v} (hp : Admissible H p)
    (z : Plane) : Admissible H (p.onSites (· + z)) := by
  apply admissible_of_crude
  · intro X _ L T
    rw [← H.val_translation L T z]
    exact hp.1 (L.map _) T
  · intro s hs
    let t := s.image (· + z)
    have ht : t.Nonempty := hs.image _
    apply FlexPrice.Fold.crude _ (H.width_nonneg t ht)
    intro X I _ _ L hL T
    have hl : (L.map (· + z)).supp ⊆ t := by
      rw [Layout.supp_map]
      exact fun _ ⟨_, hx, he⟩ => Finset.mem_image.mpr ⟨_, hL hx, he⟩
    exact hp.2 t ht hl T

namespace Setting

open Schanuel.ThermalPrice

variable [NumberField K] (C : Setting K) {X : Type} [Finite X]

def shift (z : Plane) (p : C.Space) : C.Space :=
  fun v => ⟨(p v).val.onSites (· + z), admissible_shift (p v).property z⟩

lemma balance_shift (L : Layout Plane X) (T : X → K) (p : C.Space) (z : Plane) :
    C.balance L T (C.shift z p) = C.balance (L.map (· + z)) T p := by
  unfold balance gap
  rw [C.H.translation]
  rfl

def scoreSystem : ScoreSystem Plane C.Space where
  shift := C.shift
  base p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, show (fun x : Plane => x) = id from rfl,
      Layout.map_id]
  compose a b p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, ← Layout.map_comp,
      Function.comp_def, add_assoc]
  score := C.scores
  stable hf z := by
    obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
    refine ⟨X, inferInstance, L.map (· + z), T, hT, ht, ?_⟩
    funext p
    rw [Function.comp_apply, score, score, C.balance_shift]
  win := C.win

variable (X) [Nonempty X]

abbrev wireBal (a b : Plane) := C.balance (Layout.wire a b X) (wire X K)

end Setting
end Envelope
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Envelope_Close
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Thermalization of the height bound

The height obstruction plus TP upper bound yield the desired
product formula at each field of interest (for the very same cold
price).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Subfield ℂ}

/-- Wire-tight admissible prices have the full direct sum law. -/
def upgrade {H : ColdPrice K} {v : AbsoluteValue K ℝ} (htp : H.tpUpper)
    (p : Points H v) (hw : WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    (p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => le_shared I htp p.property.1 hw hs) hL hb)

variable [NumberField K]

def Setting.samples (C : Setting K) (htp : C.H.tpUpper)
    (p : C.Space) (hw : ∀ v, WireTight C.H (p v).val) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v where
  av := C.av v
  price := upgrade htp (p v) (hw v)
  av_map := C.av_apply v
  upper L _ h := upper (p v).property.1 L h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cold price from a height obstruction

Take as input `TensorHeight.HeightObstruction` from the OAI.NumberTheory.Transcendence library:
on number fields within `ℂ` containing `i`, it supplies a
`Flat.Profile` with a height obstruction for archimedean + dyadic
measurements. Convert it to our price conventions and extract
an archimedean-only obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel

variable (v : _root_.OAI.NumberTheory.Transcendence.Tensor.Flat.Profile)
  {X I : Type}
  [Fintype I]

open scoped Classical in
/-- Log-profile extended trivially on empty shapes. -/
def fee (L : Layout Plane X) (T : X → ℂ) : WithBot ℝ :=
  if Nonempty X then logBot (v.ρ L T) else ⊥

lemma fee_empty [IsEmpty X] (L : Layout Plane X) (T) :
    fee v L T = ⊥ := ite_eq_right (not_nonempty_iff.mpr inferInstance)

variable [Finite X]

lemma fee_zero (L : Layout Plane X) : fee v L 0 = ⊥ := by
  rcases isEmpty_or_nonempty X with h | h
  · exact fee_empty ..
  · rw [fee, ite_eq_left h, v.zero, logBot_zero]

lemma exp_fee [Nonempty X] (L : Layout Plane X) (T) :
    expBot (fee v L T) = v.ρ L T := by
  rw [fee, ite_eq_left (by infer_instance), expBot_logBot (v.nonneg ..)]

lemma fee_eq_log (L : Layout Plane X) {T : X → ℂ} (h : T ≠ 0) :
    fee v L T = Real.log (v.ρ L T) := by
  have : Nonempty X := (Function.ne_iff.mp h).nonempty
  have hpos := zero_lt_one.trans_le (v.one_le L h)
  rw [fee, ite_eq_left this, logBot_of_ne_zero hpos.ne']

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Height_Obstruction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instIsHaarMeasureDmul _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsAddHaarMeasureCompletionDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsHaarMeasureUnitsCompletionDmul _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsOpenPosMeasureUnitsCompletionUnitsDx _root_.OAI.NumberTheory.Transcendence.Arith.Place.instIsPretransitiveAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instNonemptyElemPlacePlaces _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSecondCountableTopologyUnitsCompletion _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From archimedean to finite-place obstruction

Suppose we have a purely archimedean obstruction to exponential
savings (`ArchOnly`). We upgrade to `ColdPrice.height`: finite
places, with cheap perturbations, enter the height inequality.

Idea. If height is violated at a high power, we can patch perturbations
for the different finite places by scalar linear combinations.
We now have an integral tensor T, and a cheaper Z, so that T-Z
at finite places and T at infinity fit some rates with negative
mean. We want to:

* Rescale T-Z to be integral, with (rescaled) T archimedean-small;
* Amplify the expansion T-Z at infinity to violate `ArchOnly`.

But: Z can have uncontrolled size at infinity. So *first* we
amplify at finite places, using T = (T-Z) + Z. This trades a small
change in rates for a situation with control (at worst exponential
size at infinity, with price gap growing linearly).

* `Pair.amplify`: the first (finite-place) amplification.
* `Pair.endgame`: the second (archimedean) amplification.
* `Pair.obstruction`: putting these together.
* `archOnly_height`: applying this to prove the height obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open Real NumberField Filter Topology
open OAI.NumberTheory.Transcendence Tensor Arith Gauge

variable {K X : Type} [Field K] [Finite X]
  {H : ColdPrice K} {L : Layout Plane X} {S : Finset Plane}
  {T Z : X → K} {r : Place K → ℝ} {h g θ μ : ℝ}

variable [NumberField K]

/-- A tensor under consideration, with a cheap perturbation Z.
Finite-place bounds are estimated *with* the perturbation. -/
structure Pair (H : ColdPrice K) (L : Layout Plane X)
    (T Z : X → K) (r : Place K → ℝ) (h g : ℝ) : Prop where
  price : H.val L T = ↑h
  cheap : H.val L Z ≤ ↑(h - g)
  fin (v : FinPlace K) (x : X) : v.abv ((T - Z) x) ≤ exp (r (.fin v))
  arch (w : InfinitePlace K) : archEu w T ≤ exp (r (.inf w))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Hecke
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree-one prime series for Hecke characters

`hecke_hasResidues`, `hecke_residue`: the prime series with weight at
`p` given by the sum of Euler coefficients at primes of norm `p` times
`(p-1)/p² * log p` (exponent `1-s` on `p`, as in `HasResidues`) has
a simple-pole meromorphic continuation in `Re s > 1 / 2`. Its residues are
minus the orders of the Hecke L-function; in `Re s ≥ 1` these vanish
except for the trivial character at 1.

See `OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums` for the boundary analysis. We need
to reach inside the critical strip: on any closed half-plane of real
part `≥ 1 / 2 + 2ε` the correction for excluding higher degrees and
higher powers is dominated by a sum of `p⁻¹⁻²ᵋ`. The adjustment in
our prime series by `1 - 1/p` is another convergent correction.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter OAI.NumberTheory.Transcendence Arith PeriodRelations.Frobenius.CharacterSums
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] (χ : CFT.Hecke K)

-- In Frobenius.CharacterSums notation: `L χ` is the Hecke L-function. At a finite
-- place, `d` is the Euler denominator `1 - x`, and `error` is the
-- correction (to subtract from its log derivative) for higher powers
-- or higher residue degree. These errors are summed over places above
-- each `p` into `term`, then over `p` into `E`. `res` is minus the
-- order of the L-function; `F_sum` supplies the Dirichlet series in
-- the right half-plane after error subtraction.

namespace HeckePrimeAux

section Log

-- `HasResidues` uses the value of the regular part at the center,
-- so we need the constant term of the Laurent expansion at every point.
def regular (s : ℂ) :=
  limUnder (𝓝[≠] s) (fun z => logDeriv (L χ)⁻¹ z - res χ s / (z - s))

end Log

def series (s : ℂ) : ℂ := regular χ s - E χ s

end HeckePrimeAux

open HeckePrimeAux

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Binary
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The binary split

As in the exact split lemma. Fix a lattice pad with efficient alphabets.
Against any context, copy the two pieces out to `A` and `B` (the old holding
cell augmented with a wall on each side).

* Lower bound via the two-share read in the pad group. One direction of the
  binary baseline formula suffices, from the diagonal.
* Upper bound by starting with a diagonal on `A` and revealing the second
  piece, which is already available on the old cell.

This gives a birth by the fresh criterion. All estimates are uniform in
the old cell and in the context.
-/

noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

variable {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h)
variable {E : Type} (x : E → 𝓞 K) (A B : Cell)

/-! ## The gadget -/

/-- First piece: copy the fresh label itself.
Second piece: use the efficient alphabet. -/
def gadget : View Plane (E × P.G) :=
  View.copies A.vertices Prod.snd ⊔
    View.copies B.vertices (fun z => P.tag (x z.1 - P.rep z.2))

/-! ## The lower bound -/

/-! ## Numerics -/

/-! ## Price estimates -/

/-! ## Birth -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_FitTheorem
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fitting price bounds

This is a specialization and simplification of the separation argument in the ERH
manuscript, `t:fit`, `t:proportional` and the associated selections of a spectral point.
Our main lemma `fit_prices` directly finds a single price (not a measure) simultaneously
achieving certain exact prescriptions, plus **one** possibly-slack upper bound. This on
an arbitrary type of sites — the finite-subset reductions are internal.

Here are the inputs:
* Systems of lower and upper bounds on tensor prices. They must be consistent: no
  ordinary restriction on *products* immediately contradicts the bounds.
* An anchor tensor `A` with strictly positive lower bound `R`; we will fit prices charging
  it exactly `R`. Also a target tensor with an upper bound we want to enforce.
* *Pages* in the system are site maps from some other priced space. They come with exact
  bounds for every mapped tensor. Each page must see the anchor (exactly priced at `R`).
  Every edge of a spanning star must be on some page (or be the target itself).

We fit all page prices and enforce the target's upper bound. We can also require sharpness in
the cases of already matched upper and lower bounds on a pair related by restriction.

Proof strategy:
* Consistency extends to all pointwise price comparisons, by the comparison lemma and
  using star edges to pay the bounded overhead.
* Consider nonnegative "penalties": functions on prices bounded by the price differences
  (upper-bounded tensor's actual price minus lower-bounded tensor's actual price),
  even after arbitrary amplification, at *bounded difference between prescribed bounds*.
  For each such penalty, look at prices respecting the anchor and meeting the target
  upper bound, up to some tolerance, even with the penalty added to the target price.
  These sets are nonempty (or a single comparison contradicts consistency). They are
  directed since penalties can be combined by addition. So we get a filter respecting
  the target asymptotically and with every penalty converging to zero.
* By the max-probe lemma, on each page we have penalties for detecting any reversal
  of comparisons of page tensor prices. These force convergence to all given page
  prices (compare powers against powers of the anchor). The spanning star then gives
  eventual distance bounds, so taking an ultralimit suffices.

Cf. also for related problems: `SpectralBooks` files on spectral extension (different
tensor library); TensorPrice `Stretch` (price extension).
-/

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit

variable {K S : Type} [Field K]

variable {L U : Bounds K S} {A T : Obj K S} {R M : ℝ}

/-! ## Consistency for comparison -/

def Stronger (L U : Bounds K S) : Prop :=
  ∀ ⦃x y : Obj K S⦄ ⦃r u : ℝ⦄, L x r → U y u →
    (∀ q : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, q x ≤ q y) → r ≤ u

/-! ## Penalties and the filter -/

/-- A nonnegative function on prices which, after arbitrary amplification, can still
be charged to price differences with bounded difference of prescribed bounds. -/
def Penalty (L U : Bounds K S) (f : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S → ℝ) : Prop :=
  (∀ q, 0 ≤ f q) ∧ ∃ B, ∀ n : ℕ,
    ∃ x y r u, L x r ∧ U y u ∧ u - r ≤ B ∧ ∀ q : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, n * f q ≤ q y - q x

/-! ## Forcing convergence to page prices -/

/-! ## Building systems of bounds -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Support
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Support estimates for the pulse cells

The common and input walls, the especially large support needed for
controllers, and gap-wall bounds separating packets at small support.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

variable {q : ℕ} (p : Params q) (P : Plane)

/-! ### Gap separation -/

variable {P}

@[reducible] noncomputable def ec9761_3869_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_3869_1_21

@[reducible] noncomputable def ec9761_3869_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_3869_1_16

@[reducible] noncomputable def ec9761_3869_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_3869_1_21

@[reducible] noncomputable def ec9761_3869_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_3869_1_16

@[reducible] noncomputable def ec9761_3869_1_29 :
    Nat :=
  ec9761_3869_1_27 (nat_lit 1)

@[reducible] noncomputable def ec9761_3869_1_31 :
    Nat :=
  ec9761_3869_1_28 (nat_lit 1)

@[reducible] noncomputable def ec9761_3869_1_32 :
    Nat :=
  ec9761_3869_1_23 (nat_lit 1)

@[reducible] noncomputable def ec9761_3869_1_34 :
    Nat :=
  ec9761_3869_1_26 ec9761_3869_1_1

@[reducible] noncomputable def ec9761_3869_1_35 :
    Nat :=
  Nat.add (nat_lit 0) ec9761_3869_1_29

@[reducible] noncomputable def ec9761_3869_1_36 :
    Nat :=
  Nat.mul (nat_lit 2) ec9761_3869_1_31

@[reducible] noncomputable def ec9761_3869_1_37 :
    Nat :=
  Nat.mul (nat_lit 10000) ec9761_3869_1_32

@[reducible] noncomputable def ec9761_3869_1_38 :
    Nat :=
  ec9761_3869_1_27 ec9761_3869_1_6

@[reducible] noncomputable def ec9761_3869_1_40 :
    Nat :=
  ec9761_3869_1_28 ec9761_3869_1_1

@[reducible] noncomputable def ec9761_3869_1_43 :
    Nat :=
  Nat.add (nat_lit 0) ec9761_3869_1_40

@[reducible] noncomputable def ec9761_3869_1_45 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec9761_3869_1_35

@[reducible] noncomputable def ec9761_3869_1_55 :
    Nat :=
  Nat.add ec9761_3869_1_34 ec9761_3869_1_36

@[reducible] noncomputable def ec9761_3869_1_57 :
    Nat :=
  Nat.add ec9761_3869_1_37 ec9761_3869_1_38

@[reducible] noncomputable def ec9761_3869_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_3869_1_77

@[reducible] noncomputable def ec9761_3869_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_3869_1_77

@[reducible] noncomputable def ec9761_3869_1_80 :
    Nat :=
  ec9761_3869_1_78 (nat_lit 1)

@[reducible] noncomputable def ec9761_3869_1_81 :
    Nat :=
  ec9761_3869_1_79 (nat_lit 1)

@[reducible] noncomputable def ec9761_3869_1_83 :
    Nat :=
  Nat.add (nat_lit 0) ec9761_3869_1_81

@[reducible] noncomputable def ec9761_3869_1_84 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_5

@[reducible] noncomputable def ec9761_3869_1_85 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_5

@[reducible] noncomputable def ec9761_3869_1_87 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_15

@[reducible] noncomputable def ec9761_3869_1_88 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_15

@[reducible] noncomputable def ec9761_3869_1_89 :
    Nat :=
  ec9761_3869_1_2 ec9761_3869_1_83

@[reducible] noncomputable def ec9761_3869_1_90 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_33

@[reducible] noncomputable def ec9761_3869_1_91 :
    Nat :=
  Nat.mul (nat_lit 594) ec9761_3869_1_87

@[reducible] noncomputable def ec9761_3869_1_92 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_33

@[reducible] noncomputable def ec9761_3869_1_94 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_39

@[reducible] noncomputable def ec9761_3869_1_95 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_39

@[reducible] noncomputable def ec9761_3869_1_97 :
    Nat :=
  Nat.mul (nat_lit 256) ec9761_3869_1_95

@[reducible] noncomputable def ec9761_3869_1_98 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_42

@[reducible] noncomputable def ec9761_3869_1_99 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_42

@[reducible] noncomputable def ec9761_3869_1_100 :
    Nat :=
  Nat.mul (nat_lit 4) ec9761_3869_1_94

@[reducible] noncomputable def ec9761_3869_1_101 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_47

@[reducible] noncomputable def ec9761_3869_1_102 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_47

@[reducible] noncomputable def ec9761_3869_1_104 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_50

@[reducible] noncomputable def ec9761_3869_1_105 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_50

@[reducible] noncomputable def ec9761_3869_1_106 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_52

@[reducible] noncomputable def ec9761_3869_1_107 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_52

@[reducible] noncomputable def ec9761_3869_1_109 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_54

@[reducible] noncomputable def ec9761_3869_1_110 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_54

@[reducible] noncomputable def ec9761_3869_1_111 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_62

@[reducible] noncomputable def ec9761_3869_1_112 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_62

@[reducible] noncomputable def ec9761_3869_1_113 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_69

@[reducible] noncomputable def ec9761_3869_1_114 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_69

@[reducible] noncomputable def ec9761_3869_1_116 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_71

@[reducible] noncomputable def ec9761_3869_1_117 :
    Nat :=
  Nat.mul (nat_lit 5000) ec9761_3869_1_114

@[reducible] noncomputable def ec9761_3869_1_118 :
    Nat :=
  Nat.mul (nat_lit 2) ec9761_3869_1_113

@[reducible] noncomputable def ec9761_3869_1_121 :
    Nat :=
  Nat.mul (nat_lit 4) ec9761_3869_1_113

@[reducible] noncomputable def ec9761_3869_1_122 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_71

@[reducible] noncomputable def ec9761_3869_1_124 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_73

@[reducible] noncomputable def ec9761_3869_1_125 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_73

@[reducible] noncomputable def ec9761_3869_1_127 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_75

@[reducible] noncomputable def ec9761_3869_1_128 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_75

@[reducible] noncomputable def ec9761_3869_1_129 :
    Nat :=
  ec9761_3869_1_79 ec9761_3869_1_76

@[reducible] noncomputable def ec9761_3869_1_130 :
    Nat :=
  ec9761_3869_1_78 ec9761_3869_1_76

@[reducible] noncomputable def ec9761_3869_1_131 :
    Nat :=
  Nat.mul (nat_lit 4) ec9761_3869_1_128

@[reducible] noncomputable def ec9761_3869_1_135 :
    Nat :=
  Nat.add ec9761_3869_1_80 ec9761_3869_1_88

@[reducible] noncomputable def ec9761_3869_1_138 :
    Nat :=
  ec9761_3869_1_2 ec9761_3869_1_135

@[reducible] noncomputable def ec9761_3869_1_139 :
    Nat :=
  Nat.add ec9761_3869_1_91 ec9761_3869_1_97

@[reducible] noncomputable def ec9761_3869_1_140 :
    Nat :=
  Nat.add ec9761_3869_1_100 ec9761_3869_1_90

@[reducible] noncomputable def ec9761_3869_1_141 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2496)) ec9761_3869_1_139

@[reducible] noncomputable def ec9761_3869_1_142 :
    Nat :=
  ec9761_3869_1_4 ec9761_3869_1_140

@[reducible] noncomputable def ec9761_3869_1_145 :
    Nat :=
  Nat.add ec9761_3869_1_102 ec9761_3869_1_98

@[reducible] noncomputable def ec9761_3869_1_146 :
    Nat :=
  ec9761_3869_1_8 ec9761_3869_1_145

@[reducible] noncomputable def ec9761_3869_1_149 :
    Nat :=
  Nat.add ec9761_3869_1_87 ec9761_3869_1_127

@[reducible] noncomputable def ec9761_3869_1_150 :
    Nat :=
  Nat.add ec9761_3869_1_85 ec9761_3869_1_129

@[reducible] noncomputable def ec9761_3869_1_151 :
    Nat :=
  Nat.add ec9761_3869_1_107 ec9761_3869_1_109

@[reducible] noncomputable def ec9761_3869_1_152 :
    Nat :=
  Nat.add ec9761_3869_1_99 ec9761_3869_1_122

@[reducible] noncomputable def ec9761_3869_1_153 :
    Nat :=
  Nat.add ec9761_3869_1_104 ec9761_3869_1_111

@[reducible] noncomputable def ec9761_3869_1_154 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639199)) ec9761_3869_1_149

@[reducible] noncomputable def ec9761_3869_1_155 :
    Nat :=
  ec9761_3869_1_4 ec9761_3869_1_150

@[reducible] noncomputable def ec9761_3869_1_156 :
    Nat :=
  Nat.add ec9761_3869_1_131 ec9761_3869_1_92

@[reducible] noncomputable def ec9761_3869_1_157 :
    Nat :=
  Nat.add ec9761_3869_1_101 ec9761_3869_1_118

@[reducible] noncomputable def ec9761_3869_1_158 :
    Nat :=
  ec9761_3869_1_8 ec9761_3869_1_153

@[reducible] noncomputable def ec9761_3869_1_159 :
    Nat :=
  ec9761_3869_1_8 ec9761_3869_1_152

@[reducible] noncomputable def ec9761_3869_1_160 :
    Nat :=
  ec9761_3869_1_8 ec9761_3869_1_157

@[reducible] noncomputable def ec9761_3869_1_161 :
    Nat :=
  Nat.add ec9761_3869_1_117 ec9761_3869_1_106

@[reducible] noncomputable def ec9761_3869_1_163 :
    Nat :=
  ec9761_3869_1_8 ec9761_3869_1_161

@[reducible] noncomputable def ec9761_3869_1_164 :
    Nat :=
  Nat.add ec9761_3869_1_112 ec9761_3869_1_121

@[reducible] noncomputable def ec9761_3869_1_165 :
    Nat :=
  ec9761_3869_1_8 ec9761_3869_1_164

@[reducible] noncomputable def ec9761_3869_1_166 :
    Nat :=
  Nat.add ec9761_3869_1_116 ec9761_3869_1_125

@[reducible] noncomputable def ec9761_3869_1_168 :
    Nat :=
  Nat.add ec9761_3869_1_130 ec9761_3869_1_113

@[reducible] noncomputable def ec9761_3869_1_169 :
    Nat :=
  Nat.add ec9761_3869_1_127 ec9761_3869_1_124

@[reducible] noncomputable def ec9761_3869_1_170 :
    Nat :=
  ec9761_3869_1_4 ec9761_3869_1_168

@[reducible] noncomputable def ec9761_3869_1_171 :
    Nat :=
  ec9761_3869_1_8 ec9761_3869_1_169

@[reducible] noncomputable def ec9761_3869_1_176 :
    Nat :=
  Nat.add ec9761_3869_1_156 ec9761_3869_1_84

@[reducible] noncomputable def ec9761_3869_1_177 :
    Nat :=
  ec9761_3869_1_4 ec9761_3869_1_176

@[reducible] noncomputable def ec9761_3869_1_178 :
    Nat :=
  Nat.add ec9761_3869_1_158 ec9761_3869_1_89

@[reducible] noncomputable def ec9761_3869_1_180 :
    Nat :=
  Nat.add ec9761_3869_1_151 ec9761_3869_1_105

@[reducible] noncomputable def ec9761_3869_1_181 :
    Nat :=
  ec9761_3869_1_8 ec9761_3869_1_180

@[reducible] noncomputable def ec9761_3869_1_183 :
    Nat :=
  Nat.add ec9761_3869_1_138 ec9761_3869_1_146

@[reducible] noncomputable def ec9761_3869_1_184 :
    Nat :=
  Nat.add ec9761_3869_1_166 ec9761_3869_1_110

@[reducible] noncomputable def ec9761_3869_1_185 :
    Nat :=
  ec9761_3869_1_8 ec9761_3869_1_184

@[reducible] noncomputable def ec9761_3869_1_186 :
    Nat :=
  Nat.add ec9761_3869_1_154 ec9761_3869_1_155

@[reducible] noncomputable def ec9761_3869_1_187 :
    Nat :=
  Nat.add ec9761_3869_1_141 ec9761_3869_1_170

@[reducible] noncomputable def ec9761_3869_1_188 :
    Nat :=
  Nat.add ec9761_3869_1_165 ec9761_3869_1_160

@[reducible] noncomputable def ec9761_3869_1_189 :
    Nat :=
  Nat.add ec9761_3869_1_177 ec9761_3869_1_142

@[reducible] noncomputable def ec9761_3869_1_190 :
    Nat :=
  Nat.add ec9761_3869_1_163 ec9761_3869_1_171

@[reducible] noncomputable def ec9761_3869_1_193 :
    Nat :=
  Nat.add ec9761_3869_1_178 ec9761_3869_1_183

@[reducible] noncomputable def ec9761_3869_1_194 :
    Nat :=
  Nat.add ec9761_3869_1_181 ec9761_3869_1_185

@[reducible] noncomputable def ec9761_3869_1_197 :
    Nat :=
  Nat.add ec9761_3869_1_159 ec9761_3869_1_194

@[reducible] noncomputable def ec9761_3869_1_199 :
    Nat :=
  Nat.add ec9761_3869_1_186 ec9761_3869_1_189

@[reducible] noncomputable def ec9761_3869_1_200 :
    Nat :=
  Nat.add ec9761_3869_1_188 ec9761_3869_1_190

@[reducible] noncomputable def ec9761_3869_1_205 :
    Nat :=
  Nat.add ec9761_3869_1_187 ec9761_3869_1_197

@[reducible] noncomputable def ec9761_3869_1_222 :
    Nat :=
  Nat.add ec9761_3869_1_193 ec9761_3869_1_200

@[reducible] noncomputable def ec9761_3869_1_223 :
    Nat :=
  Nat.add ec9761_3869_1_199 ec9761_3869_1_205

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Low
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low digit propagation

We instantiate the propagation induction twice, verifying

* tag propagation for full signals;
* knowledge propagation for residuals modulo a fixed precision.

At product gates, the complementary walls interplay with momentum
decomposition in the two variants much as for probe depth.
Here decomposition comes from

* the virtual spectral algebra product rule (in particular
  both factors must be in the last spectrum at their momenta);
* infimal convolution for knowledge.

See `Tagged` for how we can use finite geometry also on
the compactification.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor NumberField Propagate Set Filter

variable {K : Type} [Field K] [NumberField K] {E : Type} {V : View Plane E}
  {q : ℕ} {p : Params q}

lemma threshold (p : Params q) : 1 ≤ p.B ^ 4 :=
  one_le_pow₀ ((show (1 : ℝ) ≤ 10 ^ 4 by norm_num).trans p.B_ge)

section Tag

lemma band_ne (w : Window p) {i h : ℕ} (hi : 0 < i) :
    (0 : Plane) ∉ w.band i h :=
  fun hb => p.eta_pos.not_ge (w.eta_le hi hb)

variable {k : Type} [Field k] {m : ℕ} {A : SpectralAlgebra k m} {t : CoreTest K A E}

/-- Tag test on full signals. -/
def test (t : CoreTest K A E) : (E → 𝓞 K × 𝓞 K) →+* A :=
  t.eval.comp ((RingHom.snd _ _).compLeft E)

end Tag

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Accounting
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integration for the two-cost comparison

We change variables (vertical reflection and scaling) so that the
conditioning cost cancels against part of the saving on the
completion side, and integrate a homogeneous majorant for their
sum plus the gain. This implements the crucial D₀ cancellation in
the manuscript without needing a symbol for D₀.

Use the two-cost comparison to get a lower bound for E(c(1+σ)). An affine
line which goes through this bound and the upper bound for E(c) also gives
a lower bound further right, by convexity.
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## Majorant estimate

The majorant only needs two errors relative to mirror data, near the
vertical and the diagonal. The latter costs O(c²): this precision is
possible because the excess here is itself O(c).
-/

def mirrorTerm := cone.indicator (fun P => P 1 - P 0)
def diag : Set Plane := {P | |P 0 - P 1| ≤ 2 * p.c}

/-! ## Cancellation and gain -/

def slope : ℝ :=
  beta p * (Real.log (q - 2 * p.eta) - Real.log (1 + 2 * p.eta))

/-! ## Combining -/

/-! ## Price secant -/

@[reducible] noncomputable def ec73359_12287_1_7 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec73359_12287_1_29 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_7 q p)

@[reducible] noncomputable def ec73359_12287_1_50 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_0 (ec73359_12287_1_7 q p)

@[reducible] noncomputable def ec73359_12287_1_56 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_29 q p)

@[reducible] noncomputable def ec73359_12287_1_72 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12287_1_29 q p)

@[reducible] noncomputable def ec73359_12287_1_73 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_50 q p)

@[reducible] noncomputable def ec73359_12287_1_145 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_110 (ec73359_12287_1_7 q p) ec73359_12287_1_30

@[reducible] noncomputable def ec73359_12287_1_156 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_145 q p)

@[reducible] noncomputable def ec73359_12287_1_158 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12287_1_156 q p)

@[reducible] noncomputable def ec73359_12287_1_166 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_0 (ec73359_12287_1_145 q p)

@[reducible] noncomputable def ec73359_12287_1_172 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) ec73359_12287_1_10 (ec73359_12287_1_73 q p) ec73359_12287_1_105

@[reducible] noncomputable def ec73359_12287_1_174 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_166 q p)

@[reducible] noncomputable def ec73359_12287_1_178 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec73359_12287_1_166 q p)

@[reducible] noncomputable def ec73359_12287_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_164

@[reducible] noncomputable def ec73359_12287_1_186 :
    Nat :=
  ec73359_12287_1_171 ec73359_12287_1_10

@[reducible] noncomputable def ec73359_12287_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_182

@[reducible] noncomputable def ec73359_12287_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_187

@[reducible] noncomputable def ec73359_12287_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_192

@[reducible] noncomputable def ec73359_12287_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_201

@[reducible] noncomputable def ec73359_12287_1_215 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec73359_12287_1_50 q p) ec73359_12287_1_132

@[reducible] noncomputable def ec73359_12287_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_213

@[reducible] noncomputable def ec73359_12287_1_219 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_61 (ec73359_12287_1_50 q p) ec73359_12287_1_155

@[reducible] noncomputable def ec73359_12287_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12287_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec73359_12287_1_12 ec73359_12287_1_139 ec73359_12287_1_104

@[reducible] noncomputable def ec73359_12287_1_222 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_118 q (ec73359_12287_1_166 q p)

@[reducible] noncomputable def ec73359_12287_1_223 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) ec73359_12287_1_36 (ec73359_12287_1_29 q p) (ec73359_12287_1_172 q p)

@[reducible] noncomputable def ec73359_12287_1_224 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_61 (ec73359_12287_1_166 q p) ec73359_12287_1_46

@[reducible] noncomputable def ec73359_12287_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_218

@[reducible] noncomputable def ec73359_12287_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec73359_12287_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec73359_12287_1_4 ec73359_12287_1_146 ec73359_12287_1_102

@[reducible] noncomputable def ec73359_12287_1_229 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12287_1_219 q p)

@[reducible] noncomputable def ec73359_12287_1_232 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_219 q p)

@[reducible] noncomputable def ec73359_12287_1_235 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_222 q p)

@[reducible] noncomputable def ec73359_12287_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_227

@[reducible] noncomputable def ec73359_12287_1_239 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec73359_12287_1_219 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec73359_12287_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_238

@[reducible] noncomputable def ec73359_12287_1_247 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12287_1_34 ec73359_12287_1_221

@[reducible] noncomputable def ec73359_12287_1_250 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_61 (ec73359_12287_1_222 q p)

@[reducible] noncomputable def ec73359_12287_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_243

@[reducible] noncomputable def ec73359_12287_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec73359_12287_1_32 ec73359_12287_1_228

@[reducible] noncomputable def ec73359_12287_1_260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_251

@[reducible] noncomputable def ec73359_12287_1_265 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_250 q p (ec73359_12287_1_18 q)

@[reducible] noncomputable def ec73359_12287_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_260

@[reducible] noncomputable def ec73359_12287_1_267 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_266

@[reducible] noncomputable def ec73359_12287_1_268 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_266

@[reducible] noncomputable def ec73359_12287_1_270 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12287_1_174 q p) ec73359_12287_1_167

@[reducible] noncomputable def ec73359_12287_1_271 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_265 q p)

@[reducible] noncomputable def ec73359_12287_1_272 :
    Nat :=
  ec73359_12287_1_267 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_273 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_118 q (ec73359_12287_1_224 q p)

@[reducible] noncomputable def ec73359_12287_1_274 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec73359_12287_1_265 q p)

@[reducible] noncomputable def ec73359_12287_1_275 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_61 ec73359_12287_1_132 (ec73359_12287_1_166 q p)

@[reducible] noncomputable def ec73359_12287_1_276 :
    Nat :=
  ec73359_12287_1_268 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_278 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_3

@[reducible] noncomputable def ec73359_12287_1_279 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_3

@[reducible] noncomputable def ec73359_12287_1_280 :
    Nat :=
  Nat.mul (nat_lit 69) ec73359_12287_1_272

@[reducible] noncomputable def ec73359_12287_1_281 :
    Nat :=
  Nat.mul (nat_lit 8) ec73359_12287_1_276

@[reducible] noncomputable def ec73359_12287_1_282 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec73359_12287_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec73359_12287_1_11 (ec73359_12287_1_50 q p) (ec73359_12287_1_239 q p)

@[reducible] noncomputable def ec73359_12287_1_283 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12287_1_276

@[reducible] noncomputable def ec73359_12287_1_284 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) (nat_lit 1) (ec73359_12287_1_265 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 980))

@[reducible] noncomputable def ec73359_12287_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec73359_12287_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec73359_12287_1_8 ec73359_12287_1_225 ec73359_12287_1_103

@[reducible] noncomputable def ec73359_12287_1_286 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec73359_12287_1_264 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec73359_12287_1_289 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_26

@[reducible] noncomputable def ec73359_12287_1_290 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_26

@[reducible] noncomputable def ec73359_12287_1_291 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 304350)) ec73359_12287_1_283

@[reducible] noncomputable def ec73359_12287_1_292 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_12287_1_290

@[reducible] noncomputable def ec73359_12287_1_294 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_65

@[reducible] noncomputable def ec73359_12287_1_296 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12287_1_290

@[reducible] noncomputable def ec73359_12287_1_297 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_65

@[reducible] noncomputable def ec73359_12287_1_298 :
    Nat :=
  Nat.mul (nat_lit 594) ec73359_12287_1_289

@[reducible] noncomputable def ec73359_12287_1_303 :
    Nat :=
  Nat.add ec73359_12287_1_195 ec73359_12287_1_186

@[reducible] noncomputable def ec73359_12287_1_304 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_92

@[reducible] noncomputable def ec73359_12287_1_305 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_92

@[reducible] noncomputable def ec73359_12287_1_309 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec73359_12287_1_37 (ec73359_12287_1_282 q p)

@[reducible] noncomputable def ec73359_12287_1_311 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_106

@[reducible] noncomputable def ec73359_12287_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_12287_1_28 ec73359_12287_1_285

@[reducible] noncomputable def ec73359_12287_1_316 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_106

@[reducible] noncomputable def ec73359_12287_1_317 :
    Nat :=
  ec73359_12287_1_5 ec73359_12287_1_303

@[reducible] noncomputable def ec73359_12287_1_318 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_230 q (ec73359_12287_1_166 q p)

@[reducible] noncomputable def ec73359_12287_1_319 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_117

@[reducible] noncomputable def ec73359_12287_1_321 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_117

@[reducible] noncomputable def ec73359_12287_1_322 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_61 ec73359_12287_1_46 (ec73359_12287_1_275 q p)

@[reducible] noncomputable def ec73359_12287_1_323 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_123

@[reducible] noncomputable def ec73359_12287_1_324 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_123

@[reducible] noncomputable def ec73359_12287_1_326 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_3 (ec73359_12287_1_271 q p) ec73359_12287_1_96

@[reducible] noncomputable def ec73359_12287_1_327 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_128

@[reducible] noncomputable def ec73359_12287_1_328 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_128

@[reducible] noncomputable def ec73359_12287_1_331 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_63) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) ec73359_12287_1_63 ec73359_12287_1_146 (ec73359_12287_1_223 q p)

@[reducible] noncomputable def ec73359_12287_1_332 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_131

@[reducible] noncomputable def ec73359_12287_1_334 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_131

@[reducible] noncomputable def ec73359_12287_1_336 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_152

@[reducible] noncomputable def ec73359_12287_1_337 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_152

@[reducible] noncomputable def ec73359_12287_1_341 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_164

@[reducible] noncomputable def ec73359_12287_1_342 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_164

@[reducible] noncomputable def ec73359_12287_1_343 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_61 (ec73359_12287_1_318 q p) (Real.log (ec73359_12287_1_18 q))

@[reducible] noncomputable def ec73359_12287_1_344 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12287_1_342

@[reducible] noncomputable def ec73359_12287_1_345 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_182

@[reducible] noncomputable def ec73359_12287_1_346 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_182

@[reducible] noncomputable def ec73359_12287_1_347 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_230 q (ec73359_12287_1_224 q p)

@[reducible] noncomputable def ec73359_12287_1_348 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_187

@[reducible] noncomputable def ec73359_12287_1_351 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_187

@[reducible] noncomputable def ec73359_12287_1_353 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_192

@[reducible] noncomputable def ec73359_12287_1_354 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_192

@[reducible] noncomputable def ec73359_12287_1_356 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec73359_12287_1_14) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec73359_12287_1_14 (ec73359_12287_1_151 q) (ec73359_12287_1_286 q)

@[reducible] noncomputable def ec73359_12287_1_358 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_201

@[reducible] noncomputable def ec73359_12287_1_359 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_201

@[reducible] noncomputable def ec73359_12287_1_361 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_213

@[reducible] noncomputable def ec73359_12287_1_362 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12287_1_358

@[reducible] noncomputable def ec73359_12287_1_363 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_88) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) ec73359_12287_1_88 ec73359_12287_1_21 (ec73359_12287_1_331 q p)

@[reducible] noncomputable def ec73359_12287_1_364 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_213

@[reducible] noncomputable def ec73359_12287_1_365 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12287_1_364

@[reducible] noncomputable def ec73359_12287_1_367 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_218

@[reducible] noncomputable def ec73359_12287_1_368 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12287_1_361

@[reducible] noncomputable def ec73359_12287_1_369 :
    Nat :=
  Nat.mul (nat_lit 3) ec73359_12287_1_361

@[reducible] noncomputable def ec73359_12287_1_370 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_218

@[reducible] noncomputable def ec73359_12287_1_374 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_227

@[reducible] noncomputable def ec73359_12287_1_375 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec73359_12287_1_27 (ec73359_12287_1_356 q)

@[reducible] noncomputable def ec73359_12287_1_378 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_227

@[reducible] noncomputable def ec73359_12287_1_379 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_118 q (ec73359_12287_1_347 q p)

@[reducible] noncomputable def ec73359_12287_1_381 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12287_1_378

@[reducible] noncomputable def ec73359_12287_1_382 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_238

@[reducible] noncomputable def ec73359_12287_1_383 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_238

@[reducible] noncomputable def ec73359_12287_1_385 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_243

@[reducible] noncomputable def ec73359_12287_1_386 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_243

@[reducible] noncomputable def ec73359_12287_1_387 :
    Nat :=
  Nat.mul (nat_lit 3) ec73359_12287_1_386

@[reducible] noncomputable def ec73359_12287_1_388 :
    Nat :=
  Nat.mul (nat_lit 256) ec73359_12287_1_385

@[reducible] noncomputable def ec73359_12287_1_389 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12287_1_386

@[reducible] noncomputable def ec73359_12287_1_390 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_251

@[reducible] noncomputable def ec73359_12287_1_391 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_251

@[reducible] noncomputable def ec73359_12287_1_392 :
    Nat :=
  ec73359_12287_1_268 ec73359_12287_1_260

@[reducible] noncomputable def ec73359_12287_1_394 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_26) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_26 ec73359_12287_1_146 (ec73359_12287_1_326 q p)

@[reducible] noncomputable def ec73359_12287_1_395 :
    Nat :=
  ec73359_12287_1_267 ec73359_12287_1_260

@[reducible] noncomputable def ec73359_12287_1_397 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_101) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) ec73359_12287_1_101 ec73359_12287_1_23 (ec73359_12287_1_363 q p)

@[reducible] noncomputable def ec73359_12287_1_399 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_6) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) ec73359_12287_1_6 (ec73359_12287_1_275 q p) (ec73359_12287_1_284 q p)

@[reducible] noncomputable def ec73359_12287_1_401 :
    Nat :=
  Nat.add ec73359_12287_1_278 ec73359_12287_1_296

@[reducible] noncomputable def ec73359_12287_1_402 :
    Nat :=
  Nat.add ec73359_12287_1_280 ec73359_12287_1_292

@[reducible] noncomputable def ec73359_12287_1_404 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7378)) ec73359_12287_1_402

@[reducible] noncomputable def ec73359_12287_1_409 :
    Nat :=
  Nat.add ec73359_12287_1_327 ec73359_12287_1_304

@[reducible] noncomputable def ec73359_12287_1_410 :
    Nat :=
  Nat.add ec73359_12287_1_341 ec73359_12287_1_281

@[reducible] noncomputable def ec73359_12287_1_412 :
    Nat :=
  Nat.add ec73359_12287_1_321 ec73359_12287_1_323

@[reducible] noncomputable def ec73359_12287_1_413 :
    Nat :=
  ec73359_12287_1_13 ec73359_12287_1_409

@[reducible] noncomputable def ec73359_12287_1_414 :
    Nat :=
  Nat.add ec73359_12287_1_294 ec73359_12287_1_341

@[reducible] noncomputable def ec73359_12287_1_415 :
    Nat :=
  ec73359_12287_1_1 ec73359_12287_1_412

@[reducible] noncomputable def ec73359_12287_1_416 :
    Nat :=
  Nat.add ec73359_12287_1_289 ec73359_12287_1_364

@[reducible] noncomputable def ec73359_12287_1_417 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_33) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) ec73359_12287_1_33 (ec73359_12287_1_166 q p) (ec73359_12287_1_399 q p)

@[reducible] noncomputable def ec73359_12287_1_418 :
    Nat :=
  Nat.add ec73359_12287_1_305 ec73359_12287_1_359

@[reducible] noncomputable def ec73359_12287_1_419 :
    Nat :=
  Nat.add ec73359_12287_1_332 ec73359_12287_1_336

@[reducible] noncomputable def ec73359_12287_1_420 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 140799)) ec73359_12287_1_416

@[reducible] noncomputable def ec73359_12287_1_421 :
    Nat :=
  Nat.add ec73359_12287_1_316 ec73359_12287_1_359

@[reducible] noncomputable def ec73359_12287_1_422 :
    Nat :=
  ec73359_12287_1_13 ec73359_12287_1_418

@[reducible] noncomputable def ec73359_12287_1_423 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_65 (ec73359_12287_1_235 q p) (ec73359_12287_1_394 q p)

@[reducible] noncomputable def ec73359_12287_1_424 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec73359_12287_1_343 q p) (ec73359_12287_1_322 q p)

@[reducible] noncomputable def ec73359_12287_1_425 :
    Nat :=
  Nat.add ec73359_12287_1_344 ec73359_12287_1_334

@[reducible] noncomputable def ec73359_12287_1_426 :
    Nat :=
  ec73359_12287_1_9 ec73359_12287_1_421

@[reducible] noncomputable def ec73359_12287_1_427 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_424 q p)

@[reducible] noncomputable def ec73359_12287_1_428 :
    Nat :=
  ec73359_12287_1_9 ec73359_12287_1_425

@[reducible] noncomputable def ec73359_12287_1_429 :
    Nat :=
  Nat.add ec73359_12287_1_298 ec73359_12287_1_388

@[reducible] noncomputable def ec73359_12287_1_430 :
    Nat :=
  Nat.add ec73359_12287_1_351 ec73359_12287_1_345

@[reducible] noncomputable def ec73359_12287_1_431 :
    Nat :=
  Nat.add ec73359_12287_1_317 ec73359_12287_1_384

@[reducible] noncomputable def ec73359_12287_1_432 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1349)) ec73359_12287_1_429

@[reducible] noncomputable def ec73359_12287_1_433 :
    Nat :=
  Nat.add ec73359_12287_1_354 ec73359_12287_1_346

@[reducible] noncomputable def ec73359_12287_1_435 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_115) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) ec73359_12287_1_115 ec73359_12287_1_234 (ec73359_12287_1_397 q p)

@[reducible] noncomputable def ec73359_12287_1_436 :
    Nat :=
  ec73359_12287_1_1 ec73359_12287_1_433

@[reducible] noncomputable def ec73359_12287_1_437 :
    Nat :=
  Nat.add ec73359_12287_1_359 ec73359_12287_1_348

@[reducible] noncomputable def ec73359_12287_1_439 :
    Nat :=
  ec73359_12287_1_1 ec73359_12287_1_437

@[reducible] noncomputable def ec73359_12287_1_440 :
    Nat :=
  Nat.add ec73359_12287_1_353 ec73359_12287_1_365

@[reducible] noncomputable def ec73359_12287_1_441 :
    Nat :=
  ec73359_12287_1_1 ec73359_12287_1_440

@[reducible] noncomputable def ec73359_12287_1_443 :
    Nat :=
  Nat.add ec73359_12287_1_291 ec73359_12287_1_404

@[reducible] noncomputable def ec73359_12287_1_444 :
    Nat :=
  Nat.add ec73359_12287_1_368 ec73359_12287_1_367

@[reducible] noncomputable def ec73359_12287_1_446 :
    Nat :=
  Nat.add ec73359_12287_1_324 ec73359_12287_1_401

@[reducible] noncomputable def ec73359_12287_1_447 :
    Nat :=
  Nat.add ec73359_12287_1_369 ec73359_12287_1_382

@[reducible] noncomputable def ec73359_12287_1_448 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_124) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) ec73359_12287_1_124 ec73359_12287_1_22 (ec73359_12287_1_435 q p)

@[reducible] noncomputable def ec73359_12287_1_449 :
    Nat :=
  ec73359_12287_1_1 ec73359_12287_1_446

@[reducible] noncomputable def ec73359_12287_1_450 :
    Nat :=
  Nat.add ec73359_12287_1_389 ec73359_12287_1_370

@[reducible] noncomputable def ec73359_12287_1_451 :
    Nat :=
  Nat.add ec73359_12287_1_362 ec73359_12287_1_392

@[reducible] noncomputable def ec73359_12287_1_452 :
    Nat :=
  Nat.add ec73359_12287_1_374 ec73359_12287_1_391

@[reducible] noncomputable def ec73359_12287_1_453 :
    Nat :=
  ec73359_12287_1_13 ec73359_12287_1_450

@[reducible] noncomputable def ec73359_12287_1_454 :
    Nat :=
  ec73359_12287_1_1 ec73359_12287_1_451

@[reducible] noncomputable def ec73359_12287_1_455 :
    Nat :=
  Nat.add ec73359_12287_1_387 ec73359_12287_1_383

@[reducible] noncomputable def ec73359_12287_1_456 :
    Nat :=
  Nat.add ec73359_12287_1_279 ec73359_12287_1_414

@[reducible] noncomputable def ec73359_12287_1_457 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_69) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) ec73359_12287_1_69 (ec73359_12287_1_219 q p) (ec73359_12287_1_417 q p)

@[reducible] noncomputable def ec73359_12287_1_458 :
    Nat :=
  ec73359_12287_1_9 ec73359_12287_1_455

@[reducible] noncomputable def ec73359_12287_1_459 :
    Nat :=
  ec73359_12287_1_1 ec73359_12287_1_456

@[reducible] noncomputable def ec73359_12287_1_460 :
    Nat :=
  Nat.add ec73359_12287_1_390 ec73359_12287_1_395

@[reducible] noncomputable def ec73359_12287_1_461 :
    Nat :=
  ec73359_12287_1_1 ec73359_12287_1_460

@[reducible] noncomputable def ec73359_12287_1_462 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_92) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_92 ec73359_12287_1_234 (ec73359_12287_1_423 q p)

@[reducible] noncomputable def ec73359_12287_1_464 :
    Nat :=
  Nat.add ec73359_12287_1_419 ec73359_12287_1_311

@[reducible] noncomputable def ec73359_12287_1_465 :
    Nat :=
  ec73359_12287_1_9 ec73359_12287_1_464

@[reducible] noncomputable def ec73359_12287_1_467 :
    Nat :=
  Nat.add ec73359_12287_1_381 ec73359_12287_1_410

@[reducible] noncomputable def ec73359_12287_1_468 :
    Nat :=
  Nat.add ec73359_12287_1_430 ec73359_12287_1_319

@[reducible] noncomputable def ec73359_12287_1_469 :
    Nat :=
  Nat.add ec73359_12287_1_325 ec73359_12287_1_431

@[reducible] noncomputable def ec73359_12287_1_470 :
    Nat :=
  ec73359_12287_1_1 ec73359_12287_1_468

@[reducible] noncomputable def ec73359_12287_1_471 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25599)) ec73359_12287_1_467

@[reducible] noncomputable def ec73359_12287_1_472 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_126) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) ec73359_12287_1_126 (ec73359_12287_1_174 q p) (ec73359_12287_1_448 q p)

@[reducible] noncomputable def ec73359_12287_1_474 :
    Nat :=
  Nat.add ec73359_12287_1_444 ec73359_12287_1_328

@[reducible] noncomputable def ec73359_12287_1_475 :
    Nat :=
  Nat.add ec73359_12287_1_297 ec73359_12287_1_452

@[reducible] noncomputable def ec73359_12287_1_476 :
    Nat :=
  ec73359_12287_1_1 ec73359_12287_1_475

@[reducible] noncomputable def ec73359_12287_1_477 :
    Nat :=
  ec73359_12287_1_13 ec73359_12287_1_474

@[reducible] noncomputable def ec73359_12287_1_478 :
    Nat :=
  Nat.add ec73359_12287_1_447 ec73359_12287_1_337

@[reducible] noncomputable def ec73359_12287_1_479 :
    Nat :=
  ec73359_12287_1_9 ec73359_12287_1_478

@[reducible] noncomputable def ec73359_12287_1_481 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_106) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_106 (ec73359_12287_1_269 q) (ec73359_12287_1_462 q p)

@[reducible] noncomputable def ec73359_12287_1_482 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_140) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) ec73359_12287_1_140 (ec73359_12287_1_156 q p) (ec73359_12287_1_472 q p)

@[reducible] noncomputable def ec73359_12287_1_484 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_153) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) ec73359_12287_1_153 ec73359_12287_1_20 (ec73359_12287_1_482 q p)

@[reducible] noncomputable def ec73359_12287_1_486 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_117 (ec73359_12287_1_232 q p) (ec73359_12287_1_481 q p)

@[reducible] noncomputable def ec73359_12287_1_487 :
    Nat :=
  Nat.add ec73359_12287_1_426 ec73359_12287_1_443

@[reducible] noncomputable def ec73359_12287_1_490 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 430276) ec73359_12287_1_162 (ec73359_12287_1_484 q p)

@[reducible] noncomputable def ec73359_12287_1_500 :
    Nat :=
  Nat.add ec73359_12287_1_436 ec73359_12287_1_441

@[reducible] noncomputable def ec73359_12287_1_501 :
    Nat :=
  Nat.add ec73359_12287_1_403 ec73359_12287_1_469

@[reducible] noncomputable def ec73359_12287_1_502 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_85) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) ec73359_12287_1_85 (ec73359_12287_1_424 q p) (ec73359_12287_1_457 q p)

@[reducible] noncomputable def ec73359_12287_1_503 :
    Nat :=
  Nat.add ec73359_12287_1_470 ec73359_12287_1_415

@[reducible] noncomputable def ec73359_12287_1_504 :
    Nat :=
  Nat.add ec73359_12287_1_439 ec73359_12287_1_461

@[reducible] noncomputable def ec73359_12287_1_505 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_107) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) ec73359_12287_1_107 (ec73359_12287_1_50 q p) (ec73359_12287_1_502 q p)

@[reducible] noncomputable def ec73359_12287_1_506 :
    Nat :=
  Nat.add ec73359_12287_1_453 ec73359_12287_1_458

@[reducible] noncomputable def ec73359_12287_1_507 :
    Nat :=
  Nat.add ec73359_12287_1_413 ec73359_12287_1_477

@[reducible] noncomputable def ec73359_12287_1_509 :
    Nat :=
  Nat.add ec73359_12287_1_422 ec73359_12287_1_476

@[reducible] noncomputable def ec73359_12287_1_510 :
    Nat :=
  Nat.add ec73359_12287_1_449 ec73359_12287_1_471

@[reducible] noncomputable def ec73359_12287_1_511 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_116) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) ec73359_12287_1_116 (ec73359_12287_1_343 q p) (ec73359_12287_1_505 q p)

@[reducible] noncomputable def ec73359_12287_1_512 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_123) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_123 (ec73359_12287_1_427 q p) (ec73359_12287_1_486 q p)

@[reducible] noncomputable def ec73359_12287_1_513 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_128 ec73359_12287_1_20 (ec73359_12287_1_512 q p)

@[reducible] noncomputable def ec73359_12287_1_514 :
    Nat :=
  Nat.add ec73359_12287_1_428 ec73359_12287_1_504

@[reducible] noncomputable def ec73359_12287_1_515 :
    Nat :=
  Nat.add ec73359_12287_1_420 ec73359_12287_1_506

@[reducible] noncomputable def ec73359_12287_1_517 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 980) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_125) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 980) ec73359_12287_1_125 (ec73359_12287_1_322 q p) (ec73359_12287_1_511 q p)

@[reducible] noncomputable def ec73359_12287_1_518 :
    Nat :=
  Nat.add ec73359_12287_1_432 ec73359_12287_1_509

@[reducible] noncomputable def ec73359_12287_1_519 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_131) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_131 (ec73359_12287_1_161 q) (ec73359_12287_1_513 q p)

@[reducible] noncomputable def ec73359_12287_1_521 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 980) ec73359_12287_1_127 (ec73359_12287_1_517 q p)

@[reducible] noncomputable def ec73359_12287_1_531 :
    Nat :=
  Nat.add ec73359_12287_1_454 ec73359_12287_1_507

@[reducible] noncomputable def ec73359_12287_1_532 :
    Nat :=
  Nat.add ec73359_12287_1_465 ec73359_12287_1_503

@[reducible] noncomputable def ec73359_12287_1_533 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_152) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_152 ec73359_12287_1_24 (ec73359_12287_1_519 q p)

@[reducible] noncomputable def ec73359_12287_1_534 :
    Nat :=
  Nat.add ec73359_12287_1_479 ec73359_12287_1_500

@[reducible] noncomputable def ec73359_12287_1_535 :
    Nat :=
  Nat.add ec73359_12287_1_459 ec73359_12287_1_510

@[reducible] noncomputable def ec73359_12287_1_536 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_164) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_164 (ec73359_12287_1_49 q) (ec73359_12287_1_533 q p)

@[reducible] noncomputable def ec73359_12287_1_537 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_182) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_182 ec73359_12287_1_16 (ec73359_12287_1_536 q p)

@[reducible] noncomputable def ec73359_12287_1_538 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_187) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_187 (ec73359_12287_1_73 q p) (ec73359_12287_1_537 q p)

@[reducible] noncomputable def ec73359_12287_1_539 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_192) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_192 ec73359_12287_1_17 (ec73359_12287_1_538 q p)

@[reducible] noncomputable def ec73359_12287_1_540 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_201) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_201 (ec73359_12287_1_29 q p) (ec73359_12287_1_539 q p)

@[reducible] noncomputable def ec73359_12287_1_541 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_213) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_213 ec73359_12287_1_21 (ec73359_12287_1_540 q p)

@[reducible] noncomputable def ec73359_12287_1_542 :
    Nat :=
  Nat.add ec73359_12287_1_487 ec73359_12287_1_514

@[reducible] noncomputable def ec73359_12287_1_543 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_218) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_218 ec73359_12287_1_23 (ec73359_12287_1_541 q p)

@[reducible] noncomputable def ec73359_12287_1_544 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_227) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_227 (ec73359_12287_1_75 q) (ec73359_12287_1_543 q p)

@[reducible] noncomputable def ec73359_12287_1_545 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_238) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_238 ec73359_12287_1_19 (ec73359_12287_1_544 q p)

@[reducible] noncomputable def ec73359_12287_1_547 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_243) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_243 ec73359_12287_1_22 (ec73359_12287_1_545 q p)

@[reducible] noncomputable def ec73359_12287_1_548 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_251) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_251 (ec73359_12287_1_174 q p) (ec73359_12287_1_547 q p)

@[reducible] noncomputable def ec73359_12287_1_549 :
    Nat :=
  Nat.add ec73359_12287_1_515 ec73359_12287_1_518

@[reducible] noncomputable def ec73359_12287_1_550 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_260) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) ec73359_12287_1_260 (ec73359_12287_1_156 q p) (ec73359_12287_1_548 q p)

@[reducible] noncomputable def ec73359_12287_1_551 :
    Nat :=
  Nat.add ec73359_12287_1_531 ec73359_12287_1_534

@[reducible] noncomputable def ec73359_12287_1_552 :
    Nat :=
  Nat.add ec73359_12287_1_532 ec73359_12287_1_535

@[reducible] noncomputable def ec73359_12287_1_554 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15484204) ec73359_12287_1_266 (ec73359_12287_1_550 q p)

@[reducible] noncomputable def ec73359_12287_1_582 :
    Nat :=
  Nat.add ec73359_12287_1_542 ec73359_12287_1_551

@[reducible] noncomputable def ec73359_12287_1_584 :
    Nat :=
  Nat.add ec73359_12287_1_549 ec73359_12287_1_552

@[reducible] noncomputable def ec73359_12287_1_871 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_50 q p

@[reducible] noncomputable def ec73359_12287_1_873 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_219 q p

@[reducible] noncomputable def ec73359_12287_1_875 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12287_1_424 q p

@[reducible] noncomputable def ec73359_12445_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_1 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_6 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec73359_12445_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_15 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec73359_12445_1_0

@[reducible] noncomputable def ec73359_12445_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_2

@[reducible] noncomputable def ec73359_12445_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_18

@[reducible] noncomputable def ec73359_12445_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec73359_12445_1_3

@[reducible] noncomputable def ec73359_12445_1_41 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_6 q p)

@[reducible] noncomputable def ec73359_12445_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_21 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12445_1_16

@[reducible] noncomputable def ec73359_12445_1_49 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec73359_12445_1_0 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec73359_12445_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec73359_12445_1_0

@[reducible] noncomputable def ec73359_12445_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_13

@[reducible] noncomputable def ec73359_12445_1_51 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_12445_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12445_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec73359_12445_1_16

@[reducible] noncomputable def ec73359_12445_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_9

@[reducible] noncomputable def ec73359_12445_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec73359_12445_1_7

@[reducible] noncomputable def ec73359_12445_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec73359_12445_1_12

@[reducible] noncomputable def ec73359_12445_1_60 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_41 q p)

@[reducible] noncomputable def ec73359_12445_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_44

@[reducible] noncomputable def ec73359_12445_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_54

@[reducible] noncomputable def ec73359_12445_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_38

@[reducible] noncomputable def ec73359_12445_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_54

@[reducible] noncomputable def ec73359_12445_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_33

@[reducible] noncomputable def ec73359_12445_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_44

@[reducible] noncomputable def ec73359_12445_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_38

@[reducible] noncomputable def ec73359_12445_1_70 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_14 (ec73359_12445_1_6 q p)

@[reducible] noncomputable def ec73359_12445_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_53

@[reducible] noncomputable def ec73359_12445_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_53

@[reducible] noncomputable def ec73359_12445_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_33

@[reducible] noncomputable def ec73359_12445_1_75 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec73359_12445_1_41 q p)

@[reducible] noncomputable def ec73359_12445_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec73359_12445_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec73359_12445_1_33

@[reducible] noncomputable def ec73359_12445_1_78 :
    Nat :=
  ec73359_12445_1_69 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_79 :
    Nat :=
  ec73359_12445_1_67 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_36

@[reducible] noncomputable def ec73359_12445_1_83 :
    Nat :=
  ec73359_12445_1_71 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_50

@[reducible] noncomputable def ec73359_12445_1_86 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_12445_1_44 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12445_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec73359_12445_1_44

@[reducible] noncomputable def ec73359_12445_1_88 :
    Nat :=
  ec73359_12445_1_66 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12445_1_44

@[reducible] noncomputable def ec73359_12445_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_35

@[reducible] noncomputable def ec73359_12445_1_91 :
    Nat :=
  ec73359_12445_1_74 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_92 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45) (ec73359_12445_1_41 q p)

@[reducible] noncomputable def ec73359_12445_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_52

@[reducible] noncomputable def ec73359_12445_1_95 :
    Nat :=
  ec73359_12445_1_61 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_96 :
    Nat :=
  ec73359_12445_1_62 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_98 :
    Nat :=
  ec73359_12445_1_65 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_99 :
    Nat :=
  ec73359_12445_1_64 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_100 :
    Nat :=
  ec73359_12445_1_73 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_89

@[reducible] noncomputable def ec73359_12445_1_106 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_70 q p)

@[reducible] noncomputable def ec73359_12445_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_89

@[reducible] noncomputable def ec73359_12445_1_113 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_79

@[reducible] noncomputable def ec73359_12445_1_114 :
    Nat :=
  ec73359_12445_1_109 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_115 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec73359_12445_1_28 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec73359_12445_1_117 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12445_1_95

@[reducible] noncomputable def ec73359_12445_1_118 :
    Nat :=
  ec73359_12445_1_67 ec73359_12445_1_16

@[reducible] noncomputable def ec73359_12445_1_119 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_12445_1_83

@[reducible] noncomputable def ec73359_12445_1_120 :
    Nat :=
  ec73359_12445_1_74 ec73359_12445_1_0

@[reducible] noncomputable def ec73359_12445_1_121 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_100

@[reducible] noncomputable def ec73359_12445_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_82

@[reducible] noncomputable def ec73359_12445_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_85

@[reducible] noncomputable def ec73359_12445_1_125 :
    Nat :=
  ec73359_12445_1_73 ec73359_12445_1_7

@[reducible] noncomputable def ec73359_12445_1_127 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_78

@[reducible] noncomputable def ec73359_12445_1_128 :
    Nat :=
  ec73359_12445_1_62 ec73359_12445_1_12

@[reducible] noncomputable def ec73359_12445_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_90

@[reducible] noncomputable def ec73359_12445_1_130 :
    Nat :=
  ec73359_12445_1_69 ec73359_12445_1_3

@[reducible] noncomputable def ec73359_12445_1_131 :
    Nat :=
  ec73359_12445_1_105 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_132 :
    Nat :=
  ec73359_12445_1_66 ec73359_12445_1_0

@[reducible] noncomputable def ec73359_12445_1_133 :
    Nat :=
  Nat.mul (nat_lit 10000) ec73359_12445_1_98

@[reducible] noncomputable def ec73359_12445_1_134 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_96

@[reducible] noncomputable def ec73359_12445_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_12445_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12445_1_89

@[reducible] noncomputable def ec73359_12445_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_94

@[reducible] noncomputable def ec73359_12445_1_137 :
    Nat :=
  Nat.mul (nat_lit 69) ec73359_12445_1_99

@[reducible] noncomputable def ec73359_12445_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 895423771068))

@[reducible] noncomputable def ec73359_12445_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_129

@[reducible] noncomputable def ec73359_12445_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 800068))

@[reducible] noncomputable def ec73359_12445_1_144 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 134581148))

@[reducible] noncomputable def ec73359_12445_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec73359_12445_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec73359_12445_1_15 ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec73359_12445_1_148 :
    Nat :=
  ec73359_12445_1_109 ec73359_12445_1_16

@[reducible] noncomputable def ec73359_12445_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec73359_12445_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec73359_12445_1_150 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_12445_1_130

@[reducible] noncomputable def ec73359_12445_1_151 :
    Nat :=
  ec73359_12445_1_105 ec73359_12445_1_16

@[reducible] noncomputable def ec73359_12445_1_152 :
    Nat :=
  Nat.mul (nat_lit 16) ec73359_12445_1_120

@[reducible] noncomputable def ec73359_12445_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_123

@[reducible] noncomputable def ec73359_12445_1_154 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_132

@[reducible] noncomputable def ec73359_12445_1_155 :
    Nat :=
  Nat.add ec73359_12445_1_131 (nat_lit 0)

@[reducible] noncomputable def ec73359_12445_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_136

@[reducible] noncomputable def ec73359_12445_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_122

@[reducible] noncomputable def ec73359_12445_1_158 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec73359_12445_1_127

@[reducible] noncomputable def ec73359_12445_1_161 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec73359_12445_1_134

@[reducible] noncomputable def ec73359_12445_1_162 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec73359_12445_1_113

@[reducible] noncomputable def ec73359_12445_1_163 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec73359_12445_1_121

@[reducible] noncomputable def ec73359_12445_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_153

@[reducible] noncomputable def ec73359_12445_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_156

@[reducible] noncomputable def ec73359_12445_1_168 :
    Nat :=
  ec73359_12445_1_109 ec73359_12445_1_44

@[reducible] noncomputable def ec73359_12445_1_169 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_142

@[reducible] noncomputable def ec73359_12445_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_157

@[reducible] noncomputable def ec73359_12445_1_171 :
    Nat :=
  ec73359_12445_1_105 ec73359_12445_1_44

@[reducible] noncomputable def ec73359_12445_1_172 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_151

@[reducible] noncomputable def ec73359_12445_1_176 :
    Nat :=
  ec73359_12445_1_24 ec73359_12445_1_154

@[reducible] noncomputable def ec73359_12445_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_169

@[reducible] noncomputable def ec73359_12445_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_165

@[reducible] noncomputable def ec73359_12445_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_166

@[reducible] noncomputable def ec73359_12445_1_182 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_171

@[reducible] noncomputable def ec73359_12445_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_170

@[reducible] noncomputable def ec73359_12445_1_184 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_160 (ec73359_12445_1_6 q p)

@[reducible] noncomputable def ec73359_12445_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_180

@[reducible] noncomputable def ec73359_12445_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_181

@[reducible] noncomputable def ec73359_12445_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_179

@[reducible] noncomputable def ec73359_12445_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_183

@[reducible] noncomputable def ec73359_12445_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_187

@[reducible] noncomputable def ec73359_12445_1_190 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_187

@[reducible] noncomputable def ec73359_12445_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_188

@[reducible] noncomputable def ec73359_12445_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_186

@[reducible] noncomputable def ec73359_12445_1_194 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec73359_12445_1_196 :
    Nat :=
  Nat.add ec73359_12445_1_117 ec73359_12445_1_118

@[reducible] noncomputable def ec73359_12445_1_197 :
    Nat :=
  Nat.add ec73359_12445_1_133 ec73359_12445_1_128

@[reducible] noncomputable def ec73359_12445_1_198 :
    Nat :=
  Nat.add ec73359_12445_1_152 ec73359_12445_1_88

@[reducible] noncomputable def ec73359_12445_1_199 :
    Nat :=
  Nat.add ec73359_12445_1_119 ec73359_12445_1_125

@[reducible] noncomputable def ec73359_12445_1_200 :
    Nat :=
  ec73359_12445_1_189 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_201 :
    Nat :=
  ec73359_12445_1_190 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_185

@[reducible] noncomputable def ec73359_12445_1_205 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_184 q p ec73359_12445_1_43

@[reducible] noncomputable def ec73359_12445_1_207 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_184 q p ec73359_12445_1_45

@[reducible] noncomputable def ec73359_12445_1_208 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_184 q p ec73359_12445_1_55

@[reducible] noncomputable def ec73359_12445_1_209 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_184 q p ec73359_12445_1_46

@[reducible] noncomputable def ec73359_12445_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_192

@[reducible] noncomputable def ec73359_12445_1_211 :
    Nat :=
  Nat.add ec73359_12445_1_137 ec73359_12445_1_150

@[reducible] noncomputable def ec73359_12445_1_212 :
    Nat :=
  ec73359_12445_1_190 ec73359_12445_1_2

@[reducible] noncomputable def ec73359_12445_1_213 :
    Nat :=
  ec73359_12445_1_189 ec73359_12445_1_2

@[reducible] noncomputable def ec73359_12445_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_203

@[reducible] noncomputable def ec73359_12445_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_191

@[reducible] noncomputable def ec73359_12445_1_216 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_12445_1_194

@[reducible] noncomputable def ec73359_12445_1_217 :
    Nat :=
  Nat.add ec73359_12445_1_114 ec73359_12445_1_148

@[reducible] noncomputable def ec73359_12445_1_218 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_209 q p)

@[reducible] noncomputable def ec73359_12445_1_221 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_205 q p)

@[reducible] noncomputable def ec73359_12445_1_223 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_207 q p)

@[reducible] noncomputable def ec73359_12445_1_225 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_208 q p)

@[reducible] noncomputable def ec73359_12445_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_210

@[reducible] noncomputable def ec73359_12445_1_229 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12445_1_216

@[reducible] noncomputable def ec73359_12445_1_230 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_218 q p)

@[reducible] noncomputable def ec73359_12445_1_231 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec73359_12445_1_216

@[reducible] noncomputable def ec73359_12445_1_232 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_221 q p)

@[reducible] noncomputable def ec73359_12445_1_233 :
    Nat :=
  ec73359_12445_1_189 ec73359_12445_1_35

@[reducible] noncomputable def ec73359_12445_1_234 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_12445_1_216

@[reducible] noncomputable def ec73359_12445_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_214

@[reducible] noncomputable def ec73359_12445_1_236 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_14 (ec73359_12445_1_208 q p)

@[reducible] noncomputable def ec73359_12445_1_237 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_14 (ec73359_12445_1_207 q p)

@[reducible] noncomputable def ec73359_12445_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_215

@[reducible] noncomputable def ec73359_12445_1_239 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_14 (ec73359_12445_1_205 q p)

@[reducible] noncomputable def ec73359_12445_1_240 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec73359_12445_1_216

@[reducible] noncomputable def ec73359_12445_1_241 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_14 (ec73359_12445_1_209 q p)

@[reducible] noncomputable def ec73359_12445_1_242 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec73359_12445_1_216

@[reducible] noncomputable def ec73359_12445_1_243 :
    Nat :=
  ec73359_12445_1_190 ec73359_12445_1_35

@[reducible] noncomputable def ec73359_12445_1_244 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_241 q p)

@[reducible] noncomputable def ec73359_12445_1_245 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec73359_12445_1_236 q p)

@[reducible] noncomputable def ec73359_12445_1_246 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_237 q p)

@[reducible] noncomputable def ec73359_12445_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_228

@[reducible] noncomputable def ec73359_12445_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_238

@[reducible] noncomputable def ec73359_12445_1_249 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec73359_12445_1_237 q p)

@[reducible] noncomputable def ec73359_12445_1_250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_235

@[reducible] noncomputable def ec73359_12445_1_251 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_236 q p)

@[reducible] noncomputable def ec73359_12445_1_252 :
    Nat :=
  ec73359_12445_1_189 ec73359_12445_1_90

@[reducible] noncomputable def ec73359_12445_1_253 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_239 q p)

@[reducible] noncomputable def ec73359_12445_1_254 :
    Nat :=
  ec73359_12445_1_190 ec73359_12445_1_90

@[reducible] noncomputable def ec73359_12445_1_255 :
    Nat :=
  Nat.add ec73359_12445_1_148 ec73359_12445_1_168

@[reducible] noncomputable def ec73359_12445_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_247

@[reducible] noncomputable def ec73359_12445_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_248

@[reducible] noncomputable def ec73359_12445_1_259 :
    Nat :=
  ec73359_12445_1_189 ec73359_12445_1_129

@[reducible] noncomputable def ec73359_12445_1_260 :
    Nat :=
  ec73359_12445_1_190 ec73359_12445_1_129

@[reducible] noncomputable def ec73359_12445_1_261 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec73359_12445_1_244 q p)

@[reducible] noncomputable def ec73359_12445_1_262 :
    Nat :=
  Nat.mul (nat_lit 16) ec73359_12445_1_254

@[reducible] noncomputable def ec73359_12445_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_250

@[reducible] noncomputable def ec73359_12445_1_264 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_263

@[reducible] noncomputable def ec73359_12445_1_265 :
    Nat :=
  ec73359_12445_1_189 ec73359_12445_1_142

@[reducible] noncomputable def ec73359_12445_1_266 :
    Nat :=
  ec73359_12445_1_190 ec73359_12445_1_142

@[reducible] noncomputable def ec73359_12445_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_258

@[reducible] noncomputable def ec73359_12445_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_257

@[reducible] noncomputable def ec73359_12445_1_271 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_81 (ec73359_12445_1_241 q p)

@[reducible] noncomputable def ec73359_12445_1_273 :
    Nat :=
  Nat.mul (nat_lit 256) ec73359_12445_1_266

@[reducible] noncomputable def ec73359_12445_1_274 :
    Nat :=
  Nat.mul (nat_lit 16) ec73359_12445_1_265

@[reducible] noncomputable def ec73359_12445_1_275 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_265

@[reducible] noncomputable def ec73359_12445_1_276 :
    Nat :=
  ec73359_12445_1_189 ec73359_12445_1_169

@[reducible] noncomputable def ec73359_12445_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_267

@[reducible] noncomputable def ec73359_12445_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_268

@[reducible] noncomputable def ec73359_12445_1_279 :
    Nat :=
  ec73359_12445_1_190 ec73359_12445_1_169

@[reducible] noncomputable def ec73359_12445_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_264

@[reducible] noncomputable def ec73359_12445_1_282 :
    Nat :=
  ec73359_12445_1_190 ec73359_12445_1_179

@[reducible] noncomputable def ec73359_12445_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_278

@[reducible] noncomputable def ec73359_12445_1_284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_277

@[reducible] noncomputable def ec73359_12445_1_285 :
    Nat :=
  ec73359_12445_1_189 ec73359_12445_1_179

@[reducible] noncomputable def ec73359_12445_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_280

@[reducible] noncomputable def ec73359_12445_1_287 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12445_1_276

@[reducible] noncomputable def ec73359_12445_1_289 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec73359_12445_1_275

@[reducible] noncomputable def ec73359_12445_1_290 :
    Nat :=
  Nat.add ec73359_12445_1_176 ec73359_12445_1_198

@[reducible] noncomputable def ec73359_12445_1_292 :
    Nat :=
  Nat.add ec73359_12445_1_255 ec73359_12445_1_131

@[reducible] noncomputable def ec73359_12445_1_293 :
    Nat :=
  Nat.add ec73359_12445_1_217 ec73359_12445_1_171

@[reducible] noncomputable def ec73359_12445_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_284

@[reducible] noncomputable def ec73359_12445_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_283

@[reducible] noncomputable def ec73359_12445_1_296 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_81 (ec73359_12445_1_70 q p) ec73359_12445_1_220

@[reducible] noncomputable def ec73359_12445_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_286

@[reducible] noncomputable def ec73359_12445_1_298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12445_1_16) :=
  ec73359_12445_1_51 ec73359_12445_1_194 ec73359_12445_1_146

@[reducible] noncomputable def ec73359_12445_1_299 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_167 q (ec73359_12445_1_237 q p)

@[reducible] noncomputable def ec73359_12445_1_300 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_81 (ec73359_12445_1_239 q p) ec73359_12445_1_58

@[reducible] noncomputable def ec73359_12445_1_302 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_297

@[reducible] noncomputable def ec73359_12445_1_303 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_297

@[reducible] noncomputable def ec73359_12445_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_294

@[reducible] noncomputable def ec73359_12445_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec73359_12445_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec73359_12445_1_3 ec73359_12445_1_216 ec73359_12445_1_149

@[reducible] noncomputable def ec73359_12445_1_306 :
    Nat :=
  ec73359_12445_1_302 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_307 :
    Nat :=
  ec73359_12445_1_303 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_295

@[reducible] noncomputable def ec73359_12445_1_309 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_9) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_9 (ec73359_12445_1_218 q p) ec73359_12445_1_141

@[reducible] noncomputable def ec73359_12445_1_310 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_13 (ec73359_12445_1_225 q p) ec73359_12445_1_143

@[reducible] noncomputable def ec73359_12445_1_311 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec73359_12445_1_299 q p)

@[reducible] noncomputable def ec73359_12445_1_313 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_18) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_18 (ec73359_12445_1_218 q p) ec73359_12445_1_144

@[reducible] noncomputable def ec73359_12445_1_314 :
    Nat :=
  Nat.mul (nat_lit 69) ec73359_12445_1_306

@[reducible] noncomputable def ec73359_12445_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_304

@[reducible] noncomputable def ec73359_12445_1_316 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_13

@[reducible] noncomputable def ec73359_12445_1_317 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_13

@[reducible] noncomputable def ec73359_12445_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_308

@[reducible] noncomputable def ec73359_12445_1_319 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_307

@[reducible] noncomputable def ec73359_12445_1_320 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_160 (ec73359_12445_1_241 q p) ec73359_12445_1_47

@[reducible] noncomputable def ec73359_12445_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_315

@[reducible] noncomputable def ec73359_12445_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_318

@[reducible] noncomputable def ec73359_12445_1_323 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_50

@[reducible] noncomputable def ec73359_12445_1_324 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_50

@[reducible] noncomputable def ec73359_12445_1_325 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_321

@[reducible] noncomputable def ec73359_12445_1_327 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_81 (ec73359_12445_1_296 q p)

@[reducible] noncomputable def ec73359_12445_1_330 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec73359_12445_1_320 q p)

@[reducible] noncomputable def ec73359_12445_1_331 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_320 q p)

@[reducible] noncomputable def ec73359_12445_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_12445_1_44 ec73359_12445_1_298

@[reducible] noncomputable def ec73359_12445_1_333 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 27116)) ec73359_12445_1_319

@[reducible] noncomputable def ec73359_12445_1_334 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_321

@[reducible] noncomputable def ec73359_12445_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_322

@[reducible] noncomputable def ec73359_12445_1_336 :
    Nat :=
  ec73359_12445_1_325 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_337 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_85

@[reducible] noncomputable def ec73359_12445_1_338 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_85

@[reducible] noncomputable def ec73359_12445_1_339 :
    Nat :=
  ec73359_12445_1_334 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_341 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec73359_12445_1_7) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec73359_12445_1_7 (ec73359_12445_1_272 q) (ec73359_12445_1_115 q)

@[reducible] noncomputable def ec73359_12445_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec73359_12445_1_38 ec73359_12445_1_305

@[reducible] noncomputable def ec73359_12445_1_345 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_123

@[reducible] noncomputable def ec73359_12445_1_346 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_12445_1_338

@[reducible] noncomputable def ec73359_12445_1_347 :
    Nat :=
  Nat.mul (nat_lit 594) ec73359_12445_1_337

@[reducible] noncomputable def ec73359_12445_1_348 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_336

@[reducible] noncomputable def ec73359_12445_1_349 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_123

@[reducible] noncomputable def ec73359_12445_1_350 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12445_1_338

@[reducible] noncomputable def ec73359_12445_1_351 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_18

@[reducible] noncomputable def ec73359_12445_1_352 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_18

@[reducible] noncomputable def ec73359_12445_1_353 :
    Nat :=
  Nat.mul (nat_lit 69) ec73359_12445_1_339

@[reducible] noncomputable def ec73359_12445_1_354 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_335

@[reducible] noncomputable def ec73359_12445_1_355 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12445_1_354

@[reducible] noncomputable def ec73359_12445_1_356 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12445_1_354

@[reducible] noncomputable def ec73359_12445_1_357 :
    Nat :=
  ec73359_12445_1_355 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_358 :
    Nat :=
  Nat.add ec73359_12445_1_213 ec73359_12445_1_252

@[reducible] noncomputable def ec73359_12445_1_359 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_153

@[reducible] noncomputable def ec73359_12445_1_360 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_36

@[reducible] noncomputable def ec73359_12445_1_361 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_36

@[reducible] noncomputable def ec73359_12445_1_362 :
    Nat :=
  ec73359_12445_1_356 (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_363 :
    Nat :=
  Nat.add ec73359_12445_1_262 ec73359_12445_1_200

@[reducible] noncomputable def ec73359_12445_1_364 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_153

@[reducible] noncomputable def ec73359_12445_1_365 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_124 ec73359_12445_1_204 (ec73359_12445_1_207 q p)

@[reducible] noncomputable def ec73359_12445_1_369 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8943986)) ec73359_12445_1_348

@[reducible] noncomputable def ec73359_12445_1_370 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12445_1_362

@[reducible] noncomputable def ec73359_12445_1_371 :
    Nat :=
  Nat.mul (nat_lit 69) ec73359_12445_1_357

@[reducible] noncomputable def ec73359_12445_1_372 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_9

@[reducible] noncomputable def ec73359_12445_1_373 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_256 (ec73359_12445_1_237 q p)

@[reducible] noncomputable def ec73359_12445_1_374 :
    Nat :=
  Nat.mul (nat_lit 1) ec73359_12445_1_361

@[reducible] noncomputable def ec73359_12445_1_375 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_251 q p) ec73359_12445_1_229

@[reducible] noncomputable def ec73359_12445_1_376 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec73359_12445_1_362

@[reducible] noncomputable def ec73359_12445_1_377 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_82

@[reducible] noncomputable def ec73359_12445_1_378 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_12445_1_361

@[reducible] noncomputable def ec73359_12445_1_379 :
    Nat :=
  Nat.mul (nat_lit 60) ec73359_12445_1_364

@[reducible] noncomputable def ec73359_12445_1_380 :
    Nat :=
  Nat.mul (nat_lit 110) ec73359_12445_1_359

@[reducible] noncomputable def ec73359_12445_1_381 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_165

@[reducible] noncomputable def ec73359_12445_1_382 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_9

@[reducible] noncomputable def ec73359_12445_1_383 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_165

@[reducible] noncomputable def ec73359_12445_1_384 :
    Nat :=
  Nat.mul (nat_lit 594) ec73359_12445_1_360

@[reducible] noncomputable def ec73359_12445_1_385 :
    Nat :=
  Nat.mul (nat_lit 45) ec73359_12445_1_364

@[reducible] noncomputable def ec73359_12445_1_386 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_82

@[reducible] noncomputable def ec73359_12445_1_387 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec73359_12445_1_373 q p)

@[reducible] noncomputable def ec73359_12445_1_389 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec73359_12445_1_53 (ec73359_12445_1_341 q)

@[reducible] noncomputable def ec73359_12445_1_390 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_122

@[reducible] noncomputable def ec73359_12445_1_391 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_180

@[reducible] noncomputable def ec73359_12445_1_393 :
    Nat :=
  Nat.add ec73359_12445_1_273 ec73359_12445_1_200

@[reducible] noncomputable def ec73359_12445_1_394 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_52

@[reducible] noncomputable def ec73359_12445_1_395 :
    Nat :=
  Nat.add ec73359_12445_1_182 ec73359_12445_1_292

@[reducible] noncomputable def ec73359_12445_1_397 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_180

@[reducible] noncomputable def ec73359_12445_1_398 :
    Nat :=
  Nat.add ec73359_12445_1_233 ec73359_12445_1_259

@[reducible] noncomputable def ec73359_12445_1_399 :
    Nat :=
  Nat.mul (nat_lit 5000) ec73359_12445_1_377

@[reducible] noncomputable def ec73359_12445_1_400 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_244 q p) (ec73359_12445_1_253 q p)

@[reducible] noncomputable def ec73359_12445_1_401 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_52

@[reducible] noncomputable def ec73359_12445_1_402 :
    Nat :=
  Nat.mul (nat_lit 60) ec73359_12445_1_386

@[reducible] noncomputable def ec73359_12445_1_403 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_122

@[reducible] noncomputable def ec73359_12445_1_404 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_373 q p)

@[reducible] noncomputable def ec73359_12445_1_405 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 44785438066)) ec73359_12445_1_370

@[reducible] noncomputable def ec73359_12445_1_406 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec73359_12445_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec73359_12445_1_12 ec73359_12445_1_301 ec73359_12445_1_145

@[reducible] noncomputable def ec73359_12445_1_407 :
    Nat :=
  Nat.mul (nat_lit 8) ec73359_12445_1_394

@[reducible] noncomputable def ec73359_12445_1_408 :
    Nat :=
  Nat.mul (nat_lit 594) ec73359_12445_1_401

@[reducible] noncomputable def ec73359_12445_1_409 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_185

@[reducible] noncomputable def ec73359_12445_1_410 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_167 q (ec73359_12445_1_320 q p)

@[reducible] noncomputable def ec73359_12445_1_411 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_271 q p (ec73359_12445_1_239 q p)

@[reducible] noncomputable def ec73359_12445_1_412 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_157

@[reducible] noncomputable def ec73359_12445_1_413 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_94

@[reducible] noncomputable def ec73359_12445_1_414 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_157

@[reducible] noncomputable def ec73359_12445_1_415 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_185

@[reducible] noncomputable def ec73359_12445_1_416 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_94

@[reducible] noncomputable def ec73359_12445_1_417 :
    Nat :=
  Nat.add ec73359_12445_1_201 ec73359_12445_1_287

@[reducible] noncomputable def ec73359_12445_1_418 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_12445_1_394

@[reducible] noncomputable def ec73359_12445_1_419 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_15 (ec73359_12445_1_373 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec73359_12445_1_420 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec73359_12445_1_393

@[reducible] noncomputable def ec73359_12445_1_421 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (ec73359_12445_1_373 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec73359_12445_1_422 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1 (ec73359_12445_1_373 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68))

@[reducible] noncomputable def ec73359_12445_1_423 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_410 q p)

@[reducible] noncomputable def ec73359_12445_1_424 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_411 q p)

@[reducible] noncomputable def ec73359_12445_1_425 :
    Nat :=
  Nat.mul (nat_lit 256) ec73359_12445_1_409

@[reducible] noncomputable def ec73359_12445_1_426 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_170

@[reducible] noncomputable def ec73359_12445_1_427 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_136

@[reducible] noncomputable def ec73359_12445_1_428 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_170

@[reducible] noncomputable def ec73359_12445_1_429 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec73359_12445_1_410 q p)

@[reducible] noncomputable def ec73359_12445_1_430 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_136

@[reducible] noncomputable def ec73359_12445_1_431 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec73359_12445_1_410 q p)

@[reducible] noncomputable def ec73359_12445_1_432 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_203

@[reducible] noncomputable def ec73359_12445_1_433 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_203

@[reducible] noncomputable def ec73359_12445_1_434 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12445_1_415

@[reducible] noncomputable def ec73359_12445_1_435 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec73359_12445_1_417

@[reducible] noncomputable def ec73359_12445_1_436 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12445_1_426

@[reducible] noncomputable def ec73359_12445_1_437 :
    Nat :=
  Nat.mul (nat_lit 45) ec73359_12445_1_427

@[reducible] noncomputable def ec73359_12445_1_438 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_156

@[reducible] noncomputable def ec73359_12445_1_439 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_214

@[reducible] noncomputable def ec73359_12445_1_440 :
    Nat :=
  Nat.mul (nat_lit 60) ec73359_12445_1_430

@[reducible] noncomputable def ec73359_12445_1_441 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_183

@[reducible] noncomputable def ec73359_12445_1_442 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_156

@[reducible] noncomputable def ec73359_12445_1_443 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12445_1_432

@[reducible] noncomputable def ec73359_12445_1_444 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_214

@[reducible] noncomputable def ec73359_12445_1_445 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_183

@[reducible] noncomputable def ec73359_12445_1_447 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_166

@[reducible] noncomputable def ec73359_12445_1_448 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_235

@[reducible] noncomputable def ec73359_12445_1_449 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_188

@[reducible] noncomputable def ec73359_12445_1_452 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_235

@[reducible] noncomputable def ec73359_12445_1_453 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_166

@[reducible] noncomputable def ec73359_12445_1_454 :
    Nat :=
  Nat.add ec73359_12445_1_260 ec73359_12445_1_274

@[reducible] noncomputable def ec73359_12445_1_455 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_188

@[reducible] noncomputable def ec73359_12445_1_456 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12445_1_441

@[reducible] noncomputable def ec73359_12445_1_458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_12445_1_54 ec73359_12445_1_406

@[reducible] noncomputable def ec73359_12445_1_459 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec73359_12445_1_21 (ec73359_12445_1_421 q p)

@[reducible] noncomputable def ec73359_12445_1_460 :
    Nat :=
  Nat.mul (nat_lit 256) ec73359_12445_1_445

@[reducible] noncomputable def ec73359_12445_1_461 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_81 (ec73359_12445_1_411 q p)

@[reducible] noncomputable def ec73359_12445_1_464 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_191

@[reducible] noncomputable def ec73359_12445_1_465 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_250

@[reducible] noncomputable def ec73359_12445_1_466 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_181

@[reducible] noncomputable def ec73359_12445_1_467 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_181

@[reducible] noncomputable def ec73359_12445_1_468 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_191

@[reducible] noncomputable def ec73359_12445_1_469 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_167 q (ec73359_12445_1_373 q p)

@[reducible] noncomputable def ec73359_12445_1_470 :
    Nat :=
  ec73359_12445_1_23 ec73359_12445_1_454

@[reducible] noncomputable def ec73359_12445_1_472 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_186

@[reducible] noncomputable def ec73359_12445_1_473 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_186

@[reducible] noncomputable def ec73359_12445_1_474 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_215

@[reducible] noncomputable def ec73359_12445_1_475 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_215

@[reducible] noncomputable def ec73359_12445_1_476 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_263

@[reducible] noncomputable def ec73359_12445_1_477 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_263

@[reducible] noncomputable def ec73359_12445_1_478 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_469 q p)

@[reducible] noncomputable def ec73359_12445_1_479 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_424 q p) (ec73359_12445_1_106 q p)

@[reducible] noncomputable def ec73359_12445_1_480 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_192

@[reducible] noncomputable def ec73359_12445_1_481 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_238

@[reducible] noncomputable def ec73359_12445_1_482 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_264

@[reducible] noncomputable def ec73359_12445_1_483 :
    Nat :=
  Nat.add ec73359_12445_1_279 ec73359_12445_1_285

@[reducible] noncomputable def ec73359_12445_1_484 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_238

@[reducible] noncomputable def ec73359_12445_1_485 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_192

@[reducible] noncomputable def ec73359_12445_1_486 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_264

@[reducible] noncomputable def ec73359_12445_1_488 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_256 (ec73359_12445_1_320 q p)

@[reducible] noncomputable def ec73359_12445_1_489 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_52 ec73359_12445_1_216 (ec73359_12445_1_309 q p)

@[reducible] noncomputable def ec73359_12445_1_490 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_36 ec73359_12445_1_216 (ec73359_12445_1_313 q p)

@[reducible] noncomputable def ec73359_12445_1_491 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_461 q p (ec73359_12445_1_70 q p)

@[reducible] noncomputable def ec73359_12445_1_492 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_271 q p (ec73359_12445_1_300 q p)

@[reducible] noncomputable def ec73359_12445_1_493 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_210

@[reducible] noncomputable def ec73359_12445_1_494 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_280

@[reducible] noncomputable def ec73359_12445_1_496 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12445_1_480

@[reducible] noncomputable def ec73359_12445_1_497 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_248

@[reducible] noncomputable def ec73359_12445_1_498 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_210

@[reducible] noncomputable def ec73359_12445_1_499 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12445_1_484

@[reducible] noncomputable def ec73359_12445_1_500 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1 (ec73359_12445_1_469 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68))

@[reducible] noncomputable def ec73359_12445_1_501 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_280

@[reducible] noncomputable def ec73359_12445_1_502 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Prop :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec73359_12445_1_491 q p)

@[reducible] noncomputable def ec73359_12445_1_503 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12445_1_480

@[reducible] noncomputable def ec73359_12445_1_504 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_248

@[reducible] noncomputable def ec73359_12445_1_505 :
    Nat :=
  Nat.mul (nat_lit 256) ec73359_12445_1_485

@[reducible] noncomputable def ec73359_12445_1_506 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_50 (ec73359_12445_1_218 q p) (ec73359_12445_1_310 q p)

@[reducible] noncomputable def ec73359_12445_1_507 :
    Nat :=
  ec73359_12445_1_24 ec73359_12445_1_483

@[reducible] noncomputable def ec73359_12445_1_508 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_491 q p)

@[reducible] noncomputable def ec73359_12445_1_509 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_488 q p)

@[reducible] noncomputable def ec73359_12445_1_510 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_258

@[reducible] noncomputable def ec73359_12445_1_511 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_228

@[reducible] noncomputable def ec73359_12445_1_512 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_228

@[reducible] noncomputable def ec73359_12445_1_513 :
    Nat :=
  ec73359_12445_1_303 ec73359_12445_1_286

@[reducible] noncomputable def ec73359_12445_1_514 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12445_1_498

@[reducible] noncomputable def ec73359_12445_1_515 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12445_1_498

@[reducible] noncomputable def ec73359_12445_1_516 :
    Nat :=
  ec73359_12445_1_302 ec73359_12445_1_286

@[reducible] noncomputable def ec73359_12445_1_517 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_258

@[reducible] noncomputable def ec73359_12445_1_519 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_267

@[reducible] noncomputable def ec73359_12445_1_520 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) (nat_lit 1) (ec73359_12445_1_491 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3664))

@[reducible] noncomputable def ec73359_12445_1_521 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_247

@[reducible] noncomputable def ec73359_12445_1_522 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_267

@[reducible] noncomputable def ec73359_12445_1_523 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_247

@[reducible] noncomputable def ec73359_12445_1_524 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_1 (ec73359_12445_1_488 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68))

@[reducible] noncomputable def ec73359_12445_1_525 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_277

@[reducible] noncomputable def ec73359_12445_1_526 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_257

@[reducible] noncomputable def ec73359_12445_1_527 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_277

@[reducible] noncomputable def ec73359_12445_1_528 :
    Nat :=
  Nat.add ec73359_12445_1_212 ec73359_12445_1_398

@[reducible] noncomputable def ec73359_12445_1_529 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_257

@[reducible] noncomputable def ec73359_12445_1_530 :
    Nat → Nat :=
  Nat.add ec73359_12445_1_526

@[reducible] noncomputable def ec73359_12445_1_531 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_268

@[reducible] noncomputable def ec73359_12445_1_532 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_284

@[reducible] noncomputable def ec73359_12445_1_533 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12445_1_529

@[reducible] noncomputable def ec73359_12445_1_534 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_284

@[reducible] noncomputable def ec73359_12445_1_535 :
    Nat :=
  ec73359_12445_1_23 ec73359_12445_1_528

@[reducible] noncomputable def ec73359_12445_1_536 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_294

@[reducible] noncomputable def ec73359_12445_1_537 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_278

@[reducible] noncomputable def ec73359_12445_1_538 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_294

@[reducible] noncomputable def ec73359_12445_1_539 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_278

@[reducible] noncomputable def ec73359_12445_1_540 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_283

@[reducible] noncomputable def ec73359_12445_1_541 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_283

@[reducible] noncomputable def ec73359_12445_1_542 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_423 q p) ec73359_12445_1_231

@[reducible] noncomputable def ec73359_12445_1_543 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_304

@[reducible] noncomputable def ec73359_12445_1_544 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_167 q (ec73359_12445_1_488 q p)

@[reducible] noncomputable def ec73359_12445_1_545 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_304

@[reducible] noncomputable def ec73359_12445_1_546 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_82 (ec73359_12445_1_41 q p) (ec73359_12445_1_490 q p)

@[reducible] noncomputable def ec73359_12445_1_548 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_295

@[reducible] noncomputable def ec73359_12445_1_549 :
    Nat :=
  Nat.add ec73359_12445_1_282 ec73359_12445_1_358

@[reducible] noncomputable def ec73359_12445_1_550 :
    Nat :=
  ec73359_12445_1_334 ec73359_12445_1_315

@[reducible] noncomputable def ec73359_12445_1_551 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_295

@[reducible] noncomputable def ec73359_12445_1_552 :
    Nat :=
  ec73359_12445_1_325 ec73359_12445_1_315

@[reducible] noncomputable def ec73359_12445_1_553 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec73359_12445_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_49 (ec73359_12445_1_237 q p) (ec73359_12445_1_422 q p)

@[reducible] noncomputable def ec73359_12445_1_554 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_308

@[reducible] noncomputable def ec73359_12445_1_555 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_308

@[reducible] noncomputable def ec73359_12445_1_556 :
    Nat :=
  ec73359_12445_1_24 ec73359_12445_1_549

@[reducible] noncomputable def ec73359_12445_1_557 :
    Nat :=
  Nat.add ec73359_12445_1_314 ec73359_12445_1_346

@[reducible] noncomputable def ec73359_12445_1_558 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_318

@[reducible] noncomputable def ec73359_12445_1_559 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_318

@[reducible] noncomputable def ec73359_12445_1_560 :
    Nat :=
  Nat.mul (nat_lit 65536) ec73359_12445_1_559

@[reducible] noncomputable def ec73359_12445_1_561 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_322

@[reducible] noncomputable def ec73359_12445_1_562 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_322

@[reducible] noncomputable def ec73359_12445_1_563 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 392)) ec73359_12445_1_557

@[reducible] noncomputable def ec73359_12445_1_564 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_76 (ec73359_12445_1_553 q p)

@[reducible] noncomputable def ec73359_12445_1_566 :
    Nat :=
  ec73359_12445_1_355 ec73359_12445_1_335

@[reducible] noncomputable def ec73359_12445_1_569 :
    Nat :=
  ec73359_12445_1_356 ec73359_12445_1_335

@[reducible] noncomputable def ec73359_12445_1_570 :
    Nat :=
  Nat.add ec73359_12445_1_380 ec73359_12445_1_316

@[reducible] noncomputable def ec73359_12445_1_571 :
    Nat :=
  Nat.add ec73359_12445_1_324 ec73359_12445_1_379

@[reducible] noncomputable def ec73359_12445_1_572 :
    Nat :=
  ec73359_12445_1_11 ec73359_12445_1_570

@[reducible] noncomputable def ec73359_12445_1_573 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_461 q p (ec73359_12445_1_124 (ec73359_12445_1_70 q p) ec73359_12445_1_202)

@[reducible] noncomputable def ec73359_12445_1_574 :
    Nat :=
  ec73359_12445_1_11 ec73359_12445_1_571

@[reducible] noncomputable def ec73359_12445_1_575 :
    Nat :=
  Nat.add ec73359_12445_1_353 ec73359_12445_1_378

@[reducible] noncomputable def ec73359_12445_1_576 :
    Nat :=
  Nat.add ec73359_12445_1_345 ec73359_12445_1_385

@[reducible] noncomputable def ec73359_12445_1_577 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_122) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_122 ec73359_12445_1_30 (ec73359_12445_1_546 q p)

@[reducible] noncomputable def ec73359_12445_1_578 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec73359_12445_1_573 q p)

@[reducible] noncomputable def ec73359_12445_1_579 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_94) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_94 (ec73359_12445_1_221 q p) (ec73359_12445_1_489 q p)

@[reducible] noncomputable def ec73359_12445_1_580 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_85) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_85 ec73359_12445_1_216 (ec73359_12445_1_506 q p)

@[reducible] noncomputable def ec73359_12445_1_581 :
    Nat :=
  Nat.add ec73359_12445_1_352 ec73359_12445_1_402

@[reducible] noncomputable def ec73359_12445_1_582 :
    Nat :=
  Nat.add ec73359_12445_1_470 ec73359_12445_1_289

@[reducible] noncomputable def ec73359_12445_1_583 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 129622)) ec73359_12445_1_575

@[reducible] noncomputable def ec73359_12445_1_584 :
    Nat :=
  ec73359_12445_1_11 ec73359_12445_1_576

@[reducible] noncomputable def ec73359_12445_1_585 :
    Nat :=
  Nat.add ec73359_12445_1_337 ec73359_12445_1_433

@[reducible] noncomputable def ec73359_12445_1_586 :
    Nat :=
  ec73359_12445_1_17 ec73359_12445_1_581

@[reducible] noncomputable def ec73359_12445_1_587 :
    Nat :=
  Nat.add ec73359_12445_1_347 ec73359_12445_1_425

@[reducible] noncomputable def ec73359_12445_1_588 :
    Nat :=
  Nat.add ec73359_12445_1_323 ec73359_12445_1_448

@[reducible] noncomputable def ec73359_12445_1_589 :
    Nat :=
  Nat.add ec73359_12445_1_420 ec73359_12445_1_363

@[reducible] noncomputable def ec73359_12445_1_590 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec73359_12445_1_585

@[reducible] noncomputable def ec73359_12445_1_591 :
    Nat :=
  Nat.add ec73359_12445_1_371 ec73359_12445_1_418

@[reducible] noncomputable def ec73359_12445_1_592 :
    Nat :=
  Nat.add ec73359_12445_1_360 ec73359_12445_1_428

@[reducible] noncomputable def ec73359_12445_1_593 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec73359_12445_1_587

@[reducible] noncomputable def ec73359_12445_1_594 :
    Nat :=
  ec73359_12445_1_11 ec73359_12445_1_588

@[reducible] noncomputable def ec73359_12445_1_595 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3903999)) ec73359_12445_1_592

@[reducible] noncomputable def ec73359_12445_1_596 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 746323542)) ec73359_12445_1_591

@[reducible] noncomputable def ec73359_12445_1_597 :
    Nat :=
  Nat.add ec73359_12445_1_440 ec73359_12445_1_382

@[reducible] noncomputable def ec73359_12445_1_598 :
    Nat :=
  Nat.add ec73359_12445_1_434 ec73359_12445_1_397

@[reducible] noncomputable def ec73359_12445_1_599 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec73359_12445_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_49 (ec73359_12445_1_299 q p) (ec73359_12445_1_500 q p)

@[reducible] noncomputable def ec73359_12445_1_600 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_327 q p (ec73359_12445_1_492 q p)

@[reducible] noncomputable def ec73359_12445_1_601 :
    Nat :=
  Nat.add ec73359_12445_1_384 ec73359_12445_1_460

@[reducible] noncomputable def ec73359_12445_1_602 :
    Nat :=
  Nat.add ec73359_12445_1_443 ec73359_12445_1_391

@[reducible] noncomputable def ec73359_12445_1_603 :
    Nat :=
  Nat.add ec73359_12445_1_349 ec73359_12445_1_477

@[reducible] noncomputable def ec73359_12445_1_604 :
    Nat :=
  Nat.add ec73359_12445_1_516 ec73359_12445_1_317

@[reducible] noncomputable def ec73359_12445_1_605 :
    Nat :=
  ec73359_12445_1_4 ec73359_12445_1_598

@[reducible] noncomputable def ec73359_12445_1_606 :
    Nat :=
  ec73359_12445_1_10 ec73359_12445_1_597

@[reducible] noncomputable def ec73359_12445_1_607 :
    Nat :=
  Nat.add ec73359_12445_1_436 ec73359_12445_1_412

@[reducible] noncomputable def ec73359_12445_1_608 :
    Nat :=
  Nat.add ec73359_12445_1_351 ec73359_12445_1_481

@[reducible] noncomputable def ec73359_12445_1_609 :
    Nat :=
  Nat.add ec73359_12445_1_413 ec73359_12445_1_437

@[reducible] noncomputable def ec73359_12445_1_610 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_157) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_157 ec73359_12445_1_29 (ec73359_12445_1_577 q p)

@[reducible] noncomputable def ec73359_12445_1_611 :
    Nat :=
  ec73359_12445_1_11 ec73359_12445_1_603

@[reducible] noncomputable def ec73359_12445_1_612 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15249)) ec73359_12445_1_601

@[reducible] noncomputable def ec73359_12445_1_613 :
    Nat :=
  ec73359_12445_1_11 ec73359_12445_1_604

@[reducible] noncomputable def ec73359_12445_1_614 :
    Nat :=
  Nat.add ec73359_12445_1_364 ec73359_12445_1_486

@[reducible] noncomputable def ec73359_12445_1_615 :
    Nat :=
  Nat.add ec73359_12445_1_399 ec73359_12445_1_464

@[reducible] noncomputable def ec73359_12445_1_616 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_136) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_136 (ec73359_12445_1_41 q p) (ec73359_12445_1_579 q p)

@[reducible] noncomputable def ec73359_12445_1_617 :
    Nat :=
  Nat.add ec73359_12445_1_456 ec73359_12445_1_414

@[reducible] noncomputable def ec73359_12445_1_618 :
    Nat :=
  ec73359_12445_1_10 ec73359_12445_1_609

@[reducible] noncomputable def ec73359_12445_1_619 :
    Nat :=
  ec73359_12445_1_17 ec73359_12445_1_608

@[reducible] noncomputable def ec73359_12445_1_623 :
    Nat :=
  Nat.add ec73359_12445_1_501 ec73359_12445_1_364

@[reducible] noncomputable def ec73359_12445_1_625 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_76 (ec73359_12445_1_599 q p)

@[reducible] noncomputable def ec73359_12445_1_626 :
    Nat :=
  ec73359_12445_1_20 ec73359_12445_1_617

@[reducible] noncomputable def ec73359_12445_1_627 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_373 q p) (ec73359_12445_1_488 q p)

@[reducible] noncomputable def ec73359_12445_1_628 :
    Nat :=
  ec73359_12445_1_11 ec73359_12445_1_614

@[reducible] noncomputable def ec73359_12445_1_629 :
    Nat :=
  ec73359_12445_1_22 ec73359_12445_1_615

@[reducible] noncomputable def ec73359_12445_1_630 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec73359_12445_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_49 (ec73359_12445_1_320 q p) (ec73359_12445_1_524 q p)

@[reducible] noncomputable def ec73359_12445_1_631 :
    Nat :=
  Nat.add ec73359_12445_1_381 ec73359_12445_1_494

@[reducible] noncomputable def ec73359_12445_1_632 :
    Nat :=
  Nat.add ec73359_12445_1_504 ec73359_12445_1_374

@[reducible] noncomputable def ec73359_12445_1_634 :
    Nat :=
  ec73359_12445_1_4 ec73359_12445_1_623

@[reducible] noncomputable def ec73359_12445_1_635 :
    Nat :=
  Nat.add ec73359_12445_1_401 ec73359_12445_1_493

@[reducible] noncomputable def ec73359_12445_1_636 :
    Nat :=
  ec73359_12445_1_4 ec73359_12445_1_631

@[reducible] noncomputable def ec73359_12445_1_637 :
    Nat :=
  Nat.add ec73359_12445_1_408 ec73359_12445_1_505

@[reducible] noncomputable def ec73359_12445_1_638 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_93 (ec73359_12445_1_365 q p) (ec73359_12445_1_488 q p)

@[reducible] noncomputable def ec73359_12445_1_639 :
    Nat :=
  Nat.add ec73359_12445_1_455 ec73359_12445_1_468

@[reducible] noncomputable def ec73359_12445_1_640 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 23488089599)) ec73359_12445_1_635

@[reducible] noncomputable def ec73359_12445_1_643 :
    Nat :=
  ec73359_12445_1_530 ec73359_12445_1_372

@[reducible] noncomputable def ec73359_12445_1_645 :
    Nat :=
  Nat.add ec73359_12445_1_452 ec73359_12445_1_476

@[reducible] noncomputable def ec73359_12445_1_647 :
    Nat :=
  Nat.add ec73359_12445_1_439 ec73359_12445_1_482

@[reducible] noncomputable def ec73359_12445_1_648 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_638 q p)

@[reducible] noncomputable def ec73359_12445_1_649 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_76 (ec73359_12445_1_630 q p)

@[reducible] noncomputable def ec73359_12445_1_652 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 91750349)) ec73359_12445_1_637

@[reducible] noncomputable def ec73359_12445_1_654 :
    Nat :=
  ec73359_12445_1_22 ec73359_12445_1_639

@[reducible] noncomputable def ec73359_12445_1_655 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12445_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_51 (ec73359_12445_1_488 q p) (ec73359_12445_1_419 q p)

@[reducible] noncomputable def ec73359_12445_1_656 :
    Nat :=
  ec73359_12445_1_10 ec73359_12445_1_643

@[reducible] noncomputable def ec73359_12445_1_657 :
    Nat :=
  Nat.add ec73359_12445_1_496 ec73359_12445_1_467

@[reducible] noncomputable def ec73359_12445_1_658 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_123) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_123 (ec73359_12445_1_221 q p) (ec73359_12445_1_580 q p)

@[reducible] noncomputable def ec73359_12445_1_659 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_156) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_156 ec73359_12445_1_30 (ec73359_12445_1_616 q p)

@[reducible] noncomputable def ec73359_12445_1_660 :
    Nat :=
  Nat.add ec73359_12445_1_503 ec73359_12445_1_473

@[reducible] noncomputable def ec73359_12445_1_661 :
    Nat :=
  Nat.add ec73359_12445_1_514 ec73359_12445_1_466

@[reducible] noncomputable def ec73359_12445_1_662 :
    Nat :=
  Nat.add ec73359_12445_1_499 ec73359_12445_1_475

@[reducible] noncomputable def ec73359_12445_1_663 :
    Nat :=
  Nat.add ec73359_12445_1_550 ec73359_12445_1_386

@[reducible] noncomputable def ec73359_12445_1_664 :
    Nat :=
  Nat.add ec73359_12445_1_551 ec73359_12445_1_376

@[reducible] noncomputable def ec73359_12445_1_665 :
    Nat :=
  Nat.add ec73359_12445_1_416 ec73359_12445_1_539

@[reducible] noncomputable def ec73359_12445_1_666 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_170) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_170 ec73359_12445_1_25 (ec73359_12445_1_610 q p)

@[reducible] noncomputable def ec73359_12445_1_667 :
    Nat :=
  ec73359_12445_1_8 ec73359_12445_1_657

@[reducible] noncomputable def ec73359_12445_1_668 :
    Nat :=
  Nat.add ec73359_12445_1_435 ec73359_12445_1_535

@[reducible] noncomputable def ec73359_12445_1_669 :
    Nat :=
  Nat.add ec73359_12445_1_403 ec73359_12445_1_552

@[reducible] noncomputable def ec73359_12445_1_670 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_81 (ec73359_12445_1_48 q) (ec73359_12445_1_638 q p)

@[reducible] noncomputable def ec73359_12445_1_671 :
    Nat :=
  Nat.add ec73359_12445_1_515 ec73359_12445_1_472

@[reducible] noncomputable def ec73359_12445_1_672 :
    Nat :=
  ec73359_12445_1_10 ec73359_12445_1_665

@[reducible] noncomputable def ec73359_12445_1_673 :
    Nat :=
  ec73359_12445_1_20 ec73359_12445_1_663

@[reducible] noncomputable def ec73359_12445_1_674 :
    Nat :=
  ec73359_12445_1_22 ec73359_12445_1_662

@[reducible] noncomputable def ec73359_12445_1_675 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_81 (ec73359_12445_1_638 q p) ec73359_12445_1_58

@[reducible] noncomputable def ec73359_12445_1_676 :
    Nat :=
  ec73359_12445_1_19 ec73359_12445_1_660

@[reducible] noncomputable def ec73359_12445_1_677 :
    Nat :=
  Nat.add ec73359_12445_1_427 ec73359_12445_1_540

@[reducible] noncomputable def ec73359_12445_1_678 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_670 q p)

@[reducible] noncomputable def ec73359_12445_1_680 :
    Nat :=
  ec73359_12445_1_20 ec73359_12445_1_669

@[reducible] noncomputable def ec73359_12445_1_681 :
    Nat :=
  Nat.add ec73359_12445_1_449 ec73359_12445_1_536

@[reducible] noncomputable def ec73359_12445_1_682 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_15 (ec73359_12445_1_670 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec73359_12445_1_683 :
    Nat :=
  ec73359_12445_1_10 ec73359_12445_1_677

@[reducible] noncomputable def ec73359_12445_1_684 :
    Nat :=
  Nat.add ec73359_12445_1_474 ec73359_12445_1_538

@[reducible] noncomputable def ec73359_12445_1_685 :
    Nat :=
  Nat.add ec73359_12445_1_548 ec73359_12445_1_447

@[reducible] noncomputable def ec73359_12445_1_686 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_469 q p) (ec73359_12445_1_544 q p)

@[reducible] noncomputable def ec73359_12445_1_687 :
    Nat :=
  Nat.add ec73359_12445_1_561 ec73359_12445_1_427

@[reducible] noncomputable def ec73359_12445_1_689 :
    Nat :=
  Nat.add ec73359_12445_1_442 ec73359_12445_1_562

@[reducible] noncomputable def ec73359_12445_1_690 :
    Nat :=
  Nat.add ec73359_12445_1_566 ec73359_12445_1_427

@[reducible] noncomputable def ec73359_12445_1_691 :
    Nat :=
  Nat.add ec73359_12445_1_532 ec73359_12445_1_510

@[reducible] noncomputable def ec73359_12445_1_692 :
    Nat :=
  ec73359_12445_1_8 ec73359_12445_1_687

@[reducible] noncomputable def ec73359_12445_1_693 :
    Nat :=
  Nat.add ec73359_12445_1_523 ec73359_12445_1_533

@[reducible] noncomputable def ec73359_12445_1_694 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_167 q (ec73359_12445_1_675 q p)

@[reducible] noncomputable def ec73359_12445_1_695 :
    Nat :=
  Nat.add ec73359_12445_1_593 ec73359_12445_1_333

@[reducible] noncomputable def ec73359_12445_1_696 :
    Nat :=
  ec73359_12445_1_8 ec73359_12445_1_689

@[reducible] noncomputable def ec73359_12445_1_697 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_153) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_153 (ec73359_12445_1_41 q p) (ec73359_12445_1_658 q p)

@[reducible] noncomputable def ec73359_12445_1_698 :
    Nat :=
  ec73359_12445_1_19 ec73359_12445_1_690

@[reducible] noncomputable def ec73359_12445_1_699 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_166) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_166 ec73359_12445_1_26 (ec73359_12445_1_659 q p)

@[reducible] noncomputable def ec73359_12445_1_700 :
    Nat :=
  Nat.add ec73359_12445_1_511 ec73359_12445_1_541

@[reducible] noncomputable def ec73359_12445_1_701 :
    Nat :=
  ec73359_12445_1_10 ec73359_12445_1_693

@[reducible] noncomputable def ec73359_12445_1_702 :
    Nat :=
  ec73359_12445_1_530 ec73359_12445_1_537

@[reducible] noncomputable def ec73359_12445_1_703 :
    Nat :=
  Nat.add ec73359_12445_1_519 ec73359_12445_1_543

@[reducible] noncomputable def ec73359_12445_1_704 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_183) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_183 ec73359_12445_1_27 (ec73359_12445_1_666 q p)

@[reducible] noncomputable def ec73359_12445_1_705 :
    Nat :=
  Nat.add ec73359_12445_1_507 ec73359_12445_1_556

@[reducible] noncomputable def ec73359_12445_1_706 :
    Nat :=
  ec73359_12445_1_22 ec73359_12445_1_703

@[reducible] noncomputable def ec73359_12445_1_707 :
    Nat :=
  Nat.add ec73359_12445_1_534 ec73359_12445_1_545

@[reducible] noncomputable def ec73359_12445_1_708 :
    Nat :=
  Nat.add ec73359_12445_1_558 ec73359_12445_1_521

@[reducible] noncomputable def ec73359_12445_1_710 :
    Nat :=
  Nat.add ec73359_12445_1_602 ec73359_12445_1_383

@[reducible] noncomputable def ec73359_12445_1_711 :
    Nat :=
  ec73359_12445_1_4 ec73359_12445_1_710

@[reducible] noncomputable def ec73359_12445_1_712 :
    Nat :=
  Nat.add ec73359_12445_1_607 ec73359_12445_1_390

@[reducible] noncomputable def ec73359_12445_1_713 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_93 (ec73359_12445_1_670 q p) (ec73359_12445_1_236 q p)

@[reducible] noncomputable def ec73359_12445_1_714 :
    Nat :=
  ec73359_12445_1_20 ec73359_12445_1_712

@[reducible] noncomputable def ec73359_12445_1_715 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_165) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_165 ec73359_12445_1_30 (ec73359_12445_1_697 q p)

@[reducible] noncomputable def ec73359_12445_1_717 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_181) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_181 ec73359_12445_1_29 (ec73359_12445_1_699 q p)

@[reducible] noncomputable def ec73359_12445_1_719 :
    Nat :=
  Nat.add ec73359_12445_1_645 ec73359_12445_1_444

@[reducible] noncomputable def ec73359_12445_1_720 :
    Nat :=
  Nat.add ec73359_12445_1_673 ec73359_12445_1_369

@[reducible] noncomputable def ec73359_12445_1_721 :
    Nat :=
  ec73359_12445_1_11 ec73359_12445_1_719

@[reducible] noncomputable def ec73359_12445_1_722 :
    Nat :=
  Nat.add ec73359_12445_1_647 ec73359_12445_1_465

@[reducible] noncomputable def ec73359_12445_1_723 :
    Nat :=
  ec73359_12445_1_11 ec73359_12445_1_722

@[reducible] noncomputable def ec73359_12445_1_724 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_180) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_180 ec73359_12445_1_29 (ec73359_12445_1_715 q p)

@[reducible] noncomputable def ec73359_12445_1_725 :
    Nat :=
  Nat.add ec73359_12445_1_661 ec73359_12445_1_438

@[reducible] noncomputable def ec73359_12445_1_726 :
    Nat :=
  Nat.add ec73359_12445_1_525 ec73359_12445_1_632

@[reducible] noncomputable def ec73359_12445_1_727 :
    Nat :=
  ec73359_12445_1_8 ec73359_12445_1_725

@[reducible] noncomputable def ec73359_12445_1_728 :
    Nat :=
  Nat.add ec73359_12445_1_671 ec73359_12445_1_453

@[reducible] noncomputable def ec73359_12445_1_729 :
    Nat :=
  Nat.add ec73359_12445_1_574 ec73359_12445_1_584

@[reducible] noncomputable def ec73359_12445_1_730 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_186) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_186 ec73359_12445_1_31 (ec73359_12445_1_717 q p)

@[reducible] noncomputable def ec73359_12445_1_731 :
    Nat :=
  ec73359_12445_1_22 ec73359_12445_1_726

@[reducible] noncomputable def ec73359_12445_1_732 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_188) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_188 (ec73359_12445_1_246 q p) (ec73359_12445_1_704 q p)

@[reducible] noncomputable def ec73359_12445_1_733 :
    Nat :=
  ec73359_12445_1_19 ec73359_12445_1_728

@[reducible] noncomputable def ec73359_12445_1_734 :
    Nat :=
  Nat.add ec73359_12445_1_582 ec73359_12445_1_589

@[reducible] noncomputable def ec73359_12445_1_735 :
    Nat :=
  Nat.add ec73359_12445_1_698 ec73359_12445_1_405

@[reducible] noncomputable def ec73359_12445_1_736 :
    Nat :=
  Nat.add ec73359_12445_1_563 ec73359_12445_1_613

@[reducible] noncomputable def ec73359_12445_1_737 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12445_1_16) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_51 (ec73359_12445_1_469 q p) (ec73359_12445_1_682 q p)

@[reducible] noncomputable def ec73359_12445_1_738 :
    Nat :=
  Nat.add ec73359_12445_1_586 ec73359_12445_1_595

@[reducible] noncomputable def ec73359_12445_1_739 :
    Nat :=
  Nat.add ec73359_12445_1_517 ec73359_12445_1_681

@[reducible] noncomputable def ec73359_12445_1_740 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) ec73359_12445_1_2 (ec73359_12445_1_670 q p) (ec73359_12445_1_520 q p)

@[reducible] noncomputable def ec73359_12445_1_741 :
    Nat :=
  Nat.add ec73359_12445_1_628 ec73359_12445_1_572

@[reducible] noncomputable def ec73359_12445_1_742 :
    Nat :=
  ec73359_12445_1_22 ec73359_12445_1_739

@[reducible] noncomputable def ec73359_12445_1_743 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_185) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_185 ec73359_12445_1_27 (ec73359_12445_1_724 q p)

@[reducible] noncomputable def ec73359_12445_1_744 :
    Nat :=
  Nat.add ec73359_12445_1_497 ec73359_12445_1_691

@[reducible] noncomputable def ec73359_12445_1_745 :
    Nat :=
  Nat.add ec73359_12445_1_684 ec73359_12445_1_522

@[reducible] noncomputable def ec73359_12445_1_746 :
    Nat :=
  Nat.add ec73359_12445_1_583 ec73359_12445_1_619

@[reducible] noncomputable def ec73359_12445_1_747 :
    Nat :=
  ec73359_12445_1_22 ec73359_12445_1_745

@[reducible] noncomputable def ec73359_12445_1_748 :
    Nat :=
  ec73359_12445_1_22 ec73359_12445_1_744

@[reducible] noncomputable def ec73359_12445_1_749 :
    Nat :=
  Nat.add ec73359_12445_1_594 ec73359_12445_1_611

@[reducible] noncomputable def ec73359_12445_1_750 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_192) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_192 ec73359_12445_1_27 (ec73359_12445_1_730 q p)

@[reducible] noncomputable def ec73359_12445_1_751 :
    Nat :=
  Nat.add ec73359_12445_1_560 ec73359_12445_1_664

@[reducible] noncomputable def ec73359_12445_1_752 :
    Nat :=
  Nat.add ec73359_12445_1_702 ec73359_12445_1_512

@[reducible] noncomputable def ec73359_12445_1_753 :
    Nat :=
  ec73359_12445_1_19 ec73359_12445_1_751

@[reducible] noncomputable def ec73359_12445_1_754 :
    Nat :=
  Nat.add ec73359_12445_1_590 ec73359_12445_1_636

@[reducible] noncomputable def ec73359_12445_1_755 :
    Nat :=
  ec73359_12445_1_10 ec73359_12445_1_752

@[reducible] noncomputable def ec73359_12445_1_756 :
    Nat :=
  Nat.add ec73359_12445_1_606 ec73359_12445_1_618

@[reducible] noncomputable def ec73359_12445_1_757 :
    Nat :=
  Nat.add ec73359_12445_1_700 ec73359_12445_1_531

@[reducible] noncomputable def ec73359_12445_1_758 :
    Nat :=
  ec73359_12445_1_10 ec73359_12445_1_757

@[reducible] noncomputable def ec73359_12445_1_759 :
    Nat :=
  Nat.add ec73359_12445_1_707 ec73359_12445_1_527

@[reducible] noncomputable def ec73359_12445_1_760 :
    Nat :=
  Nat.add ec73359_12445_1_685 ec73359_12445_1_569

@[reducible] noncomputable def ec73359_12445_1_761 :
    Nat :=
  ec73359_12445_1_22 ec73359_12445_1_759

@[reducible] noncomputable def ec73359_12445_1_762 :
    Nat :=
  ec73359_12445_1_19 ec73359_12445_1_760

@[reducible] noncomputable def ec73359_12445_1_763 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_203) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_203 ec73359_12445_1_25 (ec73359_12445_1_743 q p)

@[reducible] noncomputable def ec73359_12445_1_764 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_191) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_191 (ec73359_12445_1_223 q p) (ec73359_12445_1_732 q p)

@[reducible] noncomputable def ec73359_12445_1_765 :
    Nat :=
  Nat.add ec73359_12445_1_554 ec73359_12445_1_708

@[reducible] noncomputable def ec73359_12445_1_766 :
    Nat :=
  ec73359_12445_1_10 ec73359_12445_1_765

@[reducible] noncomputable def ec73359_12445_1_767 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_210) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_210 ec73359_12445_1_25 (ec73359_12445_1_750 q p)

@[reducible] noncomputable def ec73359_12445_1_768 :
    Nat :=
  Nat.add ec73359_12445_1_674 ec73359_12445_1_629

@[reducible] noncomputable def ec73359_12445_1_769 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12445_1_44) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_86 (ec73359_12445_1_638 q p) (ec73359_12445_1_655 q p)

@[reducible] noncomputable def ec73359_12445_1_771 :
    Nat :=
  Nat.add ec73359_12445_1_676 ec73359_12445_1_652

@[reducible] noncomputable def ec73359_12445_1_772 :
    Nat :=
  Nat.add ec73359_12445_1_656 ec73359_12445_1_672

@[reducible] noncomputable def ec73359_12445_1_774 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_135 (ec73359_12445_1_769 q p)

@[reducible] noncomputable def ec73359_12445_1_778 :
    Nat :=
  Nat.add ec73359_12445_1_711 ec73359_12445_1_605

@[reducible] noncomputable def ec73359_12445_1_779 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_35) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) ec73359_12445_1_35 (ec73359_12445_1_469 q p) (ec73359_12445_1_740 q p)

@[reducible] noncomputable def ec73359_12445_1_780 :
    Nat :=
  Nat.add ec73359_12445_1_705 ec73359_12445_1_668

@[reducible] noncomputable def ec73359_12445_1_781 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12445_1_44) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_86 (ec73359_12445_1_544 q p) (ec73359_12445_1_737 q p)

@[reducible] noncomputable def ec73359_12445_1_782 :
    Nat :=
  Nat.add ec73359_12445_1_701 ec73359_12445_1_696

@[reducible] noncomputable def ec73359_12445_1_786 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_135 (ec73359_12445_1_781 q p)

@[reducible] noncomputable def ec73359_12445_1_790 :
    Nat :=
  Nat.add ec73359_12445_1_680 ec73359_12445_1_714

@[reducible] noncomputable def ec73359_12445_1_791 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_215) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_215 (ec73359_12445_1_331 q p) (ec73359_12445_1_764 q p)

@[reducible] noncomputable def ec73359_12445_1_792 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_90) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) ec73359_12445_1_90 (ec73359_12445_1_236 q p) (ec73359_12445_1_779 q p)

@[reducible] noncomputable def ec73359_12445_1_793 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_214) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_214 (ec73359_12445_1_424 q p) (ec73359_12445_1_763 q p)

@[reducible] noncomputable def ec73359_12445_1_794 :
    Nat :=
  Nat.add ec73359_12445_1_612 ec73359_12445_1_742

@[reducible] noncomputable def ec73359_12445_1_795 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_228) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_228 (ec73359_12445_1_424 q p) (ec73359_12445_1_767 q p)

@[reducible] noncomputable def ec73359_12445_1_797 :
    Nat :=
  Nat.add ec73359_12445_1_706 ec73359_12445_1_731

@[reducible] noncomputable def ec73359_12445_1_798 :
    Nat :=
  Nat.add ec73359_12445_1_695 ec73359_12445_1_736

@[reducible] noncomputable def ec73359_12445_1_799 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_238) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_238 (ec73359_12445_1_244 q p) (ec73359_12445_1_791 q p)

@[reducible] noncomputable def ec73359_12445_1_802 :
    Nat :=
  Nat.add ec73359_12445_1_683 ec73359_12445_1_756

@[reducible] noncomputable def ec73359_12445_1_803 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_235) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_235 (ec73359_12445_1_244 q p) (ec73359_12445_1_793 q p)

@[reducible] noncomputable def ec73359_12445_1_804 :
    Nat :=
  Nat.add ec73359_12445_1_596 ec73359_12445_1_772

@[reducible] noncomputable def ec73359_12445_1_805 :
    Nat :=
  Nat.add ec73359_12445_1_721 ec73359_12445_1_723

@[reducible] noncomputable def ec73359_12445_1_806 :
    Nat :=
  Nat.add ec73359_12445_1_654 ec73359_12445_1_768

@[reducible] noncomputable def ec73359_12445_1_807 :
    Nat :=
  Nat.add ec73359_12445_1_727 ec73359_12445_1_733

@[reducible] noncomputable def ec73359_12445_1_808 :
    Nat :=
  Nat.add ec73359_12445_1_667 ec73359_12445_1_771

@[reducible] noncomputable def ec73359_12445_1_809 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_247) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_247 (ec73359_12445_1_331 q p) (ec73359_12445_1_795 q p)

@[reducible] noncomputable def ec73359_12445_1_810 :
    Nat :=
  Nat.add ec73359_12445_1_720 ec73359_12445_1_746

@[reducible] noncomputable def ec73359_12445_1_811 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_129) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) ec73359_12445_1_129 (ec73359_12445_1_544 q p) (ec73359_12445_1_792 q p)

@[reducible] noncomputable def ec73359_12445_1_812 :
    Nat :=
  Nat.add ec73359_12445_1_729 ec73359_12445_1_754

@[reducible] noncomputable def ec73359_12445_1_813 :
    Nat :=
  Nat.add ec73359_12445_1_640 ec73359_12445_1_782

@[reducible] noncomputable def ec73359_12445_1_814 :
    Nat :=
  Nat.add ec73359_12445_1_749 ec73359_12445_1_741

@[reducible] noncomputable def ec73359_12445_1_815 :
    Nat :=
  Nat.add ec73359_12445_1_748 ec73359_12445_1_747

@[reducible] noncomputable def ec73359_12445_1_816 :
    Nat :=
  Nat.add ec73359_12445_1_626 ec73359_12445_1_794

@[reducible] noncomputable def ec73359_12445_1_817 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_248) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_248 (ec73359_12445_1_478 q p) (ec73359_12445_1_799 q p)

@[reducible] noncomputable def ec73359_12445_1_818 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_257) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_257 (ec73359_12445_1_244 q p) (ec73359_12445_1_809 q p)

@[reducible] noncomputable def ec73359_12445_1_819 :
    Nat :=
  Nat.add ec73359_12445_1_753 ec73359_12445_1_762

@[reducible] noncomputable def ec73359_12445_1_820 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_250) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_250 (ec73359_12445_1_508 q p) (ec73359_12445_1_803 q p)

@[reducible] noncomputable def ec73359_12445_1_821 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_142) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) ec73359_12445_1_142 (ec73359_12445_1_410 q p) (ec73359_12445_1_811 q p)

@[reducible] noncomputable def ec73359_12445_1_822 :
    Nat :=
  Nat.add ec73359_12445_1_758 ec73359_12445_1_766

@[reducible] noncomputable def ec73359_12445_1_823 :
    Nat :=
  Nat.add ec73359_12445_1_634 ec73359_12445_1_805

@[reducible] noncomputable def ec73359_12445_1_824 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_263) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_263 (ec73359_12445_1_253 q p) (ec73359_12445_1_820 q p)

@[reducible] noncomputable def ec73359_12445_1_825 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_258) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_258 (ec73359_12445_1_404 q p) (ec73359_12445_1_817 q p)

@[reducible] noncomputable def ec73359_12445_1_826 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_268) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_268 (ec73359_12445_1_508 q p) (ec73359_12445_1_818 q p)

@[reducible] noncomputable def ec73359_12445_1_828 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_264) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_264 (ec73359_12445_1_106 q p) (ec73359_12445_1_824 q p)

@[reducible] noncomputable def ec73359_12445_1_829 :
    Nat :=
  Nat.add ec73359_12445_1_735 ec73359_12445_1_804

@[reducible] noncomputable def ec73359_12445_1_830 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_169) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) ec73359_12445_1_169 (ec73359_12445_1_573 q p) (ec73359_12445_1_821 q p)

@[reducible] noncomputable def ec73359_12445_1_831 :
    Nat :=
  Nat.add ec73359_12445_1_761 ec73359_12445_1_797

@[reducible] noncomputable def ec73359_12445_1_832 :
    Nat :=
  Nat.add ec73359_12445_1_738 ec73359_12445_1_806

@[reducible] noncomputable def ec73359_12445_1_833 :
    Nat :=
  Nat.add ec73359_12445_1_692 ec73359_12445_1_819

@[reducible] noncomputable def ec73359_12445_1_834 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_278) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_278 (ec73359_12445_1_253 q p) (ec73359_12445_1_826 q p)

@[reducible] noncomputable def ec73359_12445_1_835 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_280) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_280 ec73359_12445_1_312 (ec73359_12445_1_828 q p)

@[reducible] noncomputable def ec73359_12445_1_836 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_267) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_267 (ec73359_12445_1_509 q p) (ec73359_12445_1_825 q p)

@[reducible] noncomputable def ec73359_12445_1_837 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_283) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_283 (ec73359_12445_1_106 q p) (ec73359_12445_1_834 q p)

@[reducible] noncomputable def ec73359_12445_1_838 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 800068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 800068) ec73359_12445_1_286) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 800068) ec73359_12445_1_286 (ec73359_12445_1_251 q p) (ec73359_12445_1_835 q p)

@[reducible] noncomputable def ec73359_12445_1_839 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_295) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_295 (ec73359_12445_1_59 q) (ec73359_12445_1_837 q p)

@[reducible] noncomputable def ec73359_12445_1_840 :
    Nat :=
  Nat.add ec73359_12445_1_755 ec73359_12445_1_822

@[reducible] noncomputable def ec73359_12445_1_842 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 800068) ec73359_12445_1_297 (ec73359_12445_1_838 q p)

@[reducible] noncomputable def ec73359_12445_1_856 :
    Nat :=
  Nat.add ec73359_12445_1_790 ec73359_12445_1_816

@[reducible] noncomputable def ec73359_12445_1_857 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3664) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3664) ec73359_12445_1_179) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3664) ec73359_12445_1_179 (ec73359_12445_1_713 q p) (ec73359_12445_1_830 q p)

@[reducible] noncomputable def ec73359_12445_1_858 :
    Nat :=
  Nat.add ec73359_12445_1_778 ec73359_12445_1_823

@[reducible] noncomputable def ec73359_12445_1_860 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3664) ec73359_12445_1_187 (ec73359_12445_1_857 q p)

@[reducible] noncomputable def ec73359_12445_1_873 :
    Nat :=
  Nat.add ec73359_12445_1_798 ec73359_12445_1_814

@[reducible] noncomputable def ec73359_12445_1_874 :
    Nat :=
  Nat.add ec73359_12445_1_807 ec73359_12445_1_808

@[reducible] noncomputable def ec73359_12445_1_876 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_308) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_308 (ec73359_12445_1_423 q p) (ec73359_12445_1_839 q p)

@[reducible] noncomputable def ec73359_12445_1_877 :
    Nat :=
  Nat.add ec73359_12445_1_802 ec73359_12445_1_813

@[reducible] noncomputable def ec73359_12445_1_878 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_277) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_277 (ec73359_12445_1_678 q p) (ec73359_12445_1_836 q p)

@[reducible] noncomputable def ec73359_12445_1_879 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_318) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_318 (ec73359_12445_1_111 q) (ec73359_12445_1_876 q p)

@[reducible] noncomputable def ec73359_12445_1_880 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_284) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_284 (ec73359_12445_1_111 q) (ec73359_12445_1_878 q p)

@[reducible] noncomputable def ec73359_12445_1_881 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_294) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_294 ec73359_12445_1_32 (ec73359_12445_1_880 q p)

@[reducible] noncomputable def ec73359_12445_1_883 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_322) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_322 ec73359_12445_1_312 (ec73359_12445_1_879 q p)

@[reducible] noncomputable def ec73359_12445_1_886 :
    Nat :=
  Nat.add ec73359_12445_1_810 ec73359_12445_1_832

@[reducible] noncomputable def ec73359_12445_1_887 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 895423771068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 895423771068) ec73359_12445_1_335) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 895423771068) ec73359_12445_1_335 (ec73359_12445_1_281 q) (ec73359_12445_1_883 q p)

@[reducible] noncomputable def ec73359_12445_1_888 :
    Nat :=
  Nat.add ec73359_12445_1_815 ec73359_12445_1_831

@[reducible] noncomputable def ec73359_12445_1_889 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_304) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_304 (ec73359_12445_1_648 q p) (ec73359_12445_1_881 q p)

@[reducible] noncomputable def ec73359_12445_1_894 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 895423771068) ec73359_12445_1_354 (ec73359_12445_1_887 q p)

@[reducible] noncomputable def ec73359_12445_1_909 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 134581148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 134581148) ec73359_12445_1_315) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 134581148) ec73359_12445_1_315 ec73359_12445_1_312 (ec73359_12445_1_889 q p)

@[reducible] noncomputable def ec73359_12445_1_912 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 134581148) ec73359_12445_1_321 (ec73359_12445_1_909 q p)

@[reducible] noncomputable def ec73359_12445_1_928 :
    Nat :=
  Nat.add ec73359_12445_1_812 ec73359_12445_1_858

@[reducible] noncomputable def ec73359_12445_1_930 :
    Nat :=
  Nat.add ec73359_12445_1_833 ec73359_12445_1_840

@[reducible] noncomputable def ec73359_12445_1_931 :
    Nat :=
  Nat.add ec73359_12445_1_829 ec73359_12445_1_877

@[reducible] noncomputable def ec73359_12445_1_940 :
    Nat :=
  Nat.add ec73359_12445_1_856 ec73359_12445_1_888

@[reducible] noncomputable def ec73359_12445_1_941 :
    Nat :=
  Nat.add ec73359_12445_1_874 ec73359_12445_1_930

@[reducible] noncomputable def ec73359_12445_1_1563 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_713 q p

@[reducible] noncomputable def ec73359_12445_1_1565 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_12445_1_573 q p

def linearGain := apertureMass * Real.log q - p.B⁻¹ / 2

@[reducible] noncomputable def ec73359_13280_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_2 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_9 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec73359_13280_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec73359_13280_1_0

@[reducible] noncomputable def ec73359_13280_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_13280_1_7

@[reducible] noncomputable def ec73359_13280_1_26 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_13280_1_7 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_13280_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec73359_13280_1_7

@[reducible] noncomputable def ec73359_13280_1_27 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_9 q p)

@[reducible] noncomputable def ec73359_13280_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec73359_13280_1_3

@[reducible] noncomputable def ec73359_13280_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec73359_13280_1_5

@[reducible] noncomputable def ec73359_13280_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_11

@[reducible] noncomputable def ec73359_13280_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_30

@[reducible] noncomputable def ec73359_13280_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_22

@[reducible] noncomputable def ec73359_13280_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_23

@[reducible] noncomputable def ec73359_13280_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_23

@[reducible] noncomputable def ec73359_13280_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_28

@[reducible] noncomputable def ec73359_13280_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_28

@[reducible] noncomputable def ec73359_13280_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_30

@[reducible] noncomputable def ec73359_13280_1_42 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_6 (ec73359_13280_1_9 q p)

@[reducible] noncomputable def ec73359_13280_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_22

@[reducible] noncomputable def ec73359_13280_1_45 :
    Nat :=
  ec73359_13280_1_33 (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_47 :
    Nat :=
  ec73359_13280_1_43 (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_48 :
    Nat :=
  ec73359_13280_1_32 (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_50 :
    Nat :=
  ec73359_13280_1_38 (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_31

@[reducible] noncomputable def ec73359_13280_1_52 :
    Nat :=
  ec73359_13280_1_34 (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_54 :
    Nat :=
  ec73359_13280_1_36 (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_56 :
    Nat :=
  ec73359_13280_1_40 (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_57 :
    Nat :=
  ec73359_13280_1_41 (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73359_13280_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_13280_1_23

@[reducible] noncomputable def ec73359_13280_1_62 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_42 q p)

@[reducible] noncomputable def ec73359_13280_1_67 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_13280_1_52

@[reducible] noncomputable def ec73359_13280_1_68 :
    Nat :=
  Nat.mul (nat_lit 69) ec73359_13280_1_56

@[reducible] noncomputable def ec73359_13280_1_69 :
    Nat :=
  ec73359_13280_1_38 ec73359_13280_1_3

@[reducible] noncomputable def ec73359_13280_1_70 :
    Nat :=
  Nat.mul (nat_lit 10000) ec73359_13280_1_57

@[reducible] noncomputable def ec73359_13280_1_71 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_13280_1_45

@[reducible] noncomputable def ec73359_13280_1_72 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_13280_1_50

@[reducible] noncomputable def ec73359_13280_1_73 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) (ec73359_13280_1_15 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec73359_13280_1_74 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_13280_1_52

@[reducible] noncomputable def ec73359_13280_1_75 :
    Nat :=
  ec73359_13280_1_33 ec73359_13280_1_0

@[reducible] noncomputable def ec73359_13280_1_76 :
    Nat :=
  ec73359_13280_1_36 ec73359_13280_1_7

@[reducible] noncomputable def ec73359_13280_1_77 :
    Nat :=
  ec73359_13280_1_32 ec73359_13280_1_5

@[reducible] noncomputable def ec73359_13280_1_78 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_13280_1_54

@[reducible] noncomputable def ec73359_13280_1_79 :
    Nat :=
  ec73359_13280_1_34 ec73359_13280_1_7

@[reducible] noncomputable def ec73359_13280_1_80 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_13280_1_48

@[reducible] noncomputable def ec73359_13280_1_81 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_13280_1_47

@[reducible] noncomputable def ec73359_13280_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_51

@[reducible] noncomputable def ec73359_13280_1_84 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_13280_1_79

@[reducible] noncomputable def ec73359_13280_1_85 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3425208267196))

@[reducible] noncomputable def ec73359_13280_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec73359_13280_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_82

@[reducible] noncomputable def ec73359_13280_1_88 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_13280_1_69

@[reducible] noncomputable def ec73359_13280_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec73359_13280_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec73359_13280_1_2 ec73359_13280_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec73359_13280_1_92 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec73359_13280_1_71

@[reducible] noncomputable def ec73359_13280_1_93 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec73359_13280_1_80

@[reducible] noncomputable def ec73359_13280_1_94 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec73359_13280_1_74

@[reducible] noncomputable def ec73359_13280_1_95 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec73359_13280_1_72

@[reducible] noncomputable def ec73359_13280_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_87

@[reducible] noncomputable def ec73359_13280_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_96

@[reducible] noncomputable def ec73359_13280_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_98

@[reducible] noncomputable def ec73359_13280_1_100 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec73359_13280_1_101 :
    Nat :=
  Nat.add ec73359_13280_1_76 ec73359_13280_1_67

@[reducible] noncomputable def ec73359_13280_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_99

@[reducible] noncomputable def ec73359_13280_1_104 :
    Nat :=
  Nat.add ec73359_13280_1_81 ec73359_13280_1_75

@[reducible] noncomputable def ec73359_13280_1_105 :
    Nat :=
  Nat.add ec73359_13280_1_70 ec73359_13280_1_77

@[reducible] noncomputable def ec73359_13280_1_107 :
    Nat :=
  Nat.add ec73359_13280_1_78 ec73359_13280_1_79

@[reducible] noncomputable def ec73359_13280_1_108 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_91 (ec73359_13280_1_9 q p) ec73359_13280_1_21

@[reducible] noncomputable def ec73359_13280_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_11 ec73359_13280_1_16 ec73359_13280_1_85

@[reducible] noncomputable def ec73359_13280_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_102

@[reducible] noncomputable def ec73359_13280_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_13280_1_100

@[reducible] noncomputable def ec73359_13280_1_112 :
    Nat :=
  Nat.add ec73359_13280_1_68 ec73359_13280_1_88

@[reducible] noncomputable def ec73359_13280_1_113 :
    Real :=
  ec73359_13280_1_6 ec73359_13280_1_100

@[reducible] noncomputable def ec73359_13280_1_115 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_108 q p)

@[reducible] noncomputable def ec73359_13280_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec73359_13280_1_111

@[reducible] noncomputable def ec73359_13280_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_110

@[reducible] noncomputable def ec73359_13280_1_118 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_6 (ec73359_13280_1_108 q p)

@[reducible] noncomputable def ec73359_13280_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_117

@[reducible] noncomputable def ec73359_13280_1_120 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_118 q p)

@[reducible] noncomputable def ec73359_13280_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_119

@[reducible] noncomputable def ec73359_13280_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_122

@[reducible] noncomputable def ec73359_13280_1_127 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_59 (ec73359_13280_1_118 q p) OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass

@[reducible] noncomputable def ec73359_13280_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_125

@[reducible] noncomputable def ec73359_13280_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_128

@[reducible] noncomputable def ec73359_13280_1_131 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_127 q p)

@[reducible] noncomputable def ec73359_13280_1_132 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec73359_13280_1_42 q p) ec73359_13280_1_100

@[reducible] noncomputable def ec73359_13280_1_133 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_59 (ec73359_13280_1_42 q p) ec73359_13280_1_113

@[reducible] noncomputable def ec73359_13280_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_31 ec73359_13280_1_65 ec73359_13280_1_109

@[reducible] noncomputable def ec73359_13280_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_13280_1_7) :=
  ec73359_13280_1_26 ec73359_13280_1_100 ec73359_13280_1_90

@[reducible] noncomputable def ec73359_13280_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_130

@[reducible] noncomputable def ec73359_13280_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec73359_13280_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec73359_13280_1_3 ec73359_13280_1_111 ec73359_13280_1_86

@[reducible] noncomputable def ec73359_13280_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_136

@[reducible] noncomputable def ec73359_13280_1_140 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_133 q p)

@[reducible] noncomputable def ec73359_13280_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_139

@[reducible] noncomputable def ec73359_13280_1_143 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_2 (ec73359_13280_1_133 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec73359_13280_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_142

@[reducible] noncomputable def ec73359_13280_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec73359_13280_1_58 ec73359_13280_1_135

@[reducible] noncomputable def ec73359_13280_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_144

@[reducible] noncomputable def ec73359_13280_1_150 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_59 (ec73359_13280_1_127 q p) (ec73359_13280_1_29 q)

@[reducible] noncomputable def ec73359_13280_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec73359_13280_1_28 ec73359_13280_1_138

@[reducible] noncomputable def ec73359_13280_1_154 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec73359_13280_1_0) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec73359_13280_1_0 (ec73359_13280_1_126 q) (ec73359_13280_1_73 q)

@[reducible] noncomputable def ec73359_13280_1_156 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_150 q p)

@[reducible] noncomputable def ec73359_13280_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_149

@[reducible] noncomputable def ec73359_13280_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_13280_1_157

@[reducible] noncomputable def ec73359_13280_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_13280_1_157

@[reducible] noncomputable def ec73359_13280_1_160 :
    Nat :=
  ec73359_13280_1_159 (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_161 :
    Nat :=
  ec73359_13280_1_158 (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_51 ec73359_13280_1_17 ec73359_13280_1_134

@[reducible] noncomputable def ec73359_13280_1_163 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_13280_1_160

@[reducible] noncomputable def ec73359_13280_1_164 :
    Nat :=
  Nat.mul (nat_lit 69) ec73359_13280_1_161

@[reducible] noncomputable def ec73359_13280_1_165 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_11

@[reducible] noncomputable def ec73359_13280_1_166 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_11

@[reducible] noncomputable def ec73359_13280_1_167 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec73359_13280_1_160

@[reducible] noncomputable def ec73359_13280_1_169 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_31

@[reducible] noncomputable def ec73359_13280_1_171 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_13280_1_7) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_26 (ec73359_13280_1_42 q p) (ec73359_13280_1_143 q p)

@[reducible] noncomputable def ec73359_13280_1_172 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_13280_1_166

@[reducible] noncomputable def ec73359_13280_1_173 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_31

@[reducible] noncomputable def ec73359_13280_1_174 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec73359_13280_1_22 (ec73359_13280_1_154 q)

@[reducible] noncomputable def ec73359_13280_1_175 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_13280_1_166

@[reducible] noncomputable def ec73359_13280_1_177 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 219777174898)) ec73359_13280_1_163

@[reducible] noncomputable def ec73359_13280_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec73359_13280_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec73359_13280_1_5 ec73359_13280_1_137 ec73359_13280_1_89

@[reducible] noncomputable def ec73359_13280_1_179 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_51

@[reducible] noncomputable def ec73359_13280_1_180 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_51

@[reducible] noncomputable def ec73359_13280_1_181 :
    Nat :=
  Nat.add ec73359_13280_1_173 (nat_lit 0)

@[reducible] noncomputable def ec73359_13280_1_182 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_82

@[reducible] noncomputable def ec73359_13280_1_183 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_82

@[reducible] noncomputable def ec73359_13280_1_184 :
    Nat :=
  ec73359_13280_1_4 ec73359_13280_1_181

@[reducible] noncomputable def ec73359_13280_1_186 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_87

@[reducible] noncomputable def ec73359_13280_1_187 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_87

@[reducible] noncomputable def ec73359_13280_1_188 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_58 (ec73359_13280_1_171 q p)

@[reducible] noncomputable def ec73359_13280_1_193 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_96

@[reducible] noncomputable def ec73359_13280_1_194 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_13280_1_187

@[reducible] noncomputable def ec73359_13280_1_197 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_96

@[reducible] noncomputable def ec73359_13280_1_198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_13280_1_30 ec73359_13280_1_178

@[reducible] noncomputable def ec73359_13280_1_199 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_13280_1_187

@[reducible] noncomputable def ec73359_13280_1_200 :
    Nat :=
  Nat.mul (nat_lit 256) ec73359_13280_1_186

@[reducible] noncomputable def ec73359_13280_1_201 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_13280_1_193

@[reducible] noncomputable def ec73359_13280_1_202 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_98

@[reducible] noncomputable def ec73359_13280_1_203 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_98

@[reducible] noncomputable def ec73359_13280_1_204 :
    Nat :=
  Nat.mul (nat_lit 594) ec73359_13280_1_197

@[reducible] noncomputable def ec73359_13280_1_205 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_99

@[reducible] noncomputable def ec73359_13280_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_82 ec73359_13280_1_13 ec73359_13280_1_162

@[reducible] noncomputable def ec73359_13280_1_207 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_99

@[reducible] noncomputable def ec73359_13280_1_208 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_102

@[reducible] noncomputable def ec73359_13280_1_209 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_102

@[reducible] noncomputable def ec73359_13280_1_210 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_110

@[reducible] noncomputable def ec73359_13280_1_211 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_110

@[reducible] noncomputable def ec73359_13280_1_212 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_117

@[reducible] noncomputable def ec73359_13280_1_213 :
    Nat :=
  Nat.mul (nat_lit 65536) ec73359_13280_1_210

@[reducible] noncomputable def ec73359_13280_1_214 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_117

@[reducible] noncomputable def ec73359_13280_1_215 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_119

@[reducible] noncomputable def ec73359_13280_1_216 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_119

@[reducible] noncomputable def ec73359_13280_1_217 :
    Nat :=
  Nat.mul (nat_lit 60) ec73359_13280_1_215

@[reducible] noncomputable def ec73359_13280_1_218 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_122

@[reducible] noncomputable def ec73359_13280_1_219 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_122

@[reducible] noncomputable def ec73359_13280_1_220 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_125

@[reducible] noncomputable def ec73359_13280_1_221 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_125

@[reducible] noncomputable def ec73359_13280_1_222 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_128

@[reducible] noncomputable def ec73359_13280_1_223 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_128

@[reducible] noncomputable def ec73359_13280_1_224 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_130

@[reducible] noncomputable def ec73359_13280_1_225 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_130

@[reducible] noncomputable def ec73359_13280_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_87) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_87 ec73359_13280_1_14 ec73359_13280_1_206

@[reducible] noncomputable def ec73359_13280_1_227 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_136

@[reducible] noncomputable def ec73359_13280_1_228 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_136

@[reducible] noncomputable def ec73359_13280_1_229 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_139

@[reducible] noncomputable def ec73359_13280_1_230 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_139

@[reducible] noncomputable def ec73359_13280_1_231 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_142

@[reducible] noncomputable def ec73359_13280_1_232 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_142

@[reducible] noncomputable def ec73359_13280_1_233 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_144

@[reducible] noncomputable def ec73359_13280_1_234 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_144

@[reducible] noncomputable def ec73359_13280_1_235 :
    Nat :=
  ec73359_13280_1_158 ec73359_13280_1_149

@[reducible] noncomputable def ec73359_13280_1_236 :
    Nat :=
  ec73359_13280_1_159 ec73359_13280_1_149

@[reducible] noncomputable def ec73359_13280_1_237 :
    Nat :=
  Nat.add ec73359_13280_1_172 ec73359_13280_1_180

@[reducible] noncomputable def ec73359_13280_1_238 :
    Nat :=
  Nat.add ec73359_13280_1_175 ec73359_13280_1_182

@[reducible] noncomputable def ec73359_13280_1_239 :
    Nat :=
  Nat.add ec73359_13280_1_197 ec73359_13280_1_165

@[reducible] noncomputable def ec73359_13280_1_240 :
    Nat :=
  Nat.add ec73359_13280_1_164 ec73359_13280_1_201

@[reducible] noncomputable def ec73359_13280_1_241 :
    Nat :=
  Nat.add ec73359_13280_1_202 ec73359_13280_1_167

@[reducible] noncomputable def ec73359_13280_1_242 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 98566131199)) ec73359_13280_1_239

@[reducible] noncomputable def ec73359_13280_1_243 :
    Nat :=
  Nat.add ec73359_13280_1_199 ec73359_13280_1_179

@[reducible] noncomputable def ec73359_13280_1_244 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3282435670)) ec73359_13280_1_240

@[reducible] noncomputable def ec73359_13280_1_245 :
    Nat :=
  Nat.add ec73359_13280_1_194 ec73359_13280_1_183

@[reducible] noncomputable def ec73359_13280_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_96) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_96 ec73359_13280_1_111 ec73359_13280_1_226

@[reducible] noncomputable def ec73359_13280_1_247 :
    Nat :=
  ec73359_13280_1_10 ec73359_13280_1_243

@[reducible] noncomputable def ec73359_13280_1_249 :
    Nat :=
  ec73359_13280_1_12 ec73359_13280_1_245

@[reducible] noncomputable def ec73359_13280_1_250 :
    Nat :=
  Nat.add ec73359_13280_1_204 ec73359_13280_1_200

@[reducible] noncomputable def ec73359_13280_1_252 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 386662349)) ec73359_13280_1_250

@[reducible] noncomputable def ec73359_13280_1_253 :
    Nat :=
  Nat.add ec73359_13280_1_220 ec73359_13280_1_169

@[reducible] noncomputable def ec73359_13280_1_254 :
    Nat :=
  ec73359_13280_1_4 ec73359_13280_1_253

@[reducible] noncomputable def ec73359_13280_1_255 :
    Nat :=
  Nat.add ec73359_13280_1_209 ec73359_13280_1_211

@[reducible] noncomputable def ec73359_13280_1_256 :
    Nat :=
  Nat.add ec73359_13280_1_165 ec73359_13280_1_236

@[reducible] noncomputable def ec73359_13280_1_257 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_98) :=
  fun (q : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_98 (ec73359_13280_1_35 q) ec73359_13280_1_246

@[reducible] noncomputable def ec73359_13280_1_258 :
    Nat :=
  Nat.add ec73359_13280_1_216 ec73359_13280_1_212

@[reducible] noncomputable def ec73359_13280_1_259 :
    Nat :=
  ec73359_13280_1_4 ec73359_13280_1_256

@[reducible] noncomputable def ec73359_13280_1_260 :
    Nat :=
  ec73359_13280_1_4 ec73359_13280_1_258

@[reducible] noncomputable def ec73359_13280_1_262 :
    Nat :=
  Nat.add ec73359_13280_1_229 ec73359_13280_1_207

@[reducible] noncomputable def ec73359_13280_1_263 :
    Nat :=
  Nat.add ec73359_13280_1_218 ec73359_13280_1_221

@[reducible] noncomputable def ec73359_13280_1_264 :
    Nat :=
  Nat.add ec73359_13280_1_203 ec73359_13280_1_233

@[reducible] noncomputable def ec73359_13280_1_265 :
    Nat :=
  ec73359_13280_1_4 ec73359_13280_1_262

@[reducible] noncomputable def ec73359_13280_1_266 :
    Nat :=
  Nat.add ec73359_13280_1_217 ec73359_13280_1_222

@[reducible] noncomputable def ec73359_13280_1_267 :
    Nat :=
  Nat.add ec73359_13280_1_219 ec73359_13280_1_223

@[reducible] noncomputable def ec73359_13280_1_268 :
    Nat :=
  Nat.add ec73359_13280_1_224 ec73359_13280_1_216

@[reducible] noncomputable def ec73359_13280_1_269 :
    Nat :=
  Nat.add ec73359_13280_1_228 ec73359_13280_1_216

@[reducible] noncomputable def ec73359_13280_1_270 :
    Nat :=
  ec73359_13280_1_4 ec73359_13280_1_267

@[reducible] noncomputable def ec73359_13280_1_271 :
    Nat :=
  ec73359_13280_1_10 ec73359_13280_1_268

@[reducible] noncomputable def ec73359_13280_1_272 :
    Nat :=
  ec73359_13280_1_4 ec73359_13280_1_266

@[reducible] noncomputable def ec73359_13280_1_273 :
    Nat :=
  ec73359_13280_1_12 ec73359_13280_1_269

@[reducible] noncomputable def ec73359_13280_1_274 :
    Nat :=
  Nat.add ec73359_13280_1_214 ec73359_13280_1_235

@[reducible] noncomputable def ec73359_13280_1_275 :
    Nat :=
  Nat.add ec73359_13280_1_231 ec73359_13280_1_225

@[reducible] noncomputable def ec73359_13280_1_277 :
    Nat :=
  ec73359_13280_1_10 ec73359_13280_1_275

@[reducible] noncomputable def ec73359_13280_1_279 :
    Nat :=
  Nat.add ec73359_13280_1_213 ec73359_13280_1_241

@[reducible] noncomputable def ec73359_13280_1_280 :
    Nat :=
  ec73359_13280_1_12 ec73359_13280_1_279

@[reducible] noncomputable def ec73359_13280_1_281 :
    Nat :=
  Nat.add ec73359_13280_1_237 ec73359_13280_1_232

@[reducible] noncomputable def ec73359_13280_1_282 :
    Nat :=
  ec73359_13280_1_10 ec73359_13280_1_281

@[reducible] noncomputable def ec73359_13280_1_283 :
    Nat :=
  Nat.add ec73359_13280_1_238 ec73359_13280_1_234

@[reducible] noncomputable def ec73359_13280_1_284 :
    Nat :=
  Nat.add ec73359_13280_1_205 ec73359_13280_1_255

@[reducible] noncomputable def ec73359_13280_1_285 :
    Nat :=
  ec73359_13280_1_12 ec73359_13280_1_283

@[reducible] noncomputable def ec73359_13280_1_286 :
    Nat :=
  ec73359_13280_1_4 ec73359_13280_1_284

@[reducible] noncomputable def ec73359_13280_1_287 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_99) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_99 (ec73359_13280_1_156 q p) (ec73359_13280_1_257 q)

@[reducible] noncomputable def ec73359_13280_1_288 :
    Nat :=
  Nat.add ec73359_13280_1_273 ec73359_13280_1_177

@[reducible] noncomputable def ec73359_13280_1_289 :
    Nat :=
  Nat.add ec73359_13280_1_208 ec73359_13280_1_263

@[reducible] noncomputable def ec73359_13280_1_290 :
    Nat :=
  ec73359_13280_1_4 ec73359_13280_1_289

@[reducible] noncomputable def ec73359_13280_1_291 :
    Nat :=
  Nat.add ec73359_13280_1_264 ec73359_13280_1_227

@[reducible] noncomputable def ec73359_13280_1_292 :
    Nat :=
  ec73359_13280_1_12 ec73359_13280_1_291

@[reducible] noncomputable def ec73359_13280_1_293 :
    Nat :=
  Nat.add ec73359_13280_1_247 ec73359_13280_1_249

@[reducible] noncomputable def ec73359_13280_1_294 :
    Nat :=
  Nat.add ec73359_13280_1_274 ec73359_13280_1_230

@[reducible] noncomputable def ec73359_13280_1_295 :
    Nat :=
  ec73359_13280_1_4 ec73359_13280_1_294

@[reducible] noncomputable def ec73359_13280_1_296 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_102) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_102 (ec73359_13280_1_131 q p) (ec73359_13280_1_287 q p)

@[reducible] noncomputable def ec73359_13280_1_297 :
    Nat :=
  Nat.add ec73359_13280_1_244 ec73359_13280_1_260

@[reducible] noncomputable def ec73359_13280_1_298 :
    Nat :=
  Nat.add ec73359_13280_1_271 ec73359_13280_1_254

@[reducible] noncomputable def ec73359_13280_1_299 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_110) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_110 (ec73359_13280_1_64 q) (ec73359_13280_1_296 q p)

@[reducible] noncomputable def ec73359_13280_1_300 :
    Nat :=
  Nat.add ec73359_13280_1_184 ec73359_13280_1_297

@[reducible] noncomputable def ec73359_13280_1_301 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_117 (ec73359_13280_1_62 q p) (ec73359_13280_1_299 q p)

@[reducible] noncomputable def ec73359_13280_1_302 :
    Nat :=
  Nat.add ec73359_13280_1_272 ec73359_13280_1_277

@[reducible] noncomputable def ec73359_13280_1_303 :
    Nat :=
  Nat.add ec73359_13280_1_285 ec73359_13280_1_259

@[reducible] noncomputable def ec73359_13280_1_304 :
    Nat :=
  Nat.add ec73359_13280_1_242 ec73359_13280_1_293

@[reducible] noncomputable def ec73359_13280_1_305 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_119) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_119 (ec73359_13280_1_27 q p) (ec73359_13280_1_301 q p)

@[reducible] noncomputable def ec73359_13280_1_306 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_122) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_122 (ec73359_13280_1_120 q p) (ec73359_13280_1_305 q p)

@[reducible] noncomputable def ec73359_13280_1_307 :
    Nat :=
  Nat.add ec73359_13280_1_252 ec73359_13280_1_298

@[reducible] noncomputable def ec73359_13280_1_308 :
    Nat :=
  Nat.add ec73359_13280_1_286 ec73359_13280_1_290

@[reducible] noncomputable def ec73359_13280_1_309 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_125) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_125 ec73359_13280_1_1 (ec73359_13280_1_306 q p)

@[reducible] noncomputable def ec73359_13280_1_310 :
    Nat :=
  Nat.add ec73359_13280_1_270 ec73359_13280_1_302

@[reducible] noncomputable def ec73359_13280_1_311 :
    Nat :=
  Nat.add ec73359_13280_1_292 ec73359_13280_1_295

@[reducible] noncomputable def ec73359_13280_1_312 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_128 (ec73359_13280_1_115 q p) (ec73359_13280_1_309 q p)

@[reducible] noncomputable def ec73359_13280_1_313 :
    Nat :=
  Nat.add ec73359_13280_1_288 ec73359_13280_1_300

@[reducible] noncomputable def ec73359_13280_1_314 :
    Nat :=
  Nat.add ec73359_13280_1_282 ec73359_13280_1_303

@[reducible] noncomputable def ec73359_13280_1_315 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_130) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_130 ec73359_13280_1_141 (ec73359_13280_1_312 q p)

@[reducible] noncomputable def ec73359_13280_1_316 :
    Nat :=
  Nat.add ec73359_13280_1_265 ec73359_13280_1_308

@[reducible] noncomputable def ec73359_13280_1_317 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_136) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_136 (ec73359_13280_1_129 q) (ec73359_13280_1_315 q p)

@[reducible] noncomputable def ec73359_13280_1_318 :
    Nat :=
  Nat.add ec73359_13280_1_280 ec73359_13280_1_311

@[reducible] noncomputable def ec73359_13280_1_319 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_139) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_139 (ec73359_13280_1_140 q p) (ec73359_13280_1_317 q p)

@[reducible] noncomputable def ec73359_13280_1_320 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_142) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_142 ec73359_13280_1_19 (ec73359_13280_1_319 q p)

@[reducible] noncomputable def ec73359_13280_1_321 :
    Nat :=
  Nat.add ec73359_13280_1_304 ec73359_13280_1_307

@[reducible] noncomputable def ec73359_13280_1_322 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_144) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_144 ec73359_13280_1_18 (ec73359_13280_1_320 q p)

@[reducible] noncomputable def ec73359_13280_1_323 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3425208267196) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3425208267196) ec73359_13280_1_149) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3425208267196) ec73359_13280_1_149 ec73359_13280_1_20 (ec73359_13280_1_322 q p)

@[reducible] noncomputable def ec73359_13280_1_326 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3425208267196) ec73359_13280_1_157 (ec73359_13280_1_323 q p)

@[reducible] noncomputable def ec73359_13280_1_342 :
    Nat :=
  Nat.add ec73359_13280_1_310 ec73359_13280_1_314

@[reducible] noncomputable def ec73359_13280_1_345 :
    Nat :=
  Nat.add ec73359_13280_1_318 ec73359_13280_1_316

@[reducible] noncomputable def ec73359_13280_1_346 :
    Nat :=
  Nat.add ec73359_13280_1_313 ec73359_13280_1_342

@[reducible] noncomputable def ec73359_13280_1_350 :
    Nat :=
  Nat.add ec73359_13280_1_321 ec73359_13280_1_345

@[reducible] noncomputable def ec73359_13280_1_556 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_133 q p

@[reducible] noncomputable def ec73359_13280_1_558 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_13280_1_150 q p

@[reducible] noncomputable def ec73359_14636_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_16 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec73359_14636_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_23 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_16 q p)

@[reducible] noncomputable def ec73359_14636_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) ec73359_14636_1_2

@[reducible] noncomputable def ec73359_14636_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec73359_14636_1_5

@[reducible] noncomputable def ec73359_14636_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_14636_1_1

@[reducible] noncomputable def ec73359_14636_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) ec73359_14636_1_13

@[reducible] noncomputable def ec73359_14636_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) ec73359_14636_1_4

@[reducible] noncomputable def ec73359_14636_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_15

@[reducible] noncomputable def ec73359_14636_1_33 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec73359_14636_1_5 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec73359_14636_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec73359_14636_1_5

@[reducible] noncomputable def ec73359_14636_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec73359_14636_1_18

@[reducible] noncomputable def ec73359_14636_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec73359_14636_1_6

@[reducible] noncomputable def ec73359_14636_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec73359_14636_1_0

@[reducible] noncomputable def ec73359_14636_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec73359_14636_1_3

@[reducible] noncomputable def ec73359_14636_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_38

@[reducible] noncomputable def ec73359_14636_1_42 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_12 (ec73359_14636_1_16 q p)

@[reducible] noncomputable def ec73359_14636_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_38

@[reducible] noncomputable def ec73359_14636_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_14636_1_27

@[reducible] noncomputable def ec73359_14636_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) ec73359_14636_1_25

@[reducible] noncomputable def ec73359_14636_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_31

@[reducible] noncomputable def ec73359_14636_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec73359_14636_1_26

@[reducible] noncomputable def ec73359_14636_1_54 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec73359_14636_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec73359_14636_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) ec73359_14636_1_26

@[reducible] noncomputable def ec73359_14636_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) ec73359_14636_1_30

@[reducible] noncomputable def ec73359_14636_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec73359_14636_1_34

@[reducible] noncomputable def ec73359_14636_1_57 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec73359_14636_1_23 q p)

@[reducible] noncomputable def ec73359_14636_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec73359_14636_1_39

@[reducible] noncomputable def ec73359_14636_1_59 :
    Nat :=
  ec73359_14636_1_41 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) ec73359_14636_1_28

@[reducible] noncomputable def ec73359_14636_1_61 :
    Nat :=
  ec73359_14636_1_46 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec73359_14636_1_35

@[reducible] noncomputable def ec73359_14636_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_50

@[reducible] noncomputable def ec73359_14636_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_56

@[reducible] noncomputable def ec73359_14636_1_67 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_42 q p)

@[reducible] noncomputable def ec73359_14636_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_53

@[reducible] noncomputable def ec73359_14636_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_62

@[reducible] noncomputable def ec73359_14636_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_56

@[reducible] noncomputable def ec73359_14636_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_62

@[reducible] noncomputable def ec73359_14636_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_51

@[reducible] noncomputable def ec73359_14636_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_53

@[reducible] noncomputable def ec73359_14636_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_51

@[reducible] noncomputable def ec73359_14636_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_55

@[reducible] noncomputable def ec73359_14636_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_50

@[reducible] noncomputable def ec73359_14636_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_55

@[reducible] noncomputable def ec73359_14636_1_82 :
    Nat :=
  ec73359_14636_1_70 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_83 :
    Nat :=
  ec73359_14636_1_72 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec73359_14636_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec73359_14636_1_53

@[reducible] noncomputable def ec73359_14636_1_85 :
    Nat :=
  ec73359_14636_1_73 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_87 :
    Nat :=
  ec73359_14636_1_81 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec73359_14636_1_58

@[reducible] noncomputable def ec73359_14636_1_91 :
    Nat :=
  ec73359_14636_1_74 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_92 :
    Nat :=
  ec73359_14636_1_77 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_93 :
    Nat :=
  ec73359_14636_1_78 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_52

@[reducible] noncomputable def ec73359_14636_1_96 :
    Nat :=
  ec73359_14636_1_79 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) (nat_lit 1) ec73359_14636_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468))

@[reducible] noncomputable def ec73359_14636_1_98 :
    Nat :=
  ec73359_14636_1_64 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_99 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_14636_1_59

@[reducible] noncomputable def ec73359_14636_1_100 :
    Nat :=
  Nat.mul (nat_lit 10000) ec73359_14636_1_61

@[reducible] noncomputable def ec73359_14636_1_101 :
    Nat :=
  ec73359_14636_1_71 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) ec73359_14636_1_60

@[reducible] noncomputable def ec73359_14636_1_105 :
    Nat :=
  ec73359_14636_1_69 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_106 :
    Nat :=
  ec73359_14636_1_41 ec73359_14636_1_0

@[reducible] noncomputable def ec73359_14636_1_107 :
    Nat :=
  ec73359_14636_1_65 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_90

@[reducible] noncomputable def ec73359_14636_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_102

@[reducible] noncomputable def ec73359_14636_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_90

@[reducible] noncomputable def ec73359_14636_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_102

@[reducible] noncomputable def ec73359_14636_1_112 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_14636_1_98

@[reducible] noncomputable def ec73359_14636_1_113 :
    Nat :=
  ec73359_14636_1_110 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_114 :
    Nat :=
  Nat.mul (nat_lit 19125) ec73359_14636_1_93

@[reducible] noncomputable def ec73359_14636_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76756) (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76756))

@[reducible] noncomputable def ec73359_14636_1_116 :
    Nat :=
  ec73359_14636_1_79 ec73359_14636_1_1

@[reducible] noncomputable def ec73359_14636_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11035981723380998668275417088))

@[reducible] noncomputable def ec73359_14636_1_118 :
    Nat :=
  ec73359_14636_1_108 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_119 :
    Nat :=
  Nat.mul (nat_lit 425) ec73359_14636_1_91

@[reducible] noncomputable def ec73359_14636_1_120 :
    Nat :=
  ec73359_14636_1_65 ec73359_14636_1_18

@[reducible] noncomputable def ec73359_14636_1_121 :
    Nat :=
  Nat.mul (nat_lit 425) ec73359_14636_1_105

@[reducible] noncomputable def ec73359_14636_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec73359_14636_1_123 :
    Nat :=
  ec73359_14636_1_72 ec73359_14636_1_6

@[reducible] noncomputable def ec73359_14636_1_124 :
    Nat :=
  ec73359_14636_1_111 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_125 :
    Nat :=
  Nat.mul (nat_lit 19125) ec73359_14636_1_87

@[reducible] noncomputable def ec73359_14636_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84948) (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84948))

@[reducible] noncomputable def ec73359_14636_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec73359_14636_1_128 :
    Nat :=
  Nat.mul (nat_lit 297) ec73359_14636_1_83

@[reducible] noncomputable def ec73359_14636_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec73359_14636_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956))

@[reducible] noncomputable def ec73359_14636_1_131 :
    Nat :=
  ec73359_14636_1_78 ec73359_14636_1_4

@[reducible] noncomputable def ec73359_14636_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_94

@[reducible] noncomputable def ec73359_14636_1_133 :
    Nat :=
  ec73359_14636_1_69 ec73359_14636_1_5

@[reducible] noncomputable def ec73359_14636_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82388) (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 82388))

@[reducible] noncomputable def ec73359_14636_1_136 :
    Nat :=
  ec73359_14636_1_71 ec73359_14636_1_18

@[reducible] noncomputable def ec73359_14636_1_137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) (nat_lit 1) ec73359_14636_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312))

@[reducible] noncomputable def ec73359_14636_1_138 :
    Nat :=
  ec73359_14636_1_74 ec73359_14636_1_5

@[reducible] noncomputable def ec73359_14636_1_139 :
    Nat :=
  ec73359_14636_1_81 ec73359_14636_1_4

@[reducible] noncomputable def ec73359_14636_1_140 :
    Nat :=
  ec73359_14636_1_77 ec73359_14636_1_2

@[reducible] noncomputable def ec73359_14636_1_141 :
    Nat :=
  ec73359_14636_1_73 ec73359_14636_1_2

@[reducible] noncomputable def ec73359_14636_1_142 :
    Nat :=
  ec73359_14636_1_64 ec73359_14636_1_1

@[reducible] noncomputable def ec73359_14636_1_143 :
    Nat :=
  ec73359_14636_1_70 ec73359_14636_1_6

@[reducible] noncomputable def ec73359_14636_1_144 :
    Nat :=
  ec73359_14636_1_109 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_145 :
    Nat :=
  Nat.mul (nat_lit 425) ec73359_14636_1_85

@[reducible] noncomputable def ec73359_14636_1_146 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec73359_14636_1_99

@[reducible] noncomputable def ec73359_14636_1_150 :
    Nat :=
  Nat.mul (nat_lit 32) ec73359_14636_1_133

@[reducible] noncomputable def ec73359_14636_1_151 :
    Nat :=
  ec73359_14636_1_69 ec73359_14636_1_26

@[reducible] noncomputable def ec73359_14636_1_152 :
    Nat :=
  ec73359_14636_1_81 ec73359_14636_1_30

@[reducible] noncomputable def ec73359_14636_1_153 :
    Nat :=
  ec73359_14636_1_71 ec73359_14636_1_34

@[reducible] noncomputable def ec73359_14636_1_154 :
    Nat :=
  ec73359_14636_1_73 ec73359_14636_1_25

@[reducible] noncomputable def ec73359_14636_1_155 :
    Nat :=
  ec73359_14636_1_70 ec73359_14636_1_35

@[reducible] noncomputable def ec73359_14636_1_156 :
    Nat :=
  ec73359_14636_1_72 ec73359_14636_1_35

@[reducible] noncomputable def ec73359_14636_1_157 :
    Nat :=
  ec73359_14636_1_109 ec73359_14636_1_13

@[reducible] noncomputable def ec73359_14636_1_158 :
    Nat :=
  ec73359_14636_1_108 ec73359_14636_1_3

@[reducible] noncomputable def ec73359_14636_1_159 :
    Nat :=
  Nat.mul (nat_lit 19125) ec73359_14636_1_124

@[reducible] noncomputable def ec73359_14636_1_160 :
    Nat :=
  ec73359_14636_1_77 ec73359_14636_1_25

@[reducible] noncomputable def ec73359_14636_1_161 :
    Nat :=
  ec73359_14636_1_78 ec73359_14636_1_30

@[reducible] noncomputable def ec73359_14636_1_162 :
    Nat :=
  ec73359_14636_1_65 ec73359_14636_1_34

@[reducible] noncomputable def ec73359_14636_1_163 :
    Nat :=
  ec73359_14636_1_74 ec73359_14636_1_26

@[reducible] noncomputable def ec73359_14636_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_132

@[reducible] noncomputable def ec73359_14636_1_165 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_14636_1_144

@[reducible] noncomputable def ec73359_14636_1_166 :
    Nat :=
  ec73359_14636_1_110 ec73359_14636_1_3

@[reducible] noncomputable def ec73359_14636_1_167 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_14636_1_142

@[reducible] noncomputable def ec73359_14636_1_168 :
    Nat :=
  Nat.mul (nat_lit 594) ec73359_14636_1_136

@[reducible] noncomputable def ec73359_14636_1_169 :
    Nat :=
  ec73359_14636_1_64 ec73359_14636_1_27

@[reducible] noncomputable def ec73359_14636_1_171 :
    Nat :=
  Nat.mul (nat_lit 256) ec73359_14636_1_162

@[reducible] noncomputable def ec73359_14636_1_172 :
    Nat :=
  Nat.mul (nat_lit 297) ec73359_14636_1_158

@[reducible] noncomputable def ec73359_14636_1_173 :
    Nat :=
  Nat.mul (nat_lit 32) ec73359_14636_1_160

@[reducible] noncomputable def ec73359_14636_1_174 :
    Nat :=
  Nat.mul (nat_lit 45) ec73359_14636_1_154

@[reducible] noncomputable def ec73359_14636_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_164

@[reducible] noncomputable def ec73359_14636_1_176 :
    Nat :=
  Nat.mul (nat_lit 32) ec73359_14636_1_152

@[reducible] noncomputable def ec73359_14636_1_177 :
    Nat :=
  Nat.mul (nat_lit 32) ec73359_14636_1_163

@[reducible] noncomputable def ec73359_14636_1_178 :
    Nat :=
  ec73359_14636_1_110 ec73359_14636_1_39

@[reducible] noncomputable def ec73359_14636_1_179 :
    Nat :=
  ec73359_14636_1_111 ec73359_14636_1_28

@[reducible] noncomputable def ec73359_14636_1_180 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_14636_1_157

@[reducible] noncomputable def ec73359_14636_1_181 :
    Nat :=
  Nat.mul (nat_lit 128) ec73359_14636_1_155

@[reducible] noncomputable def ec73359_14636_1_182 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_147 (ec73359_14636_1_16 q p)

@[reducible] noncomputable def ec73359_14636_1_183 :
    Nat :=
  ec73359_14636_1_108 ec73359_14636_1_39

@[reducible] noncomputable def ec73359_14636_1_184 :
    Nat :=
  ec73359_14636_1_109 ec73359_14636_1_28

@[reducible] noncomputable def ec73359_14636_1_185 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_14636_1_156

@[reducible] noncomputable def ec73359_14636_1_186 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 17076)) ec73359_14636_1_165

@[reducible] noncomputable def ec73359_14636_1_187 :
    Nat :=
  Nat.mul (nat_lit 64) ec73359_14636_1_184

@[reducible] noncomputable def ec73359_14636_1_188 :
    Nat :=
  ec73359_14636_1_109 ec73359_14636_1_60

@[reducible] noncomputable def ec73359_14636_1_189 :
    Nat :=
  ec73359_14636_1_108 ec73359_14636_1_58

@[reducible] noncomputable def ec73359_14636_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_175

@[reducible] noncomputable def ec73359_14636_1_191 :
    Nat :=
  ec73359_14636_1_110 ec73359_14636_1_58

@[reducible] noncomputable def ec73359_14636_1_192 :
    Nat :=
  ec73359_14636_1_111 ec73359_14636_1_60

@[reducible] noncomputable def ec73359_14636_1_193 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_14636_1_183

@[reducible] noncomputable def ec73359_14636_1_194 :
    Nat :=
  ec73359_14636_1_17 ec73359_14636_1_180

@[reducible] noncomputable def ec73359_14636_1_195 :
    Nat :=
  Nat.add ec73359_14636_1_100 ec73359_14636_1_106

@[reducible] noncomputable def ec73359_14636_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_190

@[reducible] noncomputable def ec73359_14636_1_198 :
    Nat :=
  Nat.mul (nat_lit 32) ec73359_14636_1_191

@[reducible] noncomputable def ec73359_14636_1_199 :
    Nat :=
  Nat.mul (nat_lit 32) ec73359_14636_1_192

@[reducible] noncomputable def ec73359_14636_1_200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec73359_14636_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec73359_14636_1_6 ec73359_14636_1_19 ec73359_14636_1_137

@[reducible] noncomputable def ec73359_14636_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec73359_14636_1_5) :=
  ec73359_14636_1_33 ec73359_14636_1_22 ec73359_14636_1_130

@[reducible] noncomputable def ec73359_14636_1_202 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_182 q p ec73359_14636_1_36

@[reducible] noncomputable def ec73359_14636_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_15 ec73359_14636_1_22 ec73359_14636_1_117

@[reducible] noncomputable def ec73359_14636_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec73359_14636_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec73359_14636_1_3 ec73359_14636_1_45 ec73359_14636_1_97

@[reducible] noncomputable def ec73359_14636_1_205 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_182 q p ec73359_14636_1_32

@[reducible] noncomputable def ec73359_14636_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_196

@[reducible] noncomputable def ec73359_14636_1_207 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec73359_14636_1_208 :
    Nat :=
  Nat.add ec73359_14636_1_101 ec73359_14636_1_120

@[reducible] noncomputable def ec73359_14636_1_209 :
    Nat :=
  Nat.add ec73359_14636_1_96 ec73359_14636_1_116

@[reducible] noncomputable def ec73359_14636_1_210 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_202 q p)

@[reducible] noncomputable def ec73359_14636_1_212 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_205 q p)

@[reducible] noncomputable def ec73359_14636_1_213 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_12 (ec73359_14636_1_205 q p)

@[reducible] noncomputable def ec73359_14636_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec73359_14636_1_207

@[reducible] noncomputable def ec73359_14636_1_215 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_12 (ec73359_14636_1_202 q p)

@[reducible] noncomputable def ec73359_14636_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_206

@[reducible] noncomputable def ec73359_14636_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_14636_1_207

@[reducible] noncomputable def ec73359_14636_1_218 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec73359_14636_1_210 q p)

@[reducible] noncomputable def ec73359_14636_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) ec73359_14636_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84948) ec73359_14636_1_13 ec73359_14636_1_80 ec73359_14636_1_126

@[reducible] noncomputable def ec73359_14636_1_220 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec73359_14636_1_208

@[reducible] noncomputable def ec73359_14636_1_221 :
    Nat :=
  Nat.add ec73359_14636_1_119 ec73359_14636_1_150

@[reducible] noncomputable def ec73359_14636_1_222 :
    Nat :=
  Nat.add ec73359_14636_1_131 ec73359_14636_1_161

@[reducible] noncomputable def ec73359_14636_1_223 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_213 q p)

@[reducible] noncomputable def ec73359_14636_1_224 :
    Nat :=
  Nat.add ec73359_14636_1_138 ec73359_14636_1_151

@[reducible] noncomputable def ec73359_14636_1_225 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (ec73359_14636_1_215 q p)

@[reducible] noncomputable def ec73359_14636_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_216

@[reducible] noncomputable def ec73359_14636_1_227 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_215 q p)

@[reducible] noncomputable def ec73359_14636_1_228 :
    Nat :=
  Nat.add ec73359_14636_1_174 ec73359_14636_1_140

@[reducible] noncomputable def ec73359_14636_1_229 :
    Nat :=
  Nat.add ec73359_14636_1_185 ec73359_14636_1_143

@[reducible] noncomputable def ec73359_14636_1_230 :
    Nat :=
  Nat.add ec73359_14636_1_145 ec73359_14636_1_173

@[reducible] noncomputable def ec73359_14636_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_226

@[reducible] noncomputable def ec73359_14636_1_232 :
    Nat :=
  Nat.add ec73359_14636_1_179 ec73359_14636_1_144

@[reducible] noncomputable def ec73359_14636_1_233 :
    Nat :=
  Nat.add ec73359_14636_1_114 ec73359_14636_1_176

@[reducible] noncomputable def ec73359_14636_1_234 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec73359_14636_1_227 q p)

@[reducible] noncomputable def ec73359_14636_1_235 :
    Nat :=
  Nat.add ec73359_14636_1_128 ec73359_14636_1_181

@[reducible] noncomputable def ec73359_14636_1_236 :
    Nat :=
  ec73359_14636_1_17 ec73359_14636_1_224

@[reducible] noncomputable def ec73359_14636_1_237 :
    Nat :=
  ec73359_14636_1_17 ec73359_14636_1_222

@[reducible] noncomputable def ec73359_14636_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_231

@[reducible] noncomputable def ec73359_14636_1_240 :
    Nat :=
  Nat.add ec73359_14636_1_158 ec73359_14636_1_178

@[reducible] noncomputable def ec73359_14636_1_241 :
    Nat :=
  Nat.add ec73359_14636_1_168 ec73359_14636_1_171

@[reducible] noncomputable def ec73359_14636_1_242 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec73359_14636_1_232

@[reducible] noncomputable def ec73359_14636_1_243 :
    Nat :=
  ec73359_14636_1_11 ec73359_14636_1_229

@[reducible] noncomputable def ec73359_14636_1_244 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 44)) ec73359_14636_1_230

@[reducible] noncomputable def ec73359_14636_1_245 :
    Nat :=
  ec73359_14636_1_17 ec73359_14636_1_228

@[reducible] noncomputable def ec73359_14636_1_247 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_14636_1_45 (ec73359_14636_1_215 q p)

@[reducible] noncomputable def ec73359_14636_1_248 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec73359_14636_1_235

@[reducible] noncomputable def ec73359_14636_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_31 ec73359_14636_1_20 ec73359_14636_1_203

@[reducible] noncomputable def ec73359_14636_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) ec73359_14636_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) ec73359_14636_1_35 ec73359_14636_1_21 ec73359_14636_1_200

@[reducible] noncomputable def ec73359_14636_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_239

@[reducible] noncomputable def ec73359_14636_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec73359_14636_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec73359_14636_1_39 ec73359_14636_1_20 ec73359_14636_1_204

@[reducible] noncomputable def ec73359_14636_1_254 :
    Nat :=
  ec73359_14636_1_11 ec73359_14636_1_240

@[reducible] noncomputable def ec73359_14636_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_251

@[reducible] noncomputable def ec73359_14636_1_256 :
    Nat :=
  Nat.add ec73359_14636_1_199 ec73359_14636_1_159

@[reducible] noncomputable def ec73359_14636_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_14636_1_255

@[reducible] noncomputable def ec73359_14636_1_258 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_14636_1_255

@[reducible] noncomputable def ec73359_14636_1_259 :
    Nat :=
  ec73359_14636_1_258 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_260 :
    Nat :=
  Nat.add ec73359_14636_1_209 ec73359_14636_1_169

@[reducible] noncomputable def ec73359_14636_1_261 :
    Nat :=
  Nat.add ec73359_14636_1_193 ec73359_14636_1_189

@[reducible] noncomputable def ec73359_14636_1_262 :
    Nat :=
  Nat.add ec73359_14636_1_194 ec73359_14636_1_186

@[reducible] noncomputable def ec73359_14636_1_263 :
    Nat :=
  Nat.add ec73359_14636_1_172 ec73359_14636_1_198

@[reducible] noncomputable def ec73359_14636_1_264 :
    Nat :=
  ec73359_14636_1_257 (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_266 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec73359_14636_1_45 (ec73359_14636_1_215 q p)

@[reducible] noncomputable def ec73359_14636_1_267 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec73359_14636_1_264

@[reducible] noncomputable def ec73359_14636_1_268 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_14636_1_264

@[reducible] noncomputable def ec73359_14636_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec73359_14636_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec73359_14636_1_18 ec73359_14636_1_207 ec73359_14636_1_122

@[reducible] noncomputable def ec73359_14636_1_270 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_15

@[reducible] noncomputable def ec73359_14636_1_271 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_15

@[reducible] noncomputable def ec73359_14636_1_272 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) ec73359_14636_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82388) ec73359_14636_1_2 (ec73359_14636_1_210 q p) ec73359_14636_1_134

@[reducible] noncomputable def ec73359_14636_1_274 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_266 q p)

@[reducible] noncomputable def ec73359_14636_1_275 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_31

@[reducible] noncomputable def ec73359_14636_1_276 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_14636_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec73359_14636_1_1 (ec73359_14636_1_215 q p) ec73359_14636_1_129

@[reducible] noncomputable def ec73359_14636_1_277 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_31

@[reducible] noncomputable def ec73359_14636_1_281 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 927963884903072689362567166)) ec73359_14636_1_268

@[reducible] noncomputable def ec73359_14636_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec73359_14636_1_62 ec73359_14636_1_250

@[reducible] noncomputable def ec73359_14636_1_286 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_52

@[reducible] noncomputable def ec73359_14636_1_288 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_14636_1_275

@[reducible] noncomputable def ec73359_14636_1_290 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) ec73359_14636_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76756) ec73359_14636_1_4 (ec73359_14636_1_227 q p) ec73359_14636_1_115

@[reducible] noncomputable def ec73359_14636_1_291 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_52

@[reducible] noncomputable def ec73359_14636_1_292 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_94

@[reducible] noncomputable def ec73359_14636_1_293 :
    Nat :=
  Nat.mul (nat_lit 594) ec73359_14636_1_291

@[reducible] noncomputable def ec73359_14636_1_294 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_94

@[reducible] noncomputable def ec73359_14636_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) ec73359_14636_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) ec73359_14636_1_58 ec73359_14636_1_19 ec73359_14636_1_252

@[reducible] noncomputable def ec73359_14636_1_296 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_132

@[reducible] noncomputable def ec73359_14636_1_297 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_132

@[reducible] noncomputable def ec73359_14636_1_298 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_164

@[reducible] noncomputable def ec73359_14636_1_299 :
    Nat :=
  Nat.mul (nat_lit 256) ec73359_14636_1_296

@[reducible] noncomputable def ec73359_14636_1_300 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_164

@[reducible] noncomputable def ec73359_14636_1_301 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_14636_1_297

@[reducible] noncomputable def ec73359_14636_1_302 :
    Nat :=
  Nat.add ec73359_14636_1_261 ec73359_14636_1_113

@[reducible] noncomputable def ec73359_14636_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec73359_14636_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec73359_14636_1_34 ec73359_14636_1_21 ec73359_14636_1_269

@[reducible] noncomputable def ec73359_14636_1_304 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_175

@[reducible] noncomputable def ec73359_14636_1_305 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_14636_1_227 q p) ec73359_14636_1_214

@[reducible] noncomputable def ec73359_14636_1_306 :
    Nat :=
  Nat.add ec73359_14636_1_167 ec73359_14636_1_260

@[reducible] noncomputable def ec73359_14636_1_307 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_175

@[reducible] noncomputable def ec73359_14636_1_308 :
    Nat :=
  ec73359_14636_1_17 ec73359_14636_1_302

@[reducible] noncomputable def ec73359_14636_1_309 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82388) ec73359_14636_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82388) ec73359_14636_1_25 (ec73359_14636_1_23 q p) (ec73359_14636_1_272 q p)

@[reducible] noncomputable def ec73359_14636_1_310 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_190

@[reducible] noncomputable def ec73359_14636_1_311 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_190

@[reducible] noncomputable def ec73359_14636_1_312 :
    Nat :=
  Nat.mul (nat_lit 60) ec73359_14636_1_307

@[reducible] noncomputable def ec73359_14636_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) ec73359_14636_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84948) ec73359_14636_1_28 ec73359_14636_1_207 ec73359_14636_1_219

@[reducible] noncomputable def ec73359_14636_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec73359_14636_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec73359_14636_1_0 ec73359_14636_1_265 ec73359_14636_1_127

@[reducible] noncomputable def ec73359_14636_1_315 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_196

@[reducible] noncomputable def ec73359_14636_1_316 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_196

@[reducible] noncomputable def ec73359_14636_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec73359_14636_1_5) :=
  ec73359_14636_1_33 ec73359_14636_1_273 ec73359_14636_1_130

@[reducible] noncomputable def ec73359_14636_1_318 :
    Nat :=
  Nat.add ec73359_14636_1_221 ec73359_14636_1_236

@[reducible] noncomputable def ec73359_14636_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec73359_14636_1_90 ec73359_14636_1_295

@[reducible] noncomputable def ec73359_14636_1_323 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_206

@[reducible] noncomputable def ec73359_14636_1_325 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_206

@[reducible] noncomputable def ec73359_14636_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec73359_14636_1_56 ec73359_14636_1_303

@[reducible] noncomputable def ec73359_14636_1_333 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_216

@[reducible] noncomputable def ec73359_14636_1_334 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_216

@[reducible] noncomputable def ec73359_14636_1_341 :
    Nat :=
  Nat.mul (nat_lit 65536) ec73359_14636_1_333

@[reducible] noncomputable def ec73359_14636_1_343 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_226

@[reducible] noncomputable def ec73359_14636_1_345 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82388) ec73359_14636_1_51 (ec73359_14636_1_309 q p)

@[reducible] noncomputable def ec73359_14636_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec73359_14636_1_38 ec73359_14636_1_314

@[reducible] noncomputable def ec73359_14636_1_352 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_226

@[reducible] noncomputable def ec73359_14636_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_52 ec73359_14636_1_207 ec73359_14636_1_249

@[reducible] noncomputable def ec73359_14636_1_358 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_231

@[reducible] noncomputable def ec73359_14636_1_359 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_231

@[reducible] noncomputable def ec73359_14636_1_360 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_239

@[reducible] noncomputable def ec73359_14636_1_361 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_239

@[reducible] noncomputable def ec73359_14636_1_362 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec73359_14636_1_359

@[reducible] noncomputable def ec73359_14636_1_363 :
    Nat :=
  Nat.add ec73359_14636_1_256 ec73359_14636_1_242

@[reducible] noncomputable def ec73359_14636_1_364 :
    Nat :=
  ec73359_14636_1_257 ec73359_14636_1_251

@[reducible] noncomputable def ec73359_14636_1_365 :
    Nat :=
  ec73359_14636_1_258 ec73359_14636_1_251

@[reducible] noncomputable def ec73359_14636_1_366 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec73359_14636_1_26) :=
  ec73359_14636_1_54 ec73359_14636_1_273 ec73359_14636_1_201

@[reducible] noncomputable def ec73359_14636_1_367 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) ec73359_14636_1_26) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_54 (ec73359_14636_1_23 q p) ec73359_14636_1_317

@[reducible] noncomputable def ec73359_14636_1_368 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec73359_14636_1_213 q p) (ec73359_14636_1_266 q p)

@[reducible] noncomputable def ec73359_14636_1_369 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73359_14636_1_368 q p)

@[reducible] noncomputable def ec73359_14636_1_371 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76756) ec73359_14636_1_30) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76756) ec73359_14636_1_30 (ec73359_14636_1_210 q p) (ec73359_14636_1_290 q p)

@[reducible] noncomputable def ec73359_14636_1_373 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec73359_14636_1_84 ec73359_14636_1_366

@[reducible] noncomputable def ec73359_14636_1_377 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_84 (ec73359_14636_1_367 q p)

@[reducible] noncomputable def ec73359_14636_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_94) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_94 ec73359_14636_1_19 ec73359_14636_1_357

@[reducible] noncomputable def ec73359_14636_1_388 :
    Nat :=
  Nat.add ec73359_14636_1_259 ec73359_14636_1_286

@[reducible] noncomputable def ec73359_14636_1_391 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76756) ec73359_14636_1_55 (ec73359_14636_1_371 q p)

@[reducible] noncomputable def ec73359_14636_1_394 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 947306716463650829867417599)) ec73359_14636_1_388

@[reducible] noncomputable def ec73359_14636_1_396 :
    Nat :=
  Nat.add ec73359_14636_1_291 ec73359_14636_1_277

@[reducible] noncomputable def ec73359_14636_1_397 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_14636_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec73359_14636_1_27 (ec73359_14636_1_266 q p) (ec73359_14636_1_276 q p)

@[reducible] noncomputable def ec73359_14636_1_398 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 285306493429052485230657535)) ec73359_14636_1_396

@[reducible] noncomputable def ec73359_14636_1_399 :
    Nat :=
  Nat.add ec73359_14636_1_288 ec73359_14636_1_294

@[reducible] noncomputable def ec73359_14636_1_400 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84948) ec73359_14636_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84948) ec73359_14636_1_60 (ec73359_14636_1_227 q p) ec73359_14636_1_313

@[reducible] noncomputable def ec73359_14636_1_401 :
    Nat :=
  Nat.add ec73359_14636_1_263 ec73359_14636_1_308

@[reducible] noncomputable def ec73359_14636_1_402 :
    Nat :=
  Nat.add ec73359_14636_1_310 ec73359_14636_1_267

@[reducible] noncomputable def ec73359_14636_1_406 :
    Nat :=
  Nat.add ec73359_14636_1_301 ec73359_14636_1_292

@[reducible] noncomputable def ec73359_14636_1_407 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec73359_14636_1_50 (ec73359_14636_1_397 q p)

@[reducible] noncomputable def ec73359_14636_1_409 :
    Nat :=
  Nat.add ec73359_14636_1_293 ec73359_14636_1_299

@[reducible] noncomputable def ec73359_14636_1_412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_132) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_132 ec73359_14636_1_21 ec73359_14636_1_385

@[reducible] noncomputable def ec73359_14636_1_413 :
    Nat :=
  ec73359_14636_1_9 ec73359_14636_1_406

@[reducible] noncomputable def ec73359_14636_1_414 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1114478489957236270432255)) ec73359_14636_1_409

@[reducible] noncomputable def ec73359_14636_1_416 :
    Nat :=
  Nat.add ec73359_14636_1_264 ec73359_14636_1_358

@[reducible] noncomputable def ec73359_14636_1_417 :
    Nat :=
  Nat.add ec73359_14636_1_304 ec73359_14636_1_300

@[reducible] noncomputable def ec73359_14636_1_420 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84948) ec73359_14636_1_102 (ec73359_14636_1_400 q p)

@[reducible] noncomputable def ec73359_14636_1_427 :
    Nat :=
  Nat.add ec73359_14636_1_362 ec73359_14636_1_264

@[reducible] noncomputable def ec73359_14636_1_428 :
    Nat :=
  ec73359_14636_1_7 ec73359_14636_1_417

@[reducible] noncomputable def ec73359_14636_1_429 :
    Nat :=
  Nat.add ec73359_14636_1_270 ec73359_14636_1_360

@[reducible] noncomputable def ec73359_14636_1_430 :
    Nat :=
  ec73359_14636_1_9 ec73359_14636_1_429

@[reducible] noncomputable def ec73359_14636_1_432 :
    Nat :=
  Nat.add ec73359_14636_1_312 ec73359_14636_1_343

@[reducible] noncomputable def ec73359_14636_1_433 :
    Nat :=
  Nat.add ec73359_14636_1_323 ec73359_14636_1_334

@[reducible] noncomputable def ec73359_14636_1_434 :
    Nat :=
  Nat.add ec73359_14636_1_298 ec73359_14636_1_364

@[reducible] noncomputable def ec73359_14636_1_435 :
    Nat :=
  Nat.add ec73359_14636_1_361 ec73359_14636_1_304

@[reducible] noncomputable def ec73359_14636_1_436 :
    Nat :=
  ec73359_14636_1_7 ec73359_14636_1_432

@[reducible] noncomputable def ec73359_14636_1_437 :
    Nat :=
  Nat.add ec73359_14636_1_325 ec73359_14636_1_352

@[reducible] noncomputable def ec73359_14636_1_438 :
    Nat :=
  ec73359_14636_1_7 ec73359_14636_1_434

@[reducible] noncomputable def ec73359_14636_1_439 :
    Nat :=
  ec73359_14636_1_9 ec73359_14636_1_435

@[reducible] noncomputable def ec73359_14636_1_440 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_164) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_164 (ec73359_14636_1_67 q p) ec73359_14636_1_412

@[reducible] noncomputable def ec73359_14636_1_441 :
    Nat :=
  ec73359_14636_1_7 ec73359_14636_1_437

@[reducible] noncomputable def ec73359_14636_1_442 :
    Nat :=
  Nat.add ec73359_14636_1_365 ec73359_14636_1_316

@[reducible] noncomputable def ec73359_14636_1_443 :
    Nat :=
  ec73359_14636_1_7 ec73359_14636_1_442

@[reducible] noncomputable def ec73359_14636_1_444 :
    Nat :=
  Nat.add ec73359_14636_1_399 ec73359_14636_1_271

@[reducible] noncomputable def ec73359_14636_1_445 :
    Nat :=
  ec73359_14636_1_9 ec73359_14636_1_444

@[reducible] noncomputable def ec73359_14636_1_446 :
    Nat :=
  Nat.add ec73359_14636_1_414 ec73359_14636_1_281

@[reducible] noncomputable def ec73359_14636_1_447 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_175) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_175 (ec73359_14636_1_23 q p) (ec73359_14636_1_440 q p)

@[reducible] noncomputable def ec73359_14636_1_448 :
    Nat :=
  Nat.add ec73359_14636_1_311 ec73359_14636_1_416

@[reducible] noncomputable def ec73359_14636_1_449 :
    Nat :=
  Nat.add ec73359_14636_1_341 ec73359_14636_1_402

@[reducible] noncomputable def ec73359_14636_1_451 :
    Nat :=
  ec73359_14636_1_8 ec73359_14636_1_448

@[reducible] noncomputable def ec73359_14636_1_452 :
    Nat :=
  ec73359_14636_1_8 ec73359_14636_1_449

@[reducible] noncomputable def ec73359_14636_1_456 :
    Nat :=
  Nat.add ec73359_14636_1_315 ec73359_14636_1_433

@[reducible] noncomputable def ec73359_14636_1_458 :
    Nat :=
  ec73359_14636_1_7 ec73359_14636_1_456

@[reducible] noncomputable def ec73359_14636_1_459 :
    Nat :=
  Nat.add ec73359_14636_1_394 ec73359_14636_1_428

@[reducible] noncomputable def ec73359_14636_1_460 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_190) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_190 (ec73359_14636_1_266 q p) (ec73359_14636_1_447 q p)

@[reducible] noncomputable def ec73359_14636_1_461 :
    Nat :=
  Nat.add ec73359_14636_1_413 ec73359_14636_1_439

@[reducible] noncomputable def ec73359_14636_1_462 :
    Nat :=
  Nat.add ec73359_14636_1_445 ec73359_14636_1_398

@[reducible] noncomputable def ec73359_14636_1_465 :
    Nat :=
  Nat.add ec73359_14636_1_436 ec73359_14636_1_430

@[reducible] noncomputable def ec73359_14636_1_468 :
    Nat :=
  Nat.add ec73359_14636_1_438 ec73359_14636_1_443

@[reducible] noncomputable def ec73359_14636_1_470 :
    Nat :=
  Nat.add ec73359_14636_1_452 ec73359_14636_1_427

@[reducible] noncomputable def ec73359_14636_1_473 :
    Nat :=
  Nat.add ec73359_14636_1_441 ec73359_14636_1_451

@[reducible] noncomputable def ec73359_14636_1_475 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_196) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_196 (ec73359_14636_1_369 q p) (ec73359_14636_1_460 q p)

@[reducible] noncomputable def ec73359_14636_1_479 :
    Nat :=
  Nat.add ec73359_14636_1_446 ec73359_14636_1_459

@[reducible] noncomputable def ec73359_14636_1_480 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_206) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_206 (ec73359_14636_1_223 q p) (ec73359_14636_1_475 q p)

@[reducible] noncomputable def ec73359_14636_1_484 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_216) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_216 (ec73359_14636_1_274 q p) (ec73359_14636_1_480 q p)

@[reducible] noncomputable def ec73359_14636_1_485 :
    Nat :=
  Nat.add ec73359_14636_1_462 ec73359_14636_1_461

@[reducible] noncomputable def ec73359_14636_1_486 :
    Nat :=
  Nat.add ec73359_14636_1_458 ec73359_14636_1_470

@[reducible] noncomputable def ec73359_14636_1_488 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_226) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_226 (ec73359_14636_1_212 q p) (ec73359_14636_1_484 q p)

@[reducible] noncomputable def ec73359_14636_1_489 :
    Nat :=
  Nat.add ec73359_14636_1_473 ec73359_14636_1_465

@[reducible] noncomputable def ec73359_14636_1_490 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_231) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_231 (ec73359_14636_1_215 q p) (ec73359_14636_1_488 q p)

@[reducible] noncomputable def ec73359_14636_1_492 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_239) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_239 ec73359_14636_1_273 (ec73359_14636_1_490 q p)

@[reducible] noncomputable def ec73359_14636_1_493 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11035981723380998668275417088) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11035981723380998668275417088) ec73359_14636_1_251) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11035981723380998668275417088) ec73359_14636_1_251 (ec73359_14636_1_14 τ) (ec73359_14636_1_492 q p)

@[reducible] noncomputable def ec73359_14636_1_497 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11035981723380998668275417088) ec73359_14636_1_255 (ec73359_14636_1_493 q p τ)

@[reducible] noncomputable def ec73359_14636_1_509 :
    Nat :=
  Nat.add ec73359_14636_1_468 ec73359_14636_1_486

@[reducible] noncomputable def ec73359_14636_1_510 :
    Nat :=
  Nat.add ec73359_14636_1_479 ec73359_14636_1_489

@[reducible] noncomputable def ec73359_14636_1_511 :
    Nat :=
  Nat.add ec73359_14636_1_485 ec73359_14636_1_509

@[reducible] noncomputable def ec73359_14636_1_663 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec73359_14636_1_368 q p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Proof
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price secant for pulse saturation

A two-cost argument. Use a conditioning probe on Y to enable
propagation and depth transfer. We probe o at a varying scale t
and use two nearby points:

* At c this is free over the conditioning probe.
* At c(1+σ) we can transmit a boosted depth to b on the target region.

The mirror budget constrains how cheaply this latter depth can be
available. By extrapolation we will get a lower bound at the
desired scale τ, hence also on the finite read cost.

See `Accounting` for controlling the two costs (of conditioning
and completion) and this extrapolation itself. Here we implement
the argument with the probe rules.
-/

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Probes

namespace Secant

variable {q : ℕ} (p : Params q)

/-! ## Probes -/

def coord (i : Fin 2) : PL := ⟨fun P => P i, by
  convert IsPL.pair ⟨PiLp.single 2 i (1 : ℝ), 0⟩ using 1
  all_goals try with_reducible_and_instances rfl
  ext; simp [EuclideanSpace.inner_single_left]⟩

def divPL (f : PL) (r : ℝ) : PL := ⟨fun P => f P / r, by
  simp only [div_eq_inv_mul]
  exact f.isPL.smul r⁻¹⟩

def taperPL (a : ℝ) (f : PL) : PL :=
  p.psiPL f ⊓ (p.B ^ 4 • ((f - PL.const (1 + a)) ⊓ (PL.const (q - a) - f))) ⊔ 0

/-- The conditioning probe `seed`, used on Y. -/
def xProfile : PL := p.c • taperPL p 0 (coord 0)

/-- Wave profile Φ used to probe the output (at varying scales).
Cut with the aperture profile F directly since we don't need
a saturation statement throughout the upper cone. -/
def wave (F : Profile) : PL :=
  F.toPL ⊓ ((p.k : ℝ) • taperPL p p.eta (divPL (coord 0) p.k))

def rhoPL : PL :=
  divPL (|coord 0| ⊔ divPL |coord 1| (p.T + 1)) p.k

/-! ## Comparing profiles to depths -/

def plus := p.c * (1 + p.sigma)

/-! ## Conditioned depths -/

end Secant

/-! ## Prices -/

open Secant
open Function (swap)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Localize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localize a high seed's first factors

Re-split each distinct shared first factor, separately in each lane.
For estimates we can simply fix a sufficiently large, polynomial, fan
parameter; the width after this step only has to be polylog in multiplicity
(note we don't change the observable, whose width must remain polylog
in **precision**).
-/

noncomputable section

/-!
## Fan for re-splitting a seed's first packet

Its middle bin isolates the open sector containing the original angle.
This serves the same purpose as the fan in "Localizing the bits" (line 8317);
the two sector cuts suffice since we also cut first along the vertical.
-/

/-!
## Separating anchor and output

Purely planar obstruction to a contribution from the discard pieces when re-splitting a
seed's bit packet, as in the argument immediately after (a:bitanchor). We measure separation
by a multiple of the linear functional `Iy.lo * s - r`, avoiding slope division in the
addition step.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
open OAI.NumberTheory.Transcendence.Tensor

variable {q M : ℝ} {Ix Iy Iw : ClockSector}

@[reducible] noncomputable def ec57982_3632_1_198 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Fin ec57982_3632_1_42 → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @WithLp.ofLp ec57982_3632_1_145 (Fin ec57982_3632_1_42 → Real) A

@[reducible] noncomputable def ec57982_3632_1_200 :
    Fin ec57982_3632_1_42 :=
  @ec57982_3632_1_81 (nat_lit 1) (@ec57982_3632_1_146 (nat_lit 1))

@[reducible] noncomputable def ec57982_3632_1_275 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_198 A ec57982_3632_1_200

@[reducible] noncomputable def ec57982_3632_1_278 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm ec57982_3632_1_145 (Fin ec57982_3632_1_42) ec57982_3632_1_84 ec57982_3632_1_57 fun (i : Fin ec57982_3632_1_42) ↦ Real.norm) A

@[reducible] noncomputable def ec57982_3632_1_279 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_198 A ec57982_3632_1_195

@[reducible] noncomputable def ec57982_3632_1_283 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_275 A)

@[reducible] noncomputable def ec57982_3632_1_286 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_279 A)

@[reducible] noncomputable def ec57982_3632_1_287 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_275 A)

@[reducible] noncomputable def ec57982_3632_1_296 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_23 (ec57982_3632_1_275 A)

@[reducible] noncomputable def ec57982_3632_1_297 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_23 (ec57982_3632_1_279 A)

@[reducible] noncomputable def ec57982_3632_1_299 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_3 (ec57982_3632_1_279 A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec57982_3632_1_300 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_3 (ec57982_3632_1_275 A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

@[reducible] noncomputable def ec57982_3632_1_304 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_296 A)

@[reducible] noncomputable def ec57982_3632_1_305 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_297 A)

@[reducible] noncomputable def ec57982_3632_1_315 :
    SeminormedAddGroup OAI.NumberTheory.Transcendence.Tensor.Plane :=
  @SeminormedAddCommGroup.toSeminormedAddGroup OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.seminormedAddCommGroup ec57982_3632_1_145 (Fin ec57982_3632_1_42) ec57982_3632_1_84 fact_one_le_two_ennreal ec57982_3632_1_57 fun (i : Fin ec57982_3632_1_42) ↦ @NonUnitalSeminormedRing.toSeminormedAddCommGroup Real (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Real (@SeminormedCommRing.toNonUnitalSeminormedCommRing Real (@NormedCommRing.toSeminormedCommRing Real Real.normedCommRing))))

@[reducible] noncomputable def ec57982_3632_1_319 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_73 (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy) (ec57982_3632_1_279 A)

@[reducible] noncomputable def ec57982_3632_1_327 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_319 Iy A)

@[reducible] noncomputable def ec57982_3632_1_331 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@SeminormedAddGroup.toNorm OAI.NumberTheory.Transcendence.Tensor.Plane ec57982_3632_1_315) A

@[reducible] noncomputable def ec57982_3632_1_340 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_331 A)

@[reducible] noncomputable def ec57982_3632_1_370 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_73 (ec57982_3632_1_173 M) (ec57982_3632_1_278 A)

@[reducible] noncomputable def ec57982_3632_1_371 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_217 M (ec57982_3632_1_275 A)

@[reducible] noncomputable def ec57982_3632_1_373 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_3632_1_371 M A)

@[reducible] noncomputable def ec57982_3632_1_376 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_371 M A)

@[reducible] noncomputable def ec57982_3632_1_377 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_0) :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_0 (ec57982_3632_1_327 Iy A) ec57982_3632_1_123

@[reducible] noncomputable def ec57982_3632_1_379 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec57982_3632_1_370 M A)

@[reducible] noncomputable def ec57982_3632_1_381 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_370 M A)

@[reducible] noncomputable def ec57982_3632_1_386 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_18 (ec57982_3632_1_370 M A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec57982_3632_1_390 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_381 M A) ec57982_3632_1_26

@[reducible] noncomputable def ec57982_3632_1_393 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_217 M (ec57982_3632_1_319 Iy A)

@[reducible] noncomputable def ec57982_3632_1_397 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_191 M) (ec57982_3632_1_340 A)

@[reducible] noncomputable def ec57982_3632_1_398 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_393 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_399 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec57982_3632_1_393 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_403 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_18 (ec57982_3632_1_393 M Iy A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec57982_3632_1_405 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec57982_3632_1_393 M Iy A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec57982_3632_1_406 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec57982_3632_1_393 M Iy A) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec57982_3632_1_418 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_73 ec57982_3632_1_187 (ec57982_3632_1_370 M A)

@[reducible] noncomputable def ec57982_3632_1_421 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_418 M A)

@[reducible] noncomputable def ec57982_3632_1_423 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_36) :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_36 ec57982_3632_1_199 (ec57982_3632_1_377 Iy A)

@[reducible] noncomputable def ec57982_3632_1_424 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec57982_3632_1_5) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_37 (ec57982_3632_1_297 A) (ec57982_3632_1_299 A)

@[reducible] noncomputable def ec57982_3632_1_425 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec57982_3632_1_5) :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_37 (ec57982_3632_1_296 A) (ec57982_3632_1_300 A)

@[reducible] noncomputable def ec57982_3632_1_428 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec57982_3632_1_319 Iy A) (ec57982_3632_1_275 A)

@[reducible] noncomputable def ec57982_3632_1_435 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_83 (ec57982_3632_1_424 A)

@[reducible] noncomputable def ec57982_3632_1_438 :
    OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_83 (ec57982_3632_1_425 A)

@[reducible] noncomputable def ec57982_3632_1_454 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_35) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_35 (ec57982_3632_1_376 M A) ec57982_3632_1_243

@[reducible] noncomputable def ec57982_3632_1_467 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_217 M (ec57982_3632_1_428 Iy A)

@[reducible] noncomputable def ec57982_3632_1_471 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_467 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_488 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_66) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_66 ec57982_3632_1_194 (ec57982_3632_1_454 M A)

@[reducible] noncomputable def ec57982_3632_1_490 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_393 M Iy A) (ec57982_3632_1_373 M A)

@[reducible] noncomputable def ec57982_3632_1_497 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_2) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec57982_3632_1_2 (ec57982_3632_1_371 M A) (ec57982_3632_1_406 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_498 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec57982_3632_1_13) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec57982_3632_1_13 (ec57982_3632_1_371 M A) (ec57982_3632_1_405 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_511 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_3632_1_19) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_43 (ec57982_3632_1_418 M A) (ec57982_3632_1_386 M A)

@[reducible] noncomputable def ec57982_3632_1_519 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_79 (ec57982_3632_1_511 M A)

@[reducible] noncomputable def ec57982_3632_1_526 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_89) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_89 (ec57982_3632_1_398 M Iy A) (ec57982_3632_1_423 Iy A)

@[reducible] noncomputable def ec57982_3632_1_537 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_3632_1_19) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_43 (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_403 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_538 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_120) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_120 ec57982_3632_1_194 (ec57982_3632_1_526 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_542 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_79 (ec57982_3632_1_537 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_546 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_44) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec57982_3632_1_44 (ec57982_3632_1_370 M A) (ec57982_3632_1_497 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_551 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_117) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_117 (ec57982_3632_1_421 M A) (ec57982_3632_1_488 M A)

@[reducible] noncomputable def ec57982_3632_1_554 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_130) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_130 ec57982_3632_1_22 (ec57982_3632_1_551 M A)

@[reducible] noncomputable def ec57982_3632_1_557 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_154) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_154 ec57982_3632_1_26 (ec57982_3632_1_554 M A)

@[reducible] noncomputable def ec57982_3632_1_558 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec57982_3632_1_33) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec57982_3632_1_33 (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_498 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_562 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec57982_3632_1_78 (ec57982_3632_1_558 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_567 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_166) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_166 ec57982_3632_1_25 (ec57982_3632_1_557 M A)

@[reducible] noncomputable def ec57982_3632_1_571 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_128) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_128 (ec57982_3632_1_421 M A) (ec57982_3632_1_538 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_573 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_90) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec57982_3632_1_90 (ec57982_3632_1_418 M A) (ec57982_3632_1_546 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_574 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_171) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_171 ec57982_3632_1_28 (ec57982_3632_1_567 M A)

@[reducible] noncomputable def ec57982_3632_1_575 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_152) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_152 ec57982_3632_1_22 (ec57982_3632_1_571 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_579 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_162) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_162 ec57982_3632_1_26 (ec57982_3632_1_575 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_581 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_170) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_170 ec57982_3632_1_25 (ec57982_3632_1_579 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_583 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_188) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_188 (ec57982_3632_1_304 A) (ec57982_3632_1_574 M A)

@[reducible] noncomputable def ec57982_3632_1_584 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_177) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_177 ec57982_3632_1_28 (ec57982_3632_1_581 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_587 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_196) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_196 (ec57982_3632_1_93 Iy) (ec57982_3632_1_584 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_589 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_116) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec57982_3632_1_116 (ec57982_3632_1_467 M Iy A) (ec57982_3632_1_573 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_590 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_197) :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_197 (ec57982_3632_1_287 A) (ec57982_3632_1_583 M A)

@[reducible] noncomputable def ec57982_3632_1_591 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_209) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_209 (ec57982_3632_1_27 Iy) (ec57982_3632_1_587 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_593 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec57982_3632_1_122 (ec57982_3632_1_589 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_607 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_215) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_215 (ec57982_3632_1_305 A) (ec57982_3632_1_591 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_609 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_207) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_207 (ec57982_3632_1_471 M Iy A) (ec57982_3632_1_590 M A)

@[reducible] noncomputable def ec57982_3632_1_610 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_222) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_222 (ec57982_3632_1_286 A) (ec57982_3632_1_607 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_612 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_214) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_214 (ec57982_3632_1_190 M) (ec57982_3632_1_609 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_615 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_224) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_224 (ec57982_3632_1_381 M A) (ec57982_3632_1_612 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_617 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_227) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_227 (ec57982_3632_1_471 M Iy A) (ec57982_3632_1_610 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_619 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_225) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_225 (ec57982_3632_1_191 M) (ec57982_3632_1_615 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_620 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_229) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_229 (ec57982_3632_1_190 M) (ec57982_3632_1_617 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_624 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_230) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_230 (ec57982_3632_1_340 A) (ec57982_3632_1_619 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_625 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_234) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_234 (ec57982_3632_1_381 M A) (ec57982_3632_1_620 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_627 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_233) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_233 (ec57982_3632_1_9 M) (ec57982_3632_1_624 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_632 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32304) ec57982_3632_1_235 (ec57982_3632_1_627 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_643 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_236) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_236 (ec57982_3632_1_191 M) (ec57982_3632_1_625 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_645 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_245) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_245 (ec57982_3632_1_340 A) (ec57982_3632_1_643 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_647 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_258) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) ec57982_3632_1_258 (ec57982_3632_1_9 M) (ec57982_3632_1_645 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_651 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231888) ec57982_3632_1_266 (ec57982_3632_1_647 M Iy A)

@[reducible] noncomputable def ec57982_3632_1_968 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_373 M A

@[reducible] noncomputable def ec57982_3632_1_972 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_418 M A

@[reducible] noncomputable def ec57982_3632_1_974 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_371 M A

@[reducible] noncomputable def ec57982_3632_1_976 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_319 Iy A

@[reducible] noncomputable def ec57982_3632_1_977 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_370 M A

@[reducible] noncomputable def ec57982_3632_1_986 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_399 M Iy A

@[reducible] noncomputable def ec57982_3632_1_988 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_393 M Iy A

@[reducible] noncomputable def ec57982_3632_1_989 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_403 M Iy A

@[reducible] noncomputable def ec57982_3632_1_990 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_2) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_497 M Iy A

@[reducible] noncomputable def ec57982_3632_1_991 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_593 M Iy A

@[reducible] noncomputable def ec57982_3632_1_992 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_562 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1014 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_405 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1022 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_467 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1028 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_44) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_546 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1031 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_542 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1039 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_976 Iy A

@[reducible] noncomputable def ec57982_3632_1_1051 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1031 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1058 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_989 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1061 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_988 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1066 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1022 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1092 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_972 M A

@[reducible] noncomputable def ec57982_3632_1_1094 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_974 M A

@[reducible] noncomputable def ec57982_3632_1_1095 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_968 M A

@[reducible] noncomputable def ec57982_3632_1_1096 :
    Real → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_977 M A

@[reducible] noncomputable def ec57982_3632_1_1101 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_988 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1102 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1014 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1105 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1022 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1110 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_992 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1111 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_991 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1113 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_2) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_990 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1116 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_986 M Iy A

@[reducible] noncomputable def ec57982_3632_1_1118 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_44) :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (A : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec57982_3632_1_1028 M Iy A

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple

/-!
## Re-splitting preserves the seed's geometric payload

The localized first factor uses only the middle piece. This is safe because the product
of any discarded piece with the anchor has spectrum missing all endpoints, by separation
(`pass_mul_y`). Cf. (a:bitanchor).
-/

/-!
## Precision for re-splitting

Numerical bounds used to strengthen a high seed's wall.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open Filter

@[reducible] noncomputable def ec57982_10032_1_0 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_5 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_10 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_17 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456790016) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 583888) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_79 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) ec57982_10032_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) ec57982_10032_1_12

@[reducible] noncomputable def ec57982_10032_1_80 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec57982_10032_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec57982_10032_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec57982_10032_1_26

@[reducible] noncomputable def ec57982_10032_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec57982_10032_1_22

@[reducible] noncomputable def ec57982_10032_1_89 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) ec57982_10032_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) ec57982_10032_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) ec57982_10032_1_25

@[reducible] noncomputable def ec57982_10032_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) ec57982_10032_1_23

@[reducible] noncomputable def ec57982_10032_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_3

@[reducible] noncomputable def ec57982_10032_1_92 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) ec57982_10032_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec57982_10032_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) ec57982_10032_1_22

@[reducible] noncomputable def ec57982_10032_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_52

@[reducible] noncomputable def ec57982_10032_1_97 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) ec57982_10032_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) ec57982_10032_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) ec57982_10032_1_37

@[reducible] noncomputable def ec57982_10032_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec57982_10032_1_8

@[reducible] noncomputable def ec57982_10032_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec57982_10032_1_35

@[reducible] noncomputable def ec57982_10032_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456790016) ec57982_10032_1_36

@[reducible] noncomputable def ec57982_10032_1_103 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec57982_10032_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec57982_10032_1_47

@[reducible] noncomputable def ec57982_10032_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_12

@[reducible] noncomputable def ec57982_10032_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec57982_10032_1_26

@[reducible] noncomputable def ec57982_10032_1_107 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) ec57982_10032_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) ec57982_10032_1_23

@[reducible] noncomputable def ec57982_10032_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) ec57982_10032_1_37

@[reducible] noncomputable def ec57982_10032_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec57982_10032_1_43

@[reducible] noncomputable def ec57982_10032_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_19

@[reducible] noncomputable def ec57982_10032_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) ec57982_10032_1_53

@[reducible] noncomputable def ec57982_10032_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec57982_10032_1_47

@[reducible] noncomputable def ec57982_10032_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_59

@[reducible] noncomputable def ec57982_10032_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_65

@[reducible] noncomputable def ec57982_10032_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412) ec57982_10032_1_18

@[reducible] noncomputable def ec57982_10032_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 583888) ec57982_10032_1_63

@[reducible] noncomputable def ec57982_10032_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec57982_10032_1_62

@[reducible] noncomputable def ec57982_10032_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_27

@[reducible] noncomputable def ec57982_10032_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_21

@[reducible] noncomputable def ec57982_10032_1_134 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec57982_10032_1_19

@[reducible] noncomputable def ec57982_10032_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_1

@[reducible] noncomputable def ec57982_10032_1_137 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec57982_10032_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec57982_10032_1_8

@[reducible] noncomputable def ec57982_10032_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) ec57982_10032_1_25

@[reducible] noncomputable def ec57982_10032_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90

@[reducible] noncomputable def ec57982_10032_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) ec57982_10032_1_108

@[reducible] noncomputable def ec57982_10032_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_121

@[reducible] noncomputable def ec57982_10032_1_185 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) ec57982_10032_1_108 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) ec57982_10032_1_108) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) ec57982_10032_1_108

@[reducible] noncomputable def ec57982_10032_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_130

@[reducible] noncomputable def ec57982_10032_1_188 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_110) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec57982_10032_1_110

@[reducible] noncomputable def ec57982_10032_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456790016) ec57982_10032_1_101

@[reducible] noncomputable def ec57982_10032_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98

@[reducible] noncomputable def ec57982_10032_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_135

@[reducible] noncomputable def ec57982_10032_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_91

@[reducible] noncomputable def ec57982_10032_1_200 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec57982_10032_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec57982_10032_1_109) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec57982_10032_1_109

@[reducible] noncomputable def ec57982_10032_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 583888) ec57982_10032_1_125

@[reducible] noncomputable def ec57982_10032_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_128

@[reducible] noncomputable def ec57982_10032_1_208 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) ec57982_10032_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) ec57982_10032_1_139) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) ec57982_10032_1_139

@[reducible] noncomputable def ec57982_10032_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec57982_10032_1_100

@[reducible] noncomputable def ec57982_10032_1_213 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) ec57982_10032_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec57982_10032_1_85) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) ec57982_10032_1_85

@[reducible] noncomputable def ec57982_10032_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_104

@[reducible] noncomputable def ec57982_10032_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) ec57982_10032_1_139

@[reducible] noncomputable def ec57982_10032_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_95

@[reducible] noncomputable def ec57982_10032_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec57982_10032_1_85

@[reducible] noncomputable def ec57982_10032_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec57982_10032_1_126

@[reducible] noncomputable def ec57982_10032_1_228 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec57982_10032_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec57982_10032_1_106) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) ec57982_10032_1_106

@[reducible] noncomputable def ec57982_10032_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_118

@[reducible] noncomputable def ec57982_10032_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec57982_10032_1_106

@[reducible] noncomputable def ec57982_10032_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_110

@[reducible] noncomputable def ec57982_10032_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec57982_10032_1_109

@[reducible] noncomputable def ec57982_10032_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114

@[reducible] noncomputable def ec57982_10032_1_241 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) ec57982_10032_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) ec57982_10032_1_104

@[reducible] noncomputable def ec57982_10032_1_272 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_189

@[reducible] noncomputable def ec57982_10032_1_278 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_201

@[reducible] noncomputable def ec57982_10032_1_281 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_189

@[reducible] noncomputable def ec57982_10032_1_295 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_201

@[reducible] noncomputable def ec57982_10032_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_187

@[reducible] noncomputable def ec57982_10032_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_194

@[reducible] noncomputable def ec57982_10032_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) ec57982_10032_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173

@[reducible] noncomputable def ec57982_10032_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_203

@[reducible] noncomputable def ec57982_10032_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_216

@[reducible] noncomputable def ec57982_10032_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_229

@[reducible] noncomputable def ec57982_10032_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_183

@[reducible] noncomputable def ec57982_10032_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec57982_10032_1_210

@[reducible] noncomputable def ec57982_10032_1_350 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) ec57982_10032_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3602852213686272404) ec57982_10032_1_221

@[reducible] noncomputable def ec57982_10032_1_353 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) ec57982_10032_1_216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_216) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) ec57982_10032_1_216

@[reducible] noncomputable def ec57982_10032_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237

@[reducible] noncomputable def ec57982_10032_1_371 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec57982_10032_1_238 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec57982_10032_1_238

@[reducible] noncomputable def ec57982_10032_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_196

@[reducible] noncomputable def ec57982_10032_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) ec57982_10032_1_223 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223

@[reducible] noncomputable def ec57982_10032_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec57982_10032_1_226

@[reducible] noncomputable def ec57982_10032_1_379 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec57982_10032_1_230 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230

@[reducible] noncomputable def ec57982_10032_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_222

@[reducible] noncomputable def ec57982_10032_1_385 :
    Nat :=
  ec57982_10032_1_272 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_405 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_345

@[reducible] noncomputable def ec57982_10032_1_408 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_345

@[reducible] noncomputable def ec57982_10032_1_413 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_378

@[reducible] noncomputable def ec57982_10032_1_416 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_378

@[reducible] noncomputable def ec57982_10032_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 594211596649183559567831728128))

@[reducible] noncomputable def ec57982_10032_1_420 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 583888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 583888) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 583888) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 583888))

@[reducible] noncomputable def ec57982_10032_1_422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25725935907376086734344847660))

@[reducible] noncomputable def ec57982_10032_1_426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22136092888451461957200))

@[reducible] noncomputable def ec57982_10032_1_427 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388616) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388616) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388616))

@[reducible] noncomputable def ec57982_10032_1_428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3087112972967917062927858926368))

@[reducible] noncomputable def ec57982_10032_1_433 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec57982_10032_1_434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5404322988844646812))

@[reducible] noncomputable def ec57982_10032_1_436 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3602852213686272404))

@[reducible] noncomputable def ec57982_10032_1_439 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 412))

@[reducible] noncomputable def ec57982_10032_1_443 :
    Nat :=
  ec57982_10032_1_281 ec57982_10032_1_36

@[reducible] noncomputable def ec57982_10032_1_444 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 832) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 832) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 832))

@[reducible] noncomputable def ec57982_10032_1_446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19410000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19410000) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19410000))

@[reducible] noncomputable def ec57982_10032_1_450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_372

@[reducible] noncomputable def ec57982_10032_1_452 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456))

@[reducible] noncomputable def ec57982_10032_1_453 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24178147457411109320720384))

@[reducible] noncomputable def ec57982_10032_1_454 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3242593793306788828))

@[reducible] noncomputable def ec57982_10032_1_455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_340

@[reducible] noncomputable def ec57982_10032_1_456 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2161711328211763444))

@[reducible] noncomputable def ec57982_10032_1_458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec57982_10032_1_461 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec57982_10032_1_467 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829630672900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829630672900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829630672900) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 377786436281829630672900))

@[reducible] noncomputable def ec57982_10032_1_469 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036))

@[reducible] noncomputable def ec57982_10032_1_470 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 909112216350201139450348900))

@[reducible] noncomputable def ec57982_10032_1_472 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5764563541898035212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5764563541898035212) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5764563541898035212))

@[reducible] noncomputable def ec57982_10032_1_478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec57982_10032_1_481 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec57982_10032_1_0 ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec57982_10032_1_485 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419103236400))

@[reducible] noncomputable def ec57982_10032_1_488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635653632) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 377786436281829635653632))

@[reducible] noncomputable def ec57982_10032_1_489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) ec57982_10032_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335

@[reducible] noncomputable def ec57982_10032_1_490 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_332

@[reducible] noncomputable def ec57982_10032_1_491 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172))

@[reducible] noncomputable def ec57982_10032_1_493 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec57982_10032_1_498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) (nat_lit 1)) :=
  ec57982_10032_1_5 ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862732))

@[reducible] noncomputable def ec57982_10032_1_500 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635129348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635129348) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635129348) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 377786436281829635129348))

@[reducible] noncomputable def ec57982_10032_1_501 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456790016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456790016) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456790016) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5456790016))

@[reducible] noncomputable def ec57982_10032_1_502 :
    Nat :=
  ec57982_10032_1_408 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_323

@[reducible] noncomputable def ec57982_10032_1_511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 384371280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 384371280) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 384371280))

@[reducible] noncomputable def ec57982_10032_1_517 :
    Nat :=
  ec57982_10032_1_416 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_519 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec57982_10032_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_319

@[reducible] noncomputable def ec57982_10032_1_526 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_344

@[reducible] noncomputable def ec57982_10032_1_529 :
    Nat :=
  ec57982_10032_1_295 ec57982_10032_1_63

@[reducible] noncomputable def ec57982_10032_1_536 :
    Nat :=
  Nat.mul (nat_lit 1173) ec57982_10032_1_385

@[reducible] noncomputable def ec57982_10032_1_537 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_383

@[reducible] noncomputable def ec57982_10032_1_552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_490

@[reducible] noncomputable def ec57982_10032_1_553 :
    Nat :=
  Nat.mul (nat_lit 4) ec57982_10032_1_529

@[reducible] noncomputable def ec57982_10032_1_564 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec57982_10032_1_517

@[reducible] noncomputable def ec57982_10032_1_582 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_455

@[reducible] noncomputable def ec57982_10032_1_588 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_526

@[reducible] noncomputable def ec57982_10032_1_589 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_520

@[reducible] noncomputable def ec57982_10032_1_591 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_506

@[reducible] noncomputable def ec57982_10032_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_450

@[reducible] noncomputable def ec57982_10032_1_602 :
    Nat :=
  ec57982_10032_1_278 ec57982_10032_1_125

@[reducible] noncomputable def ec57982_10032_1_604 :
    Nat :=
  ec57982_10032_1_272 ec57982_10032_1_101

@[reducible] noncomputable def ec57982_10032_1_611 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_537

@[reducible] noncomputable def ec57982_10032_1_625 :
    Nat :=
  ec57982_10032_1_281 ec57982_10032_1_101

@[reducible] noncomputable def ec57982_10032_1_638 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_611

@[reducible] noncomputable def ec57982_10032_1_643 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_589

@[reducible] noncomputable def ec57982_10032_1_644 :
    Nat :=
  Nat.mul (nat_lit 128) ec57982_10032_1_625

@[reducible] noncomputable def ec57982_10032_1_645 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_604

@[reducible] noncomputable def ec57982_10032_1_659 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_552

@[reducible] noncomputable def ec57982_10032_1_660 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_591

@[reducible] noncomputable def ec57982_10032_1_661 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_598

@[reducible] noncomputable def ec57982_10032_1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_582

@[reducible] noncomputable def ec57982_10032_1_678 :
    Nat :=
  ec57982_10032_1_405 ec57982_10032_1_100

@[reducible] noncomputable def ec57982_10032_1_680 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_588

@[reducible] noncomputable def ec57982_10032_1_681 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_665

@[reducible] noncomputable def ec57982_10032_1_693 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_659

@[reducible] noncomputable def ec57982_10032_1_694 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_10032_1_678

@[reducible] noncomputable def ec57982_10032_1_695 :
    Nat :=
  ec57982_10032_1_413 ec57982_10032_1_226

@[reducible] noncomputable def ec57982_10032_1_701 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_643

@[reducible] noncomputable def ec57982_10032_1_712 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_638

@[reducible] noncomputable def ec57982_10032_1_717 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_661

@[reducible] noncomputable def ec57982_10032_1_719 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_660

@[reducible] noncomputable def ec57982_10032_1_720 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_680

@[reducible] noncomputable def ec57982_10032_1_738 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_719

@[reducible] noncomputable def ec57982_10032_1_748 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_701

@[reducible] noncomputable def ec57982_10032_1_755 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_720

@[reducible] noncomputable def ec57982_10032_1_762 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_693

@[reducible] noncomputable def ec57982_10032_1_764 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_712

@[reducible] noncomputable def ec57982_10032_1_766 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_738

@[reducible] noncomputable def ec57982_10032_1_767 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 412) ec57982_10032_1_18) :=
  fun (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 412) ec57982_10032_1_18 (ec57982_10032_1_78 C) ec57982_10032_1_439

@[reducible] noncomputable def ec57982_10032_1_770 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 832) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) ec57982_10032_1_54) :=
  fun (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 832) ec57982_10032_1_54 (ec57982_10032_1_78 C) ec57982_10032_1_444

@[reducible] noncomputable def ec57982_10032_1_772 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19410000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) ec57982_10032_1_53) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19410000) ec57982_10032_1_53 ec57982_10032_1_75 ec57982_10032_1_446

@[reducible] noncomputable def ec57982_10032_1_773 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_762

@[reducible] noncomputable def ec57982_10032_1_776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 583888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 583888) ec57982_10032_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 583888) ec57982_10032_1_63 ec57982_10032_1_73 ec57982_10032_1_420

@[reducible] noncomputable def ec57982_10032_1_792 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_755

@[reducible] noncomputable def ec57982_10032_1_799 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_764

@[reducible] noncomputable def ec57982_10032_1_800 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_748

@[reducible] noncomputable def ec57982_10032_1_834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_792

@[reducible] noncomputable def ec57982_10032_1_849 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_799

@[reducible] noncomputable def ec57982_10032_1_854 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_800

@[reducible] noncomputable def ec57982_10032_1_860 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec57982_10032_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec57982_10032_1_62 ec57982_10032_1_274 ec57982_10032_1_519

@[reducible] noncomputable def ec57982_10032_1_861 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec57982_10032_1_47) :=
  ec57982_10032_1_103 ec57982_10032_1_288 ec57982_10032_1_478

@[reducible] noncomputable def ec57982_10032_1_862 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 384371280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) ec57982_10032_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 384371280) ec57982_10032_1_4 ec57982_10032_1_274 ec57982_10032_1_511

@[reducible] noncomputable def ec57982_10032_1_864 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_65 ec57982_10032_1_274 ec57982_10032_1_470

@[reducible] noncomputable def ec57982_10032_1_883 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_849

@[reducible] noncomputable def ec57982_10032_1_885 :
    Nat :=
  ec57982_10032_1_766 ec57982_10032_1_135

@[reducible] noncomputable def ec57982_10032_1_906 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_854

@[reducible] noncomputable def ec57982_10032_1_907 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_834

@[reducible] noncomputable def ec57982_10032_1_926 :
    Nat :=
  Nat.add ec57982_10032_1_536 ec57982_10032_1_644

@[reducible] noncomputable def ec57982_10032_1_927 :
    Nat :=
  Nat.add ec57982_10032_1_553 ec57982_10032_1_602

@[reducible] noncomputable def ec57982_10032_1_934 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 412) ec57982_10032_1_124 (ec57982_10032_1_767 C)

@[reducible] noncomputable def ec57982_10032_1_943 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_906

@[reducible] noncomputable def ec57982_10032_1_948 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_885

@[reducible] noncomputable def ec57982_10032_1_949 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_907

@[reducible] noncomputable def ec57982_10032_1_956 :
    Nat :=
  Nat.add ec57982_10032_1_645 ec57982_10032_1_443

@[reducible] noncomputable def ec57982_10032_1_958 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_883

@[reducible] noncomputable def ec57982_10032_1_983 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_943

@[reducible] noncomputable def ec57982_10032_1_994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_958

@[reducible] noncomputable def ec57982_10032_1_1000 :
    Nat :=
  Nat.add ec57982_10032_1_694 ec57982_10032_1_502

@[reducible] noncomputable def ec57982_10032_1_1002 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_949

@[reducible] noncomputable def ec57982_10032_1_1003 :
    Nat :=
  ec57982_10032_1_773 ec57982_10032_1_332

@[reducible] noncomputable def ec57982_10032_1_1004 :
    Nat :=
  ec57982_10032_1_681 ec57982_10032_1_582

@[reducible] noncomputable def ec57982_10032_1_1005 :
    Nat :=
  ec57982_10032_1_64 ec57982_10032_1_927

@[reducible] noncomputable def ec57982_10032_1_1006 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_948

@[reducible] noncomputable def ec57982_10032_1_1007 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_983

@[reducible] noncomputable def ec57982_10032_1_1008 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec57982_10032_1_956

@[reducible] noncomputable def ec57982_10032_1_1009 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1002

@[reducible] noncomputable def ec57982_10032_1_1010 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_983

@[reducible] noncomputable def ec57982_10032_1_1011 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1002

@[reducible] noncomputable def ec57982_10032_1_1013 :
    Nat :=
  ec57982_10032_1_2 ec57982_10032_1_926

@[reducible] noncomputable def ec57982_10032_1_1014 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec57982_10032_1_240 ec57982_10032_1_861

@[reducible] noncomputable def ec57982_10032_1_1016 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19410000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) ec57982_10032_1_111) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19410000) ec57982_10032_1_111 ec57982_10032_1_72 ec57982_10032_1_772

@[reducible] noncomputable def ec57982_10032_1_1017 :
    Nat :=
  Nat.add ec57982_10032_1_564 ec57982_10032_1_695

@[reducible] noncomputable def ec57982_10032_1_1018 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_994

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

/-! ## Production of localized seeds -/
end
end


