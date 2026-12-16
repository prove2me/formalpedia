-- Prove2me | Definitions.hex_3c.hex_a3.Def_OAIQ846ER023
-- name    : OAIQ846ER023
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:57:33.769195+00:00
-- url     : https://prove2.me/theorems/3ca3ad81-5a81-5d40-a8ad-4ac3db1612c5
-- title:
--   Definitions bundle OAIQ846ER023 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2963 declarations of OpenAI's Lean: 2956 definitions, 1 inductive type or structure and 6 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_130`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_133`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_147`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_155`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_169`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_175`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_177`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_180`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_184`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_186`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_187`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_189`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_190`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_192`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_193`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_196`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_197`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_199`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_200`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_205`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_339`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_341`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_342`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_43`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_44`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_46`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_50`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_54`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_85`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3315_1_88`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_0`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_100`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_101`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_102`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_103`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_104`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_105`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_106`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_107`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple.ec57982_3632_1_108` and 2917 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Resonance_Construct_Pulse`, `ExtendedRiemannHypothesis_Resonance_Secant_Accounting`, `ExtendedRiemannHypothesis_Resonance_Secant_Budget`, `ExtendedRiemannHypothesis_Resonance_Seed_Extract`, `ExtendedRiemannHypothesis_Resonance_Seed_Localize`, `ExtendedRiemannHypothesis_Resonance_Tangent_Locate`, `ExtendedRiemannHypothesis_Resonance_Tangent_Multiply`, `ExtendedRiemannHypothesis_Resonance_Tangent_Zones`, `Transcendence_Arith_Adele_Ideal`, `Transcendence_Arith_Artin_BrauerGalois`, `Transcendence_Arith_Thesis_Continuation`, `Transcendence_Arith_Thesis_Nonvanishing`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_GrammarExpand`.
--
--   **Imports.** It imports the bundles `OAIQ846ER005`, `OAIQ846ER006`, `OAIQ846ER007`, `OAIQ846ER008`, `OAIQ846ER009`, `OAIQ846ER010` and `OAIQ846ER012` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER033` and `OAIQ846ER034`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.ec57982_10032_1_3445_q846`, `ec4519_5863_1_215_q846`, `ec4519_5863_1_217_q846`, `ec4519_5863_1_218_q846`, `ec4519_5863_1_220_q846`, `ec4519_5863_1_221_q846`, `ec4519_5863_1_222_q846`, `ec4519_5863_1_237_q846`, `ec4519_5863_1_239_q846`, `ec4519_5863_1_241_q846`, `ec4519_5863_1_242_q846`, `ec4519_5863_1_243_q846`, `ec4519_5863_1_244_q846`, `ec4519_5863_1_245_q846`, `ec4519_5863_1_246_q846`, `ec4519_5863_1_247_q846`, `ec4519_5863_1_248_q846`, `ec4519_5863_1_250_q846`, `ec4519_5863_1_252_q846`, `ec4519_5863_1_253_q846`, `ec4519_5863_1_254_q846`, `ec4519_5863_1_260_q846`, `ec4519_5863_1_262_q846`, `ec4519_5863_1_263_q846`, `ec4519_5863_1_264_q846`, `ec4519_5863_1_265_q846`, `ec4519_5863_1_266_q846`, `ec4519_5863_1_267_q846` and `ec4519_5863_1_268_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Extract.pass_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Retain.toClock_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Context.slope_tight_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_band_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.digits_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep_q846`, `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep_q846`, `ec4519_5863_1_215_q846`, `ec4519_5863_1_217_q846`, `ec4519_5863_1_218_q846`, `ec4519_5863_1_220_q846`, `ec4519_5863_1_221_q846`, `ec4519_5863_1_222_q846`, `ec4519_5863_1_237_q846`, `ec4519_5863_1_239_q846`, `ec4519_5863_1_241_q846`, `ec4519_5863_1_242_q846`, `ec4519_5863_1_243_q846`, `ec4519_5863_1_244_q846`, `ec4519_5863_1_245_q846`, `ec4519_5863_1_246_q846`, `ec4519_5863_1_247_q846`, `ec4519_5863_1_248_q846`, `ec4519_5863_1_250_q846`, `ec4519_5863_1_252_q846`, `ec4519_5863_1_253_q846`, `ec4519_5863_1_254_q846`, `ec4519_5863_1_260_q846`, `ec4519_5863_1_262_q846`, `ec4519_5863_1_263_q846`, `ec4519_5863_1_264_q846`, `ec4519_5863_1_265_q846`, `ec4519_5863_1_266_q846`, `ec4519_5863_1_267_q846`, `ec4519_5863_1_268_q846` and `ec4519_5863_1_269_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.FundamentalDomain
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UnitInterval
import Definitions.hex_3a.hex_dc.Def_OAIQ846ER005
import Definitions.hex_d7.hex_26.Def_OAIQ846ER006
import Definitions.hex_db.hex_5d.Def_OAIQ846ER007
import Definitions.hex_1b.hex_51.Def_OAIQ846ER008
import Definitions.hex_b0.hex_49.Def_OAIQ846ER009
import Definitions.hex_0d.hex_d3.Def_OAIQ846ER010
import Definitions.hex_84.hex_53.Def_OAIQ846ER012

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Construct_Pulse
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the filtered multiplication circuit

This proves the construction step of the pulse theorem
(`Construction`), using the integer split theorem.
See "The circuit" and t:born. We follow the algorithm and reason
compositionally about birth cost using `Birth.Can`. In particular,
the results of earlier steps are available at all later stages of
the construction.

Order:

* Set up budgets for log widths and birth errors.
* Derive vector fan and gap split rules (`Toolkit`).
* Construct a branch with small-width factor packets, then the
  two-branch multiplication step (`fork`).
* Iterate, bounding log widths linearly in degree times `log⁴ B`.

We need just two copies of the computation: lead and full (rather
than operating coefficientwise on polynomials). They are run as
a single circuit over the product ring. In particular, the two
have common geometry.
-/

noncomputable section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build

/-!
### Budgets for the circuit construction

We use **integer** budgets for log widths: one unit is
`(log B)⁴ / 10`, enough to cover a split (fan or gap), a sum
over all bins, or a subtraction. This gives simple width
bookkeeping as we follow the pulse algorithm; ten units per
stage suffice.

Similarly `fee` is our unit for birth error, namely the allowance
for one gap split on a paired signal (`2n` scalars). A fee also
suffices for all fan splits of a branch. Thus a stage incurs
at most three fees.
-/

section

variable {q : ℕ} (p : Params q)

variable {p}

namespace Room

@[reducible] noncomputable def _root_.ec51394_2693_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 397436) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2693_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2693_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 397436) ec51394_2693_1_0

@[reducible] noncomputable def _root_.ec51394_2693_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) ec51394_2693_1_3

@[reducible] noncomputable def _root_.ec51394_2693_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 397436) ec51394_2693_1_12

@[reducible] noncomputable def _root_.ec51394_2693_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 397436) ec51394_2693_1_23

@[reducible] noncomputable def _root_.ec51394_2693_1_33 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 397436) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 397436) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) (nat_lit 1) ec51394_2693_1_9 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 397436))

@[reducible] noncomputable def _root_.ec51394_2693_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) (nat_lit 1) ec51394_2693_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004))

@[reducible] noncomputable def _root_.ec51394_2693_1_47 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 397436) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 397436) ec51394_2693_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_0 ec51394_2693_1_16 ec51394_2693_1_33

@[reducible] noncomputable def _root_.ec51394_2693_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 397436) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 397436) ec51394_2693_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_12 ec51394_2693_1_8 ec51394_2693_1_47

@[reducible] noncomputable def _root_.ec51394_2693_1_85 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 397436) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 397436) ec51394_2693_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_23 ec51394_2693_1_10 ec51394_2693_1_61

@[reducible] noncomputable def _root_.ec51394_2693_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) ec51394_2693_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) ec51394_2693_1_3 ec51394_2693_1_72 ec51394_2693_1_35

@[reducible] noncomputable def _root_.ec51394_2693_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_2693_1_15 ec51394_2693_1_94

@[reducible] noncomputable def _root_.ec51394_2693_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 397436) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 397436) ec51394_2693_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 397436) ec51394_2693_1_27 ec51394_2693_1_49 ec51394_2693_1_85

@[reducible] noncomputable def _root_.ec51394_2794_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93145720) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_16 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23568) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147320) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116738680) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec51394_2794_1_7

@[reducible] noncomputable def _root_.ec51394_2794_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_11

@[reducible] noncomputable def _root_.ec51394_2794_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) ec51394_2794_1_40

@[reducible] noncomputable def _root_.ec51394_2794_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec51394_2794_1_25

@[reducible] noncomputable def _root_.ec51394_2794_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec51394_2794_1_44

@[reducible] noncomputable def _root_.ec51394_2794_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) ec51394_2794_1_12

@[reducible] noncomputable def _root_.ec51394_2794_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116738680) ec51394_2794_1_43

@[reducible] noncomputable def _root_.ec51394_2794_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) ec51394_2794_1_1

@[reducible] noncomputable def _root_.ec51394_2794_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23568) ec51394_2794_1_27

@[reducible] noncomputable def _root_.ec51394_2794_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93145720) ec51394_2794_1_9

@[reducible] noncomputable def _root_.ec51394_2794_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_2794_1_42

@[reducible] noncomputable def _root_.ec51394_2794_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_2794_1_33

@[reducible] noncomputable def _root_.ec51394_2794_1_99 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_2794_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_2794_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) ec51394_2794_1_33

@[reducible] noncomputable def _root_.ec51394_2794_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147320) ec51394_2794_1_30

@[reducible] noncomputable def _root_.ec51394_2794_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) ec51394_2794_1_18

@[reducible] noncomputable def _root_.ec51394_2794_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec51394_2794_1_41

@[reducible] noncomputable def _root_.ec51394_2794_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_2794_1_54

@[reducible] noncomputable def _root_.ec51394_2794_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec51394_2794_1_55

@[reducible] noncomputable def _root_.ec51394_2794_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec51394_2794_1_79

@[reducible] noncomputable def _root_.ec51394_2794_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_2794_1_110

@[reducible] noncomputable def _root_.ec51394_2794_1_150 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_2794_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_2794_1_98) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) ec51394_2794_1_98

@[reducible] noncomputable def _root_.ec51394_2794_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_69

@[reducible] noncomputable def _root_.ec51394_2794_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec51394_2794_1_67

@[reducible] noncomputable def _root_.ec51394_2794_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) ec51394_2794_1_80

@[reducible] noncomputable def _root_.ec51394_2794_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23568) ec51394_2794_1_89

@[reducible] noncomputable def _root_.ec51394_2794_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec51394_2794_1_107

@[reducible] noncomputable def _root_.ec51394_2794_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_2794_1_97

@[reducible] noncomputable def _root_.ec51394_2794_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec51394_2794_1_77

@[reducible] noncomputable def _root_.ec51394_2794_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) ec51394_2794_1_105

@[reducible] noncomputable def _root_.ec51394_2794_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_2794_1_98

@[reducible] noncomputable def _root_.ec51394_2794_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) ec51394_2794_1_75

@[reducible] noncomputable def _root_.ec51394_2794_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_2794_1_181

@[reducible] noncomputable def _root_.ec51394_2794_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_2794_1_149

@[reducible] noncomputable def _root_.ec51394_2794_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_2794_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_2794_1_186

@[reducible] noncomputable def _root_.ec51394_2794_1_298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def _root_.ec51394_2794_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096))

@[reducible] noncomputable def _root_.ec51394_2794_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) ec51394_2794_1_191

@[reducible] noncomputable def _root_.ec51394_2794_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def _root_.ec51394_2794_1_329 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78376) (nat_lit 1) ec51394_2794_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78376))

@[reducible] noncomputable def _root_.ec51394_2794_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_152

@[reducible] noncomputable def _root_.ec51394_2794_1_374 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8796093024708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8796093024708) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8796093024708) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8796093024708))

@[reducible] noncomputable def _root_.ec51394_2794_1_380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 93145720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93145720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93145720) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 93145720))

@[reducible] noncomputable def _root_.ec51394_2794_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132460) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132460) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132460))

@[reducible] noncomputable def _root_.ec51394_2794_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_343

@[reducible] noncomputable def _root_.ec51394_2794_1_388 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18014398509501988) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18014398509501988) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18014398509501988) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18014398509501988))

@[reducible] noncomputable def _root_.ec51394_2794_1_389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12503040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12503040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12503040) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12503040))

@[reducible] noncomputable def _root_.ec51394_2794_1_394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45056) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45056) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45056))

@[reducible] noncomputable def _root_.ec51394_2794_1_402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5069068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5069068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5069068) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5069068))

@[reducible] noncomputable def _root_.ec51394_2794_1_403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

@[reducible] noncomputable def _root_.ec51394_2794_1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004))

@[reducible] noncomputable def _root_.ec51394_2794_1_408 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def _root_.ec51394_2794_1_411 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3938572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3938572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3938572) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3938572))

@[reducible] noncomputable def _root_.ec51394_2794_1_417 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) (nat_lit 1)) :=
  ec51394_2794_1_16 ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5204))

@[reducible] noncomputable def _root_.ec51394_2794_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23568) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23568) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23568) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23568))

@[reducible] noncomputable def _root_.ec51394_2794_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2251799813687748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2251799813687748) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2251799813687748) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2251799813687748))

@[reducible] noncomputable def _root_.ec51394_2794_1_423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18130000))

@[reducible] noncomputable def _root_.ec51394_2794_1_428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70368744197668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70368744197668) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70368744197668) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70368744197668))

@[reducible] noncomputable def _root_.ec51394_2794_1_429 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4904172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4904172))

@[reducible] noncomputable def _root_.ec51394_2794_1_438 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28323840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28323840) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28323840) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28323840))

@[reducible] noncomputable def _root_.ec51394_2794_1_443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1116576))

@[reducible] noncomputable def _root_.ec51394_2794_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def _root_.ec51394_2794_1_448 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2825684480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2825684480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2825684480) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2825684480))

@[reducible] noncomputable def _root_.ec51394_2794_1_451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116738680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116738680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116738680) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116738680))

@[reducible] noncomputable def _root_.ec51394_2794_1_457 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3549201920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3549201920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3549201920) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3549201920))

@[reducible] noncomputable def _root_.ec51394_2794_1_459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20048) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20048))

@[reducible] noncomputable def _root_.ec51394_2794_1_460 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484871680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484871680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484871680) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 484871680))

@[reducible] noncomputable def _root_.ec51394_2794_1_461 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 747372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 747372) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 747372) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 747372))

@[reducible] noncomputable def _root_.ec51394_2794_1_463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147320) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147320) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3147320))

@[reducible] noncomputable def _root_.ec51394_2794_1_475 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4363932) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4363932) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4363932) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4363932))

@[reducible] noncomputable def _root_.ec51394_2794_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5494428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5494428) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5494428) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5494428))

@[reducible] noncomputable def _root_.ec51394_2794_1_478 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29441003541640464863232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29441003541640464863232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29441003541640464863232) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29441003541640464863232))

@[reducible] noncomputable def _root_.ec51394_2794_1_496 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36224) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36224))

@[reducible] noncomputable def _root_.ec51394_2794_1_499 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44308))

@[reducible] noncomputable def _root_.ec51394_2794_1_502 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22671360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22671360) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22671360) (nat_lit 1) ec51394_2794_1_139 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22671360))

@[reducible] noncomputable def _root_.ec51394_2794_1_572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_386

@[reducible] noncomputable def _root_.ec51394_2794_1_760 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) ec51394_2794_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) ec51394_2794_1_12 ec51394_2794_1_58 ec51394_2794_1_499

@[reducible] noncomputable def _root_.ec51394_2794_1_761 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) ec51394_2794_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78376) ec51394_2794_1_40 ec51394_2794_1_139 ec51394_2794_1_329

@[reducible] noncomputable def _root_.ec51394_2794_1_762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec51394_2794_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec51394_2794_1_41 ec51394_2794_1_139 ec51394_2794_1_298

@[reducible] noncomputable def _root_.ec51394_2794_1_763 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4904172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_11 ec51394_2794_1_65 ec51394_2794_1_429

@[reducible] noncomputable def _root_.ec51394_2794_1_764 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec51394_2794_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec51394_2794_1_44 ec51394_2794_1_139 ec51394_2794_1_317

@[reducible] noncomputable def _root_.ec51394_2794_1_765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23568) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23568) ec51394_2794_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23568) ec51394_2794_1_27 ec51394_2794_1_64 ec51394_2794_1_418

@[reducible] noncomputable def _root_.ec51394_2794_1_766 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_2794_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec51394_2794_1_42 ec51394_2794_1_139 ec51394_2794_1_310

@[reducible] noncomputable def _root_.ec51394_2794_1_767 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) ec51394_2794_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) ec51394_2794_1_18 ec51394_2794_1_66 ec51394_2794_1_443

@[reducible] noncomputable def _root_.ec51394_2794_1_768 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_2794_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) ec51394_2794_1_54 ec51394_2794_1_65 ec51394_2794_1_423

@[reducible] noncomputable def _root_.ec51394_2794_1_790 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 93145720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93145720) ec51394_2794_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93145720) ec51394_2794_1_9 ec51394_2794_1_225 ec51394_2794_1_380

@[reducible] noncomputable def _root_.ec51394_2794_1_791 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147320) ec51394_2794_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147320) ec51394_2794_1_30 ec51394_2794_1_225 ec51394_2794_1_463

@[reducible] noncomputable def _root_.ec51394_2794_1_792 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116738680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116738680) ec51394_2794_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116738680) ec51394_2794_1_43 ec51394_2794_1_225 ec51394_2794_1_451

@[reducible] noncomputable def _root_.ec51394_2794_1_869 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_2794_1_110) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) ec51394_2794_1_110 ec51394_2794_1_66 ec51394_2794_1_768

@[reducible] noncomputable def _root_.ec51394_2794_1_872 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23568) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23568) ec51394_2794_1_89) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23568) ec51394_2794_1_89 ec51394_2794_1_61 ec51394_2794_1_765

@[reducible] noncomputable def _root_.ec51394_2794_1_873 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) ec51394_2794_1_105) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) ec51394_2794_1_105 ec51394_2794_1_61 ec51394_2794_1_767

@[reducible] noncomputable def _root_.ec51394_2794_1_878 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_2794_1_97) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec51394_2794_1_97 ec51394_2794_1_58 ec51394_2794_1_766

@[reducible] noncomputable def _root_.ec51394_2794_1_879 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) ec51394_2794_1_75) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78376) ec51394_2794_1_75 ec51394_2794_1_64 ec51394_2794_1_761

@[reducible] noncomputable def _root_.ec51394_2794_1_884 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) ec51394_2794_1_80) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) ec51394_2794_1_80 ec51394_2794_1_60 ec51394_2794_1_760

@[reducible] noncomputable def _root_.ec51394_2794_1_885 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4904172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_69 ec51394_2794_1_64 ec51394_2794_1_763

@[reducible] noncomputable def _root_.ec51394_2794_1_937 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec51394_2794_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec51394_2794_1_25 ec51394_2794_1_769 ec51394_2794_1_447

@[reducible] noncomputable def _root_.ec51394_2794_1_938 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec51394_2794_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec51394_2794_1_55 ec51394_2794_1_769 ec51394_2794_1_408

@[reducible] noncomputable def _root_.ec51394_2794_1_941 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec51394_2794_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec51394_2794_1_7 ec51394_2794_1_769 ec51394_2794_1_403

@[reducible] noncomputable def _root_.ec51394_2794_1_958 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44308) ec51394_2794_1_160 ec51394_2794_1_884

@[reducible] noncomputable def _root_.ec51394_2794_1_960 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23568) ec51394_2794_1_164 ec51394_2794_1_872

@[reducible] noncomputable def _root_.ec51394_2794_1_964 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1116576) ec51394_2794_1_185 ec51394_2794_1_873

@[reducible] noncomputable def _root_.ec51394_2794_1_981 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_2794_1_181) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec51394_2794_1_181 ec51394_2794_1_61 ec51394_2794_1_878

@[reducible] noncomputable def _root_.ec51394_2794_1_983 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_2794_1_149) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) ec51394_2794_1_149 ec51394_2794_1_59 ec51394_2794_1_869

@[reducible] noncomputable def _root_.ec51394_2794_1_984 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec51394_2794_1_112 ec51394_2794_1_938

@[reducible] noncomputable def _root_.ec51394_2794_1_986 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78376) ec51394_2794_1_191) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78376) ec51394_2794_1_191 ec51394_2794_1_62 ec51394_2794_1_879

@[reducible] noncomputable def _root_.ec51394_2794_1_1007 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec51394_2794_1_107) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec51394_2794_1_107 ec51394_2794_1_769 ec51394_2794_1_762

@[reducible] noncomputable def _root_.ec51394_2794_1_1008 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec51394_2794_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec51394_2794_1_67 ec51394_2794_1_61 ec51394_2794_1_941

@[reducible] noncomputable def _root_.ec51394_2794_1_1009 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec51394_2794_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec51394_2794_1_79 ec51394_2794_1_769 ec51394_2794_1_764

@[reducible] noncomputable def _root_.ec51394_2794_1_1010 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec51394_2794_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec51394_2794_1_77 ec51394_2794_1_61 ec51394_2794_1_937

@[reducible] noncomputable def _root_.ec51394_2794_1_1029 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3147320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3147320) ec51394_2794_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3147320) ec51394_2794_1_104 ec51394_2794_1_769 ec51394_2794_1_791

@[reducible] noncomputable def _root_.ec51394_2794_1_1030 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) ec51394_2794_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) ec51394_2794_1_1 ec51394_2794_1_924 ec51394_2794_1_407

@[reducible] noncomputable def _root_.ec51394_2794_1_1031 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 93145720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 93145720) ec51394_2794_1_94) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 93145720) ec51394_2794_1_94 ec51394_2794_1_769 ec51394_2794_1_790

@[reducible] noncomputable def _root_.ec51394_2794_1_1033 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116738680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116738680) ec51394_2794_1_83) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116738680) ec51394_2794_1_83 ec51394_2794_1_769 ec51394_2794_1_792

@[reducible] noncomputable def _root_.ec51394_2794_1_1042 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_2794_1_33) :=
  ec51394_2794_1_99 ec51394_2794_1_942 ec51394_2794_1_417

@[reducible] noncomputable def _root_.ec51394_2794_1_1052 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec51394_2794_1_280 ec51394_2794_1_981

@[reducible] noncomputable def _root_.ec51394_2794_1_1055 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78376) ec51394_2794_1_315 ec51394_2794_1_986

@[reducible] noncomputable def _root_.ec51394_2794_1_1059 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18130000) ec51394_2794_1_289 ec51394_2794_1_983

@[reducible] noncomputable def _root_.ec51394_2794_1_1076 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec51394_2794_1_147 ec51394_2794_1_1009

@[reducible] noncomputable def _root_.ec51394_2794_1_1083 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec51394_2794_1_165 ec51394_2794_1_1007

@[reducible] noncomputable def _root_.ec51394_2794_1_1095 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec51394_2794_1_157 ec51394_2794_1_1008

@[reducible] noncomputable def _root_.ec51394_2794_1_1097 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec51394_2794_1_183 ec51394_2794_1_1010

@[reducible] noncomputable def _root_.ec51394_2794_1_1110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_2794_1_86 ec51394_2794_1_1030

@[reducible] noncomputable def _root_.ec51394_2794_1_1117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4904172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_152) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_152 ec51394_2794_1_769 ec51394_2794_1_885

@[reducible] noncomputable def _root_.ec51394_2794_1_1123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_2794_1_98) :=
  ec51394_2794_1_150 ec51394_2794_1_59 ec51394_2794_1_1042

@[reducible] noncomputable def _root_.ec51394_2794_1_1132 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec51394_2794_1_292 ec51394_2794_1_1123

@[reducible] noncomputable def _root_.ec51394_2794_1_1139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4904172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_343) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_343 ec51394_2794_1_66 ec51394_2794_1_1117

@[reducible] noncomputable def _root_.ec51394_2794_1_1159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4904172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_386) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_386 ec51394_2794_1_58 ec51394_2794_1_1139

@[reducible] noncomputable def _root_.ec51394_2794_1_1171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4904172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4904172) ec51394_2794_1_572) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4904172) ec51394_2794_1_572 ec51394_2794_1_61 ec51394_2794_1_1159

@[reducible] noncomputable def _root_.ec51394_2886_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2886_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92276) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2886_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) ec51394_2886_1_1

@[reducible] noncomputable def _root_.ec51394_2886_1_38 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) (nat_lit 1) ec51394_2886_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004))

@[reducible] noncomputable def _root_.ec51394_2886_1_40 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92276) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) (nat_lit 1) ec51394_2886_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92276))

@[reducible] noncomputable def _root_.ec51394_2886_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92276) ec51394_2886_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92276) ec51394_2886_1_2 ec51394_2886_1_52 ec51394_2886_1_40

@[reducible] noncomputable def _root_.ec51394_2886_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) ec51394_2886_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) ec51394_2886_1_1 ec51394_2886_1_69 ec51394_2886_1_38

@[reducible] noncomputable def _root_.ec51394_2886_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_2886_1_16 ec51394_2886_1_92

@[reducible] noncomputable def _root_.ec51394_3108_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14027320) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1205708) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_3108_1_0

@[reducible] noncomputable def _root_.ec51394_3108_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec51394_3108_1_22

@[reducible] noncomputable def _root_.ec51394_3108_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14027320) ec51394_3108_1_4

@[reducible] noncomputable def _root_.ec51394_3108_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) ec51394_3108_1_8

@[reducible] noncomputable def _root_.ec51394_3108_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_3108_1_24

@[reducible] noncomputable def _root_.ec51394_3108_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_3108_1_24 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_3108_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) ec51394_3108_1_24

@[reducible] noncomputable def _root_.ec51394_3108_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) ec51394_3108_1_1

@[reducible] noncomputable def _root_.ec51394_3108_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec51394_3108_1_11

@[reducible] noncomputable def _root_.ec51394_3108_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) ec51394_3108_1_2

@[reducible] noncomputable def _root_.ec51394_3108_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec51394_3108_1_17

@[reducible] noncomputable def _root_.ec51394_3108_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_3108_1_21

@[reducible] noncomputable def _root_.ec51394_3108_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec51394_3108_1_6

@[reducible] noncomputable def _root_.ec51394_3108_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec51394_3108_1_18

@[reducible] noncomputable def _root_.ec51394_3108_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_3108_1_31

@[reducible] noncomputable def _root_.ec51394_3108_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec51394_3108_1_44

@[reducible] noncomputable def _root_.ec51394_3108_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec51394_3108_1_40

@[reducible] noncomputable def _root_.ec51394_3108_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_3108_1_45

@[reducible] noncomputable def _root_.ec51394_3108_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec51394_3108_1_50

@[reducible] noncomputable def _root_.ec51394_3108_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_3108_1_37

@[reducible] noncomputable def _root_.ec51394_3108_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) ec51394_3108_1_36

@[reducible] noncomputable def _root_.ec51394_3108_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) ec51394_3108_1_39

@[reducible] noncomputable def _root_.ec51394_3108_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec51394_3108_1_52

@[reducible] noncomputable def _root_.ec51394_3108_1_92 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_3108_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_3108_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) ec51394_3108_1_37

@[reducible] noncomputable def _root_.ec51394_3108_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_3108_1_78

@[reducible] noncomputable def _root_.ec51394_3108_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) (nat_lit 1) ec51394_3108_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18130000))

@[reducible] noncomputable def _root_.ec51394_3108_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) (nat_lit 1) ec51394_3108_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1116576))

@[reducible] noncomputable def _root_.ec51394_3108_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_3108_1_72

@[reducible] noncomputable def _root_.ec51394_3108_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) ec51394_3108_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5204) ec51394_3108_1_81

@[reducible] noncomputable def _root_.ec51394_3108_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1205708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1205708) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1205708) (nat_lit 1) ec51394_3108_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1205708))

@[reducible] noncomputable def _root_.ec51394_3108_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004))

@[reducible] noncomputable def _root_.ec51394_3108_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

@[reducible] noncomputable def _root_.ec51394_3108_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44308))

@[reducible] noncomputable def _root_.ec51394_3108_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def _root_.ec51394_3108_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20048) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20048))

@[reducible] noncomputable def _root_.ec51394_3108_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096))

@[reducible] noncomputable def _root_.ec51394_3108_1_198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def _root_.ec51394_3108_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5204) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5204))

@[reducible] noncomputable def _root_.ec51394_3108_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12503040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12503040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12503040) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12503040))

@[reducible] noncomputable def _root_.ec51394_3108_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def _root_.ec51394_3108_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14027320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14027320) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14027320) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14027320))

@[reducible] noncomputable def _root_.ec51394_3108_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec51394_3108_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def _root_.ec51394_3108_1_316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_3108_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) ec51394_3108_1_21 ec51394_3108_1_56 ec51394_3108_1_129

@[reducible] noncomputable def _root_.ec51394_3108_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) ec51394_3108_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) ec51394_3108_1_1 ec51394_3108_1_56 ec51394_3108_1_133

@[reducible] noncomputable def _root_.ec51394_3108_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1205708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1205708) ec51394_3108_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1205708) ec51394_3108_1_10 ec51394_3108_1_56 ec51394_3108_1_154

@[reducible] noncomputable def _root_.ec51394_3108_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec51394_3108_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec51394_3108_1_17 ec51394_3108_1_29 ec51394_3108_1_204

@[reducible] noncomputable def _root_.ec51394_3108_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec51394_3108_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec51394_3108_1_6 ec51394_3108_1_29 ec51394_3108_1_178

@[reducible] noncomputable def _root_.ec51394_3108_1_321 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_3108_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec51394_3108_1_0 ec51394_3108_1_27 ec51394_3108_1_195

@[reducible] noncomputable def _root_.ec51394_3108_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) ec51394_3108_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) ec51394_3108_1_8 ec51394_3108_1_27 ec51394_3108_1_180

@[reducible] noncomputable def _root_.ec51394_3108_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14027320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14027320) ec51394_3108_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14027320) ec51394_3108_1_4 ec51394_3108_1_110 ec51394_3108_1_209

@[reducible] noncomputable def _root_.ec51394_3108_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1116576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1116576) ec51394_3108_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1116576) ec51394_3108_1_39 ec51394_3108_1_29 ec51394_3108_1_317

@[reducible] noncomputable def _root_.ec51394_3108_1_393 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_3108_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) ec51394_3108_1_45 ec51394_3108_1_30 ec51394_3108_1_316

@[reducible] noncomputable def _root_.ec51394_3108_1_394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44308) ec51394_3108_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44308) ec51394_3108_1_36 ec51394_3108_1_28 ec51394_3108_1_322

@[reducible] noncomputable def _root_.ec51394_3108_1_395 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_3108_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec51394_3108_1_31 ec51394_3108_1_29 ec51394_3108_1_321

@[reducible] noncomputable def _root_.ec51394_3108_1_420 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec51394_3108_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec51394_3108_1_18 ec51394_3108_1_325 ec51394_3108_1_213

@[reducible] noncomputable def _root_.ec51394_3108_1_422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec51394_3108_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec51394_3108_1_22 ec51394_3108_1_325 ec51394_3108_1_191

@[reducible] noncomputable def _root_.ec51394_3108_1_423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec51394_3108_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec51394_3108_1_11 ec51394_3108_1_325 ec51394_3108_1_198

@[reducible] noncomputable def _root_.ec51394_3108_1_428 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1116576) ec51394_3108_1_87 ec51394_3108_1_391

@[reducible] noncomputable def _root_.ec51394_3108_1_431 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44308) ec51394_3108_1_85 ec51394_3108_1_394

@[reducible] noncomputable def _root_.ec51394_3108_1_446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18130000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18130000) ec51394_3108_1_78) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18130000) ec51394_3108_1_78 ec51394_3108_1_25 ec51394_3108_1_393

@[reducible] noncomputable def _root_.ec51394_3108_1_450 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) ec51394_3108_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) ec51394_3108_1_72 ec51394_3108_1_25 ec51394_3108_1_395

@[reducible] noncomputable def _root_.ec51394_3108_1_451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec51394_3108_1_33 ec51394_3108_1_422

@[reducible] noncomputable def _root_.ec51394_3108_1_460 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) ec51394_3108_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) ec51394_3108_1_50 ec51394_3108_1_325 ec51394_3108_1_320

@[reducible] noncomputable def _root_.ec51394_3108_1_461 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec51394_3108_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec51394_3108_1_52 ec51394_3108_1_25 ec51394_3108_1_420

@[reducible] noncomputable def _root_.ec51394_3108_1_463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec51394_3108_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec51394_3108_1_40 ec51394_3108_1_25 ec51394_3108_1_423

@[reducible] noncomputable def _root_.ec51394_3108_1_464 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec51394_3108_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec51394_3108_1_44 ec51394_3108_1_325 ec51394_3108_1_319

@[reducible] noncomputable def _root_.ec51394_3108_1_471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) ec51394_3108_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) ec51394_3108_1_2 ec51394_3108_1_418 ec51394_3108_1_177

@[reducible] noncomputable def _root_.ec51394_3108_1_473 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14027320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14027320) ec51394_3108_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14027320) ec51394_3108_1_35 ec51394_3108_1_325 ec51394_3108_1_342

@[reducible] noncomputable def _root_.ec51394_3108_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_3108_1_24) :=
  ec51394_3108_1_38 ec51394_3108_1_425 ec51394_3108_1_199

@[reducible] noncomputable def _root_.ec51394_3108_1_484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18130000) ec51394_3108_1_123 ec51394_3108_1_446

@[reducible] noncomputable def _root_.ec51394_3108_1_486 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec51394_3108_1_139 ec51394_3108_1_450

@[reducible] noncomputable def _root_.ec51394_3108_1_509 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec51394_3108_1_77 ec51394_3108_1_463

@[reducible] noncomputable def _root_.ec51394_3108_1_510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec51394_3108_1_74 ec51394_3108_1_464

@[reducible] noncomputable def _root_.ec51394_3108_1_512 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec51394_3108_1_90 ec51394_3108_1_461

@[reducible] noncomputable def _root_.ec51394_3108_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec51394_3108_1_79 ec51394_3108_1_460

@[reducible] noncomputable def _root_.ec51394_3108_1_534 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_3108_1_42 ec51394_3108_1_471

@[reducible] noncomputable def _root_.ec51394_3108_1_541 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5204) ec51394_3108_1_37) :=
  ec51394_3108_1_92 ec51394_3108_1_30 ec51394_3108_1_476

@[reducible] noncomputable def _root_.ec51394_3108_1_553 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec51394_3108_1_149 ec51394_3108_1_541

@[reducible] noncomputable def _root_.ec51394_3226_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3226_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3226_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3226_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec51394_3226_1_1

@[reducible] noncomputable def _root_.ec51394_3226_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) ec51394_3226_1_3

@[reducible] noncomputable def _root_.ec51394_3226_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec51394_3226_1_5

@[reducible] noncomputable def _root_.ec51394_3226_1_52 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) (nat_lit 1) ec51394_3226_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000004))

@[reducible] noncomputable def _root_.ec51394_3226_1_53 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec51394_3226_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec51394_3226_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec51394_3226_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec51394_3226_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec51394_3226_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec51394_3226_1_1 ec51394_3226_1_65 ec51394_3226_1_53

@[reducible] noncomputable def _root_.ec51394_3226_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3226_1_10 ec51394_3226_1_90

@[reducible] noncomputable def _root_.ec51394_3226_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000004) ec51394_3226_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000004) ec51394_3226_1_3 ec51394_3226_1_92 ec51394_3226_1_52

@[reducible] noncomputable def _root_.ec51394_3226_1_116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec51394_3226_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec51394_3226_1_5 ec51394_3226_1_91 ec51394_3226_1_55

@[reducible] noncomputable def _root_.ec51394_3226_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_3226_1_16 ec51394_3226_1_116

@[reducible] noncomputable def _root_.ec51394_3226_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000004) ec51394_3226_1_15 ec51394_3226_1_115

end Room

variable (p)

@[reducible] noncomputable def _root_.ec51394_3539_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3539_1_16 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3539_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3539_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec51394_3539_1_12

@[reducible] noncomputable def _root_.ec51394_3539_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec51394_3539_1_17

@[reducible] noncomputable def _root_.ec51394_3539_1_34 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3539_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec51394_3539_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec51394_3539_1_17

@[reducible] noncomputable def _root_.ec51394_3539_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3539_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3539_1_30

@[reducible] noncomputable def _root_.ec51394_3539_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20248944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20248944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20248944) (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20248944))

@[reducible] noncomputable def _root_.ec51394_3539_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec51394_3539_1_16 ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec51394_3539_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec51394_3539_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5977968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5977968) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5977968) (nat_lit 1) ec51394_3539_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5977968))

@[reducible] noncomputable def _root_.ec51394_3539_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec51394_3539_1_17) :=
  ec51394_3539_1_34 ec51394_3539_1_143 ec51394_3539_1_98

@[reducible] noncomputable def _root_.ec51394_3539_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec51394_3539_1_62 ec51394_3539_1_218

@[reducible] noncomputable def _root_.ec51394_3539_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec51394_3539_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec51394_3539_1_12 ec51394_3539_1_222 ec51394_3539_1_105

@[reducible] noncomputable def _root_.ec51394_3539_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec51394_3539_1_26 ec51394_3539_1_276

@[reducible] noncomputable def _root_.ec51394_3667_1_0 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3667_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3667_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3667_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec51394_3667_1_3

@[reducible] noncomputable def _root_.ec51394_3667_1_23 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3667_1_3 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec51394_3667_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec51394_3667_1_3

@[reducible] noncomputable def _root_.ec51394_3667_1_36 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec51394_3667_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec51394_3667_1_16

@[reducible] noncomputable def _root_.ec51394_3667_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 418288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 418288) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 418288) (nat_lit 1) ec51394_3667_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 418288))

@[reducible] noncomputable def _root_.ec51394_3667_1_64 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec51394_3667_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec51394_3667_1_67 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec51394_3667_1_0 ec51394_3667_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec51394_3667_1_110 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec51394_3667_1_3) :=
  ec51394_3667_1_23 ec51394_3667_1_85 ec51394_3667_1_67

@[reducible] noncomputable def _root_.ec51394_3667_1_140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec51394_3667_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec51394_3667_1_5 ec51394_3667_1_111 ec51394_3667_1_64

end

open Birth

variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ} {E : Type} {S T : State}

/-! ### Split rules on vectors -/

@[reducible] noncomputable def _root_.ec51394_7750_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_7750_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_7750_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45697584) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_7750_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45697584) ec51394_7750_1_4

@[reducible] noncomputable def _root_.ec51394_7750_1_49 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec51394_7750_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec51394_7750_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45697584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45697584) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) (nat_lit 1) ec51394_7750_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45697584))

@[reducible] noncomputable def _root_.ec51394_7750_1_51 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec51394_7750_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def _root_.ec51394_7750_1_68 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45697584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45697584) ec51394_7750_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_4 ec51394_7750_1_11 ec51394_7750_1_50

@[reducible] noncomputable def _root_.ec51394_7750_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec51394_7750_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec51394_7750_1_3 ec51394_7750_1_35 ec51394_7750_1_51

@[reducible] noncomputable def _root_.ec51394_7750_1_116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45697584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45697584) ec51394_7750_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45697584) ec51394_7750_1_16 ec51394_7750_1_70 ec51394_7750_1_68

@[reducible] noncomputable def _root_.ec51394_7750_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec51394_7750_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec51394_7750_1_0 ec51394_7750_1_100 ec51394_7750_1_49

@[reducible] noncomputable def _root_.ec51394_8020_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330512) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_8020_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330512) ec51394_8020_1_0

@[reducible] noncomputable def _root_.ec51394_8020_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330512) ec51394_8020_1_10

@[reducible] noncomputable def _root_.ec51394_8020_1_24 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330512) (nat_lit 1) ec51394_8020_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12330512))

@[reducible] noncomputable def _root_.ec51394_8020_1_25 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec51394_8020_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

/-! ### One branch -/

/-! ### Two-branch step and iteration

The loop invariant alternates between two types of prefixes:
`CanRun s d` after a gap split at stage `d`, and
`CanEnd s d` after following that by a fork (stage `d+1`).

After a gap split we keep as live variables the initial lower packet `a`
and the latest upper packet `v`. After a fork, `a` and its output.
All other packets needed for the certificate can be quantified
existentially. Thus we do not have to relate internal variables of the
computation between different states.
-/

end Build

open Build Birth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Budget
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two costs: integrands and pointwise comparison

This follows t:sat, with the extra input wall W(−T,−1) used to simplify
accounting. Our taper lies inside the band. The conditioning probe bill,
reflected and scaled, thus lies inside the q-adic shell. The available
`depth` on b should cover both this bill and a secant `gain` on the aperture.
We put the gain in only on the inner band. There the output probe, when
scaled to c(1+σ), can get its full depth transmitted to b by transferred
depth for o−b. Later we will compare costs in order to charge for this
transmission.

Pointwise on the shell:

```
  completion deficit + reflected bill + gain ≤ major
```

where `major` is homogeneous, with angular integral close to that of
the mirror integrand (r−s on 0 < s < r). Thus, combined with a mirror
lower bound on the copy cost, this should require payment for (almost)
the integral of the gain.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## The horizontal probing profile

We taper ψ to zero *inside* the trim budget, both on the conditioning probe
and on the output probe. In particular the conditioning probe is supported
on the exact horizontal band [1,q].
-/

section

variable {a s : ℝ}

@[reducible] noncomputable def ec87525_2831_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87525_2831_1_21

@[reducible] noncomputable def ec87525_2831_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87525_2831_1_25

@[reducible] noncomputable def ec87525_2831_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87525_2831_1_21

@[reducible] noncomputable def ec87525_2831_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87525_2831_1_25

@[reducible] noncomputable def ec87525_2831_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec87525_2831_1_12

@[reducible] noncomputable def ec87525_2831_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87525_2831_1_23

@[reducible] noncomputable def ec87525_2831_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87525_2831_1_19

@[reducible] noncomputable def ec87525_2831_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87525_2831_1_19

@[reducible] noncomputable def ec87525_2831_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87525_2831_1_23

@[reducible] noncomputable def ec87525_2831_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec87525_2831_1_12

@[reducible] noncomputable def ec87525_2831_1_40 :
    Nat :=
  ec87525_2831_1_37 (nat_lit 1)

@[reducible] noncomputable def ec87525_2831_1_41 :
    Nat :=
  ec87525_2831_1_28 (nat_lit 1)

@[reducible] noncomputable def ec87525_2831_1_42 :
    Nat :=
  ec87525_2831_1_33 (nat_lit 1)

@[reducible] noncomputable def ec87525_2831_1_43 :
    Nat :=
  ec87525_2831_1_38 (nat_lit 1)

@[reducible] noncomputable def ec87525_2831_1_44 :
    Nat :=
  ec87525_2831_1_31 (nat_lit 1)

@[reducible] noncomputable def ec87525_2831_1_45 :
    Nat :=
  ec87525_2831_1_36 (nat_lit 1)

@[reducible] noncomputable def ec87525_2831_1_46 :
    Nat :=
  ec87525_2831_1_32 (nat_lit 1)

@[reducible] noncomputable def ec87525_2831_1_47 :
    Nat :=
  ec87525_2831_1_35 (nat_lit 1)

@[reducible] noncomputable def ec87525_2831_1_50 :
    Nat :=
  Nat.mul (nat_lit 100) ec87525_2831_1_43

@[reducible] noncomputable def ec87525_2831_1_51 :
    Nat :=
  Nat.mul (nat_lit 2) ec87525_2831_1_46

@[reducible] noncomputable def ec87525_2831_1_52 :
    Nat :=
  Nat.add (nat_lit 0) ec87525_2831_1_47

@[reducible] noncomputable def ec87525_2831_1_53 :
    Nat :=
  Nat.add (nat_lit 0) ec87525_2831_1_42

@[reducible] noncomputable def ec87525_2831_1_55 :
    Nat :=
  Nat.add (nat_lit 0) ec87525_2831_1_45

@[reducible] noncomputable def ec87525_2831_1_56 :
    Nat :=
  Nat.add (nat_lit 0) ec87525_2831_1_41

@[reducible] noncomputable def ec87525_2831_1_57 :
    Nat :=
  ec87525_2831_1_33 ec87525_2831_1_4

@[reducible] noncomputable def ec87525_2831_1_59 :
    Nat :=
  Nat.mul (nat_lit 10000) ec87525_2831_1_44

@[reducible] noncomputable def ec87525_2831_1_60 :
    Nat :=
  ec87525_2831_1_35 ec87525_2831_1_6

@[reducible] noncomputable def ec87525_2831_1_61 :
    Nat :=
  ec87525_2831_1_28 ec87525_2831_1_0

@[reducible] noncomputable def ec87525_2831_1_62 :
    Nat :=
  ec87525_2831_1_36 ec87525_2831_1_2

@[reducible] noncomputable def ec87525_2831_1_66 :
    Nat :=
  Nat.mul (nat_lit 4) ec87525_2831_1_62

@[reducible] noncomputable def ec87525_2831_1_69 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec87525_2831_1_53

@[reducible] noncomputable def ec87525_2831_1_70 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec87525_2831_1_56

@[reducible] noncomputable def ec87525_2831_1_71 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec87525_2831_1_52

@[reducible] noncomputable def ec87525_2831_1_79 :
    Nat :=
  Nat.add ec87525_2831_1_40 ec87525_2831_1_66

@[reducible] noncomputable def ec87525_2831_1_82 :
    Nat :=
  Nat.add ec87525_2831_1_59 ec87525_2831_1_57

@[reducible] noncomputable def ec87525_2831_1_83 :
    Nat :=
  Nat.add ec87525_2831_1_50 ec87525_2831_1_60

@[reducible] noncomputable def ec87525_2831_1_85 :
    Nat :=
  Nat.add ec87525_2831_1_51 ec87525_2831_1_61

@[reducible] noncomputable def ec87525_2831_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec87525_2831_1_116

@[reducible] noncomputable def ec87525_2831_1_118 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec87525_2831_1_116

@[reducible] noncomputable def ec87525_2831_1_119 :
    Nat :=
  ec87525_2831_1_117 (nat_lit 1)

@[reducible] noncomputable def ec87525_2831_1_120 :
    Nat :=
  ec87525_2831_1_118 (nat_lit 1)

@[reducible] noncomputable def ec87525_2831_1_125 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_9

@[reducible] noncomputable def ec87525_2831_1_126 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_9

@[reducible] noncomputable def ec87525_2831_1_127 :
    Nat :=
  Nat.add (nat_lit 0) ec87525_2831_1_119

@[reducible] noncomputable def ec87525_2831_1_130 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_22

@[reducible] noncomputable def ec87525_2831_1_131 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_22

@[reducible] noncomputable def ec87525_2831_1_132 :
    Nat :=
  ec87525_2831_1_8 ec87525_2831_1_127

@[reducible] noncomputable def ec87525_2831_1_133 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_48

@[reducible] noncomputable def ec87525_2831_1_134 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_48

@[reducible] noncomputable def ec87525_2831_1_135 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_54

@[reducible] noncomputable def ec87525_2831_1_136 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_54

@[reducible] noncomputable def ec87525_2831_1_141 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_64

@[reducible] noncomputable def ec87525_2831_1_143 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_64

@[reducible] noncomputable def ec87525_2831_1_147 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_72

@[reducible] noncomputable def ec87525_2831_1_148 :
    Nat :=
  Nat.mul (nat_lit 594) ec87525_2831_1_141

@[reducible] noncomputable def ec87525_2831_1_149 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_72

@[reducible] noncomputable def ec87525_2831_1_152 :
    Nat :=
  Nat.mul (nat_lit 4) ec87525_2831_1_149

@[reducible] noncomputable def ec87525_2831_1_153 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_76

@[reducible] noncomputable def ec87525_2831_1_154 :
    Nat :=
  Nat.mul (nat_lit 2) ec87525_2831_1_149

@[reducible] noncomputable def ec87525_2831_1_155 :
    Nat :=
  Nat.mul (nat_lit 256) ec87525_2831_1_147

@[reducible] noncomputable def ec87525_2831_1_156 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_76

@[reducible] noncomputable def ec87525_2831_1_157 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_77

@[reducible] noncomputable def ec87525_2831_1_158 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_77

@[reducible] noncomputable def ec87525_2831_1_161 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_81

@[reducible] noncomputable def ec87525_2831_1_163 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_81

@[reducible] noncomputable def ec87525_2831_1_166 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_90

@[reducible] noncomputable def ec87525_2831_1_167 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_90

@[reducible] noncomputable def ec87525_2831_1_168 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_98

@[reducible] noncomputable def ec87525_2831_1_169 :
    Nat :=
  Nat.mul (nat_lit 4) ec87525_2831_1_166

@[reducible] noncomputable def ec87525_2831_1_170 :
    Nat :=
  Nat.mul (nat_lit 2) ec87525_2831_1_167

@[reducible] noncomputable def ec87525_2831_1_171 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_98

@[reducible] noncomputable def ec87525_2831_1_173 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_100

@[reducible] noncomputable def ec87525_2831_1_174 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_100

@[reducible] noncomputable def ec87525_2831_1_175 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_101

@[reducible] noncomputable def ec87525_2831_1_176 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_101

@[reducible] noncomputable def ec87525_2831_1_177 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_104

@[reducible] noncomputable def ec87525_2831_1_178 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_104

@[reducible] noncomputable def ec87525_2831_1_179 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_107

@[reducible] noncomputable def ec87525_2831_1_180 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_107

@[reducible] noncomputable def ec87525_2831_1_181 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_110

@[reducible] noncomputable def ec87525_2831_1_182 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_110

@[reducible] noncomputable def ec87525_2831_1_183 :
    Nat :=
  Nat.mul (nat_lit 2) ec87525_2831_1_180

@[reducible] noncomputable def ec87525_2831_1_184 :
    Nat :=
  Nat.mul (nat_lit 4) ec87525_2831_1_180

@[reducible] noncomputable def ec87525_2831_1_185 :
    Nat :=
  Nat.mul (nat_lit 2) ec87525_2831_1_179

@[reducible] noncomputable def ec87525_2831_1_187 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_111

@[reducible] noncomputable def ec87525_2831_1_188 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_111

@[reducible] noncomputable def ec87525_2831_1_189 :
    Nat :=
  ec87525_2831_1_117 ec87525_2831_1_114

@[reducible] noncomputable def ec87525_2831_1_190 :
    Nat :=
  ec87525_2831_1_118 ec87525_2831_1_114

@[reducible] noncomputable def ec87525_2831_1_195 :
    Nat :=
  Nat.add ec87525_2831_1_120 ec87525_2831_1_143

@[reducible] noncomputable def ec87525_2831_1_197 :
    Nat :=
  ec87525_2831_1_8 ec87525_2831_1_195

@[reducible] noncomputable def ec87525_2831_1_198 :
    Nat :=
  Nat.add ec87525_2831_1_152 ec87525_2831_1_134

@[reducible] noncomputable def ec87525_2831_1_199 :
    Nat :=
  Nat.add ec87525_2831_1_154 ec87525_2831_1_135

@[reducible] noncomputable def ec87525_2831_1_200 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_198

@[reducible] noncomputable def ec87525_2831_1_201 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_199

@[reducible] noncomputable def ec87525_2831_1_202 :
    Nat :=
  Nat.add ec87525_2831_1_148 ec87525_2831_1_155

@[reducible] noncomputable def ec87525_2831_1_204 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec87525_2831_1_202

@[reducible] noncomputable def ec87525_2831_1_205 :
    Nat :=
  Nat.add ec87525_2831_1_158 ec87525_2831_1_163

@[reducible] noncomputable def ec87525_2831_1_207 :
    Nat :=
  Nat.add ec87525_2831_1_126 ec87525_2831_1_181

@[reducible] noncomputable def ec87525_2831_1_208 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_207

@[reducible] noncomputable def ec87525_2831_1_209 :
    Nat :=
  Nat.add ec87525_2831_1_188 ec87525_2831_1_130

@[reducible] noncomputable def ec87525_2831_1_210 :
    Nat :=
  Nat.add ec87525_2831_1_184 ec87525_2831_1_133

@[reducible] noncomputable def ec87525_2831_1_211 :
    Nat :=
  Nat.add ec87525_2831_1_169 ec87525_2831_1_157

@[reducible] noncomputable def ec87525_2831_1_212 :
    Nat :=
  Nat.add ec87525_2831_1_141 ec87525_2831_1_179

@[reducible] noncomputable def ec87525_2831_1_213 :
    Nat :=
  Nat.add ec87525_2831_1_183 ec87525_2831_1_136

@[reducible] noncomputable def ec87525_2831_1_214 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_211

@[reducible] noncomputable def ec87525_2831_1_215 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 511)) ec87525_2831_1_212

@[reducible] noncomputable def ec87525_2831_1_216 :
    Nat :=
  Nat.add ec87525_2831_1_168 ec87525_2831_1_174

@[reducible] noncomputable def ec87525_2831_1_217 :
    Nat :=
  Nat.add ec87525_2831_1_153 ec87525_2831_1_187

@[reducible] noncomputable def ec87525_2831_1_218 :
    Nat :=
  Nat.add ec87525_2831_1_176 ec87525_2831_1_170

@[reducible] noncomputable def ec87525_2831_1_219 :
    Nat :=
  Nat.add ec87525_2831_1_175 ec87525_2831_1_171

@[reducible] noncomputable def ec87525_2831_1_220 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_217

@[reducible] noncomputable def ec87525_2831_1_221 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_218

@[reducible] noncomputable def ec87525_2831_1_222 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_219

@[reducible] noncomputable def ec87525_2831_1_223 :
    Nat :=
  Nat.add ec87525_2831_1_182 ec87525_2831_1_167

@[reducible] noncomputable def ec87525_2831_1_224 :
    Nat :=
  Nat.add ec87525_2831_1_177 ec87525_2831_1_173

@[reducible] noncomputable def ec87525_2831_1_226 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_224

@[reducible] noncomputable def ec87525_2831_1_227 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_223

@[reducible] noncomputable def ec87525_2831_1_228 :
    Nat :=
  Nat.add ec87525_2831_1_190 ec87525_2831_1_167

@[reducible] noncomputable def ec87525_2831_1_229 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_228

@[reducible] noncomputable def ec87525_2831_1_230 :
    Nat :=
  Nat.add ec87525_2831_1_178 ec87525_2831_1_185

@[reducible] noncomputable def ec87525_2831_1_236 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_230

@[reducible] noncomputable def ec87525_2831_1_237 :
    Nat :=
  Nat.add ec87525_2831_1_210 ec87525_2831_1_125

@[reducible] noncomputable def ec87525_2831_1_239 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_237

@[reducible] noncomputable def ec87525_2831_1_240 :
    Nat :=
  Nat.add ec87525_2831_1_213 ec87525_2831_1_131

@[reducible] noncomputable def ec87525_2831_1_241 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_240

@[reducible] noncomputable def ec87525_2831_1_242 :
    Nat :=
  Nat.add ec87525_2831_1_205 ec87525_2831_1_156

@[reducible] noncomputable def ec87525_2831_1_243 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_242

@[reducible] noncomputable def ec87525_2831_1_244 :
    Nat :=
  Nat.add ec87525_2831_1_216 ec87525_2831_1_161

@[reducible] noncomputable def ec87525_2831_1_245 :
    Nat :=
  Nat.add ec87525_2831_1_229 ec87525_2831_1_132

@[reducible] noncomputable def ec87525_2831_1_246 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_244

@[reducible] noncomputable def ec87525_2831_1_247 :
    Nat :=
  Nat.add ec87525_2831_1_209 ec87525_2831_1_189

@[reducible] noncomputable def ec87525_2831_1_248 :
    Nat :=
  ec87525_2831_1_5 ec87525_2831_1_247

@[reducible] noncomputable def ec87525_2831_1_250 :
    Nat :=
  Nat.add ec87525_2831_1_201 ec87525_2831_1_204

@[reducible] noncomputable def ec87525_2831_1_251 :
    Nat :=
  Nat.add ec87525_2831_1_215 ec87525_2831_1_208

@[reducible] noncomputable def ec87525_2831_1_253 :
    Nat :=
  Nat.add ec87525_2831_1_214 ec87525_2831_1_222

@[reducible] noncomputable def ec87525_2831_1_254 :
    Nat :=
  Nat.add ec87525_2831_1_226 ec87525_2831_1_221

@[reducible] noncomputable def ec87525_2831_1_255 :
    Nat :=
  Nat.add ec87525_2831_1_220 ec87525_2831_1_243

@[reducible] noncomputable def ec87525_2831_1_257 :
    Nat :=
  Nat.add ec87525_2831_1_200 ec87525_2831_1_250

@[reducible] noncomputable def ec87525_2831_1_258 :
    Nat :=
  Nat.add ec87525_2831_1_239 ec87525_2831_1_241

@[reducible] noncomputable def ec87525_2831_1_259 :
    Nat :=
  Nat.add ec87525_2831_1_227 ec87525_2831_1_248

@[reducible] noncomputable def ec87525_2831_1_261 :
    Nat :=
  Nat.add ec87525_2831_1_197 ec87525_2831_1_253

@[reducible] noncomputable def ec87525_2831_1_262 :
    Nat :=
  Nat.add ec87525_2831_1_236 ec87525_2831_1_251

@[reducible] noncomputable def ec87525_2831_1_267 :
    Nat :=
  Nat.add ec87525_2831_1_246 ec87525_2831_1_255

@[reducible] noncomputable def ec87525_2831_1_269 :
    Nat :=
  Nat.add ec87525_2831_1_245 ec87525_2831_1_261

@[reducible] noncomputable def ec87525_2831_1_273 :
    Nat :=
  Nat.add ec87525_2831_1_254 ec87525_2831_1_262

@[reducible] noncomputable def ec87525_2831_1_274 :
    Nat :=
  Nat.add ec87525_2831_1_258 ec87525_2831_1_257

@[reducible] noncomputable def ec87525_2831_1_293 :
    Nat :=
  Nat.add ec87525_2831_1_259 ec87525_2831_1_267

@[reducible] noncomputable def ec87525_2831_1_296 :
    Nat :=
  Nat.add ec87525_2831_1_269 ec87525_2831_1_273

@[reducible] noncomputable def ec87525_2831_1_297 :
    Nat :=
  Nat.add ec87525_2831_1_274 ec87525_2831_1_293

end

/-! ## The conditioning bill -/

/-! ## The shell, available depth and completion deficit -/

/-! ## Elementary facts -/

/-! ## Pointwise comparison -/

/-! ## Pieces for certifying the depth -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Accounting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-! ## Cancellation and gain -/

/-! ## Combining -/

/-! ## Price secant -/

@[reducible] noncomputable def ec73359_12287_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_3

@[reducible] noncomputable def ec73359_12287_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec73359_12287_1_14

@[reducible] noncomputable def ec73359_12287_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec73359_12287_1_8

@[reducible] noncomputable def ec73359_12287_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec73359_12287_1_4

@[reducible] noncomputable def ec73359_12287_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_6

@[reducible] noncomputable def ec73359_12287_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73359_12287_1_12

@[reducible] noncomputable def ec73359_12287_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_10

@[reducible] noncomputable def ec73359_12287_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec73359_12287_1_11

@[reducible] noncomputable def ec73359_12287_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_28

@[reducible] noncomputable def ec73359_12287_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_28

@[reducible] noncomputable def ec73359_12287_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_32

@[reducible] noncomputable def ec73359_12287_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_37

@[reducible] noncomputable def ec73359_12287_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_27

@[reducible] noncomputable def ec73359_12287_1_51 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_34

@[reducible] noncomputable def ec73359_12287_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_27

@[reducible] noncomputable def ec73359_12287_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_32

@[reducible] noncomputable def ec73359_12287_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_37

@[reducible] noncomputable def ec73359_12287_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_34

@[reducible] noncomputable def ec73359_12287_1_59 :
    Nat :=
  ec73359_12287_1_53 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_60 :
    Nat :=
  ec73359_12287_1_41 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_62 :
    Nat :=
  ec73359_12287_1_43 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_36

@[reducible] noncomputable def ec73359_12287_1_64 :
    Nat :=
  ec73359_12287_1_48 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_26

@[reducible] noncomputable def ec73359_12287_1_66 :
    Nat :=
  ec73359_12287_1_55 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_67 :
    Nat :=
  ec73359_12287_1_51 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_68 :
    Nat :=
  ec73359_12287_1_57 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_33

@[reducible] noncomputable def ec73359_12287_1_71 :
    Nat :=
  ec73359_12287_1_40 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_78 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12287_1_67

@[reducible] noncomputable def ec73359_12287_1_79 :
    Nat :=
  ec73359_12287_1_52 ec73359_12287_1_14

@[reducible] noncomputable def ec73359_12287_1_80 :
    Nat :=
  ec73359_12287_1_45 ec73359_12287_1_11

@[reducible] noncomputable def ec73359_12287_1_81 :
    Nat :=
  Nat.mul (nat_lit 69) ec73359_12287_1_62

@[reducible] noncomputable def ec73359_12287_1_82 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12287_1_68

@[reducible] noncomputable def ec73359_12287_1_83 :
    Nat :=
  ec73359_12287_1_48 ec73359_12287_1_14

@[reducible] noncomputable def ec73359_12287_1_84 :
    Nat :=
  ec73359_12287_1_51 ec73359_12287_1_12

@[reducible] noncomputable def ec73359_12287_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_69

@[reducible] noncomputable def ec73359_12287_1_86 :
    Nat :=
  ec73359_12287_1_53 ec73359_12287_1_4

@[reducible] noncomputable def ec73359_12287_1_87 :
    Nat :=
  Nat.mul (nat_lit 10000) ec73359_12287_1_60

@[reducible] noncomputable def ec73359_12287_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_63

@[reducible] noncomputable def ec73359_12287_1_89 :
    Nat :=
  ec73359_12287_1_40 ec73359_12287_1_8

@[reducible] noncomputable def ec73359_12287_1_90 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12287_1_59

@[reducible] noncomputable def ec73359_12287_1_91 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12287_1_66

@[reducible] noncomputable def ec73359_12287_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_65

@[reducible] noncomputable def ec73359_12287_1_93 :
    Nat :=
  ec73359_12287_1_55 ec73359_12287_1_11

@[reducible] noncomputable def ec73359_12287_1_94 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12287_1_71

@[reducible] noncomputable def ec73359_12287_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15484204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15484204) (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15484204))

@[reducible] noncomputable def ec73359_12287_1_97 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_12287_1_86

@[reducible] noncomputable def ec73359_12287_1_98 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12287_1_93

@[reducible] noncomputable def ec73359_12287_1_99 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12287_1_83

@[reducible] noncomputable def ec73359_12287_1_100 :
    Nat :=
  Nat.mul (nat_lit 1000) ec73359_12287_1_79

@[reducible] noncomputable def ec73359_12287_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_88

@[reducible] noncomputable def ec73359_12287_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec73359_12287_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec73359_12287_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec73359_12287_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 430276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 430276) (nat_lit 1) ec73359_12287_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 430276))

@[reducible] noncomputable def ec73359_12287_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_92

@[reducible] noncomputable def ec73359_12287_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_85

@[reducible] noncomputable def ec73359_12287_1_109 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec73359_12287_1_94

@[reducible] noncomputable def ec73359_12287_1_111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec73359_12287_1_90

@[reducible] noncomputable def ec73359_12287_1_113 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec73359_12287_1_78

@[reducible] noncomputable def ec73359_12287_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_101

@[reducible] noncomputable def ec73359_12287_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_107

@[reducible] noncomputable def ec73359_12287_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_106

@[reducible] noncomputable def ec73359_12287_1_120 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec73359_12287_1_99

@[reducible] noncomputable def ec73359_12287_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_117

@[reducible] noncomputable def ec73359_12287_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_115

@[reducible] noncomputable def ec73359_12287_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_116

@[reducible] noncomputable def ec73359_12287_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_124

@[reducible] noncomputable def ec73359_12287_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 980) ec73359_12287_1_125

@[reducible] noncomputable def ec73359_12287_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_123

@[reducible] noncomputable def ec73359_12287_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_127

@[reducible] noncomputable def ec73359_12287_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_127

@[reducible] noncomputable def ec73359_12287_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_128

@[reducible] noncomputable def ec73359_12287_1_135 :
    Nat :=
  Nat.add ec73359_12287_1_80 ec73359_12287_1_91

@[reducible] noncomputable def ec73359_12287_1_137 :
    Nat :=
  ec73359_12287_1_130 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_126

@[reducible] noncomputable def ec73359_12287_1_141 :
    Nat :=
  Nat.add ec73359_12287_1_100 ec73359_12287_1_64

@[reducible] noncomputable def ec73359_12287_1_142 :
    Nat :=
  Nat.add ec73359_12287_1_82 ec73359_12287_1_84

@[reducible] noncomputable def ec73359_12287_1_143 :
    Nat :=
  Nat.add ec73359_12287_1_87 ec73359_12287_1_89

@[reducible] noncomputable def ec73359_12287_1_144 :
    Nat :=
  ec73359_12287_1_129 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_147 :
    Nat :=
  ec73359_12287_1_130 ec73359_12287_1_6

@[reducible] noncomputable def ec73359_12287_1_148 :
    Nat :=
  Nat.add ec73359_12287_1_81 ec73359_12287_1_97

@[reducible] noncomputable def ec73359_12287_1_149 :
    Nat :=
  ec73359_12287_1_129 ec73359_12287_1_6

@[reducible] noncomputable def ec73359_12287_1_150 :
    Nat :=
  Nat.mul (nat_lit 3) ec73359_12287_1_144

@[reducible] noncomputable def ec73359_12287_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_131

@[reducible] noncomputable def ec73359_12287_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_140

@[reducible] noncomputable def ec73359_12287_1_160 :
    Nat :=
  ec73359_12287_1_130 ec73359_12287_1_33

@[reducible] noncomputable def ec73359_12287_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 430276) ec73359_12287_1_153

@[reducible] noncomputable def ec73359_12287_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15484204) ec73359_12287_1_152

@[reducible] noncomputable def ec73359_12287_1_165 :
    Nat :=
  ec73359_12287_1_129 ec73359_12287_1_33

@[reducible] noncomputable def ec73359_12287_1_170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec73359_12287_1_162

@[reducible] noncomputable def ec73359_12287_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec73359_12287_1_162

@[reducible] noncomputable def ec73359_12287_1_173 :
    Nat :=
  Nat.mul (nat_lit 128) ec73359_12287_1_160

@[reducible] noncomputable def ec73359_12287_1_175 :
    Nat :=
  ec73359_12287_1_129 ec73359_12287_1_69

@[reducible] noncomputable def ec73359_12287_1_176 :
    Nat :=
  ec73359_12287_1_130 ec73359_12287_1_69

@[reducible] noncomputable def ec73359_12287_1_177 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12287_1_165

@[reducible] noncomputable def ec73359_12287_1_179 :
    Nat :=
  ec73359_12287_1_170 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_180 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12287_1_165

@[reducible] noncomputable def ec73359_12287_1_181 :
    Nat :=
  ec73359_12287_1_171 (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_183 :
    Nat :=
  ec73359_12287_1_129 ec73359_12287_1_85

@[reducible] noncomputable def ec73359_12287_1_184 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12287_1_175

@[reducible] noncomputable def ec73359_12287_1_185 :
    Nat :=
  Nat.mul (nat_lit 69) ec73359_12287_1_179

@[reducible] noncomputable def ec73359_12287_1_188 :
    Nat :=
  ec73359_12287_1_130 ec73359_12287_1_85

@[reducible] noncomputable def ec73359_12287_1_189 :
    Nat :=
  Nat.add (nat_lit 0) ec73359_12287_1_181

@[reducible] noncomputable def ec73359_12287_1_190 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec73359_12287_1_180

@[reducible] noncomputable def ec73359_12287_1_191 :
    Nat :=
  ec73359_12287_1_130 ec73359_12287_1_107

@[reducible] noncomputable def ec73359_12287_1_194 :
    Nat :=
  ec73359_12287_1_170 ec73359_12287_1_36

@[reducible] noncomputable def ec73359_12287_1_195 :
    Nat :=
  ec73359_12287_1_171 ec73359_12287_1_36

@[reducible] noncomputable def ec73359_12287_1_196 :
    Nat :=
  ec73359_12287_1_129 ec73359_12287_1_107

@[reducible] noncomputable def ec73359_12287_1_197 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13868)) ec73359_12287_1_189

@[reducible] noncomputable def ec73359_12287_1_199 :
    Nat :=
  ec73359_12287_1_171 ec73359_12287_1_63

@[reducible] noncomputable def ec73359_12287_1_200 :
    Nat :=
  Nat.mul (nat_lit 2) ec73359_12287_1_194

@[reducible] noncomputable def ec73359_12287_1_203 :
    Nat :=
  ec73359_12287_1_129 ec73359_12287_1_116

@[reducible] noncomputable def ec73359_12287_1_204 :
    Nat :=
  ec73359_12287_1_130 ec73359_12287_1_116

@[reducible] noncomputable def ec73359_12287_1_205 :
    Nat :=
  ec73359_12287_1_170 ec73359_12287_1_63

@[reducible] noncomputable def ec73359_12287_1_207 :
    Nat :=
  Nat.mul (nat_lit 100) ec73359_12287_1_199

@[reducible] noncomputable def ec73359_12287_1_208 :
    Nat :=
  ec73359_12287_1_130 ec73359_12287_1_125

@[reducible] noncomputable def ec73359_12287_1_209 :
    Nat :=
  ec73359_12287_1_129 ec73359_12287_1_125

@[reducible] noncomputable def ec73359_12287_1_210 :
    Nat :=
  ec73359_12287_1_171 ec73359_12287_1_88

@[reducible] noncomputable def ec73359_12287_1_211 :
    Nat :=
  Nat.mul (nat_lit 7) ec73359_12287_1_199

@[reducible] noncomputable def ec73359_12287_1_212 :
    Nat :=
  Nat.mul (nat_lit 594) ec73359_12287_1_205

@[reducible] noncomputable def ec73359_12287_1_214 :
    Nat :=
  ec73359_12287_1_170 ec73359_12287_1_88

@[reducible] noncomputable def ec73359_12287_1_216 :
    Nat :=
  ec73359_12287_1_170 ec73359_12287_1_101

@[reducible] noncomputable def ec73359_12287_1_217 :
    Nat :=
  ec73359_12287_1_171 ec73359_12287_1_101

@[reducible] noncomputable def ec73359_12287_1_220 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12287_1_214

@[reducible] noncomputable def ec73359_12287_1_226 :
    Nat :=
  ec73359_12287_1_170 ec73359_12287_1_115

@[reducible] noncomputable def ec73359_12287_1_231 :
    Nat :=
  ec73359_12287_1_171 ec73359_12287_1_115

@[reducible] noncomputable def ec73359_12287_1_236 :
    Nat :=
  ec73359_12287_1_171 ec73359_12287_1_124

@[reducible] noncomputable def ec73359_12287_1_237 :
    Nat :=
  ec73359_12287_1_170 ec73359_12287_1_124

@[reducible] noncomputable def ec73359_12287_1_240 :
    Nat :=
  ec73359_12287_1_170 ec73359_12287_1_126

@[reducible] noncomputable def ec73359_12287_1_241 :
    Nat :=
  ec73359_12287_1_171 ec73359_12287_1_126

@[reducible] noncomputable def ec73359_12287_1_242 :
    Nat :=
  Nat.mul (nat_lit 256) ec73359_12287_1_236

@[reducible] noncomputable def ec73359_12287_1_244 :
    Nat :=
  Nat.mul (nat_lit 4) ec73359_12287_1_237

@[reducible] noncomputable def ec73359_12287_1_252 :
    Nat :=
  ec73359_12287_1_171 ec73359_12287_1_140

@[reducible] noncomputable def ec73359_12287_1_254 :
    Nat :=
  ec73359_12287_1_170 ec73359_12287_1_140

@[reducible] noncomputable def ec73359_12287_1_259 :
    Nat :=
  ec73359_12287_1_171 ec73359_12287_1_153

@[reducible] noncomputable def ec73359_12287_1_261 :
    Nat :=
  ec73359_12287_1_170 ec73359_12287_1_153

@[reducible] noncomputable def ec73359_12287_1_263 :
    Nat :=
  Nat.add ec73359_12287_1_147 ec73359_12287_1_177

@[reducible] noncomputable def ec73359_12287_1_277 :
    Nat :=
  ec73359_12287_1_15 ec73359_12287_1_263

@[reducible] noncomputable def ec73359_12287_1_287 :
    Nat :=
  Nat.add ec73359_12287_1_204 ec73359_12287_1_150

@[reducible] noncomputable def ec73359_12287_1_288 :
    Nat :=
  Nat.add ec73359_12287_1_176 ec73359_12287_1_183

@[reducible] noncomputable def ec73359_12287_1_293 :
    Nat :=
  Nat.add ec73359_12287_1_208 ec73359_12287_1_149

@[reducible] noncomputable def ec73359_12287_1_295 :
    Nat :=
  Nat.add ec73359_12287_1_173 ec73359_12287_1_196

@[reducible] noncomputable def ec73359_12287_1_299 :
    Nat :=
  ec73359_12287_1_15 ec73359_12287_1_287

@[reducible] noncomputable def ec73359_12287_1_300 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec73359_12287_1_288

@[reducible] noncomputable def ec73359_12287_1_301 :
    Nat :=
  Nat.add ec73359_12287_1_191 ec73359_12287_1_184

@[reducible] noncomputable def ec73359_12287_1_308 :
    Nat :=
  ec73359_12287_1_15 ec73359_12287_1_293

@[reducible] noncomputable def ec73359_12287_1_320 :
    Nat :=
  Nat.add ec73359_12287_1_185 ec73359_12287_1_207

@[reducible] noncomputable def ec73359_12287_1_325 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 200)) ec73359_12287_1_320

@[reducible] noncomputable def ec73359_12287_1_329 :
    Nat :=
  Nat.add ec73359_12287_1_205 ec73359_12287_1_210

@[reducible] noncomputable def ec73359_12287_1_330 :
    Nat :=
  Nat.add ec73359_12287_1_203 ec73359_12287_1_209

@[reducible] noncomputable def ec73359_12287_1_333 :
    Nat :=
  Nat.add ec73359_12287_1_226 ec73359_12287_1_195

@[reducible] noncomputable def ec73359_12287_1_335 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec73359_12287_1_329

@[reducible] noncomputable def ec73359_12287_1_338 :
    Nat :=
  ec73359_12287_1_5 ec73359_12287_1_333

@[reducible] noncomputable def ec73359_12287_1_340 :
    Nat :=
  Nat.add ec73359_12287_1_220 ec73359_12287_1_216

@[reducible] noncomputable def ec73359_12287_1_349 :
    Nat :=
  Nat.add ec73359_12287_1_200 ec73359_12287_1_252

@[reducible] noncomputable def ec73359_12287_1_350 :
    Nat :=
  Nat.add ec73359_12287_1_212 ec73359_12287_1_242

@[reducible] noncomputable def ec73359_12287_1_352 :
    Nat :=
  Nat.add ec73359_12287_1_244 ec73359_12287_1_217

@[reducible] noncomputable def ec73359_12287_1_355 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec73359_12287_1_350

@[reducible] noncomputable def ec73359_12287_1_357 :
    Nat :=
  ec73359_12287_1_5 ec73359_12287_1_349

@[reducible] noncomputable def ec73359_12287_1_360 :
    Nat :=
  ec73359_12287_1_5 ec73359_12287_1_352

@[reducible] noncomputable def ec73359_12287_1_366 :
    Nat :=
  Nat.add ec73359_12287_1_261 ec73359_12287_1_231

@[reducible] noncomputable def ec73359_12287_1_371 :
    Nat :=
  Nat.add ec73359_12287_1_190 ec73359_12287_1_295

@[reducible] noncomputable def ec73359_12287_1_372 :
    Nat :=
  Nat.add ec73359_12287_1_240 ec73359_12287_1_254

@[reducible] noncomputable def ec73359_12287_1_380 :
    Nat :=
  ec73359_12287_1_5 ec73359_12287_1_366

@[reducible] noncomputable def ec73359_12287_1_384 :
    Nat :=
  ec73359_12287_1_5 ec73359_12287_1_372

@[reducible] noncomputable def ec73359_12287_1_393 :
    Nat :=
  Nat.add ec73359_12287_1_188 ec73359_12287_1_330

@[reducible] noncomputable def ec73359_12287_1_396 :
    Nat :=
  ec73359_12287_1_15 ec73359_12287_1_393

@[reducible] noncomputable def ec73359_12287_1_400 :
    Nat :=
  Nat.add ec73359_12287_1_277 ec73359_12287_1_299

@[reducible] noncomputable def ec73359_12287_1_403 :
    Nat :=
  Nat.add ec73359_12287_1_355 ec73359_12287_1_197

@[reducible] noncomputable def ec73359_12287_1_405 :
    Nat :=
  Nat.add ec73359_12287_1_300 ec73359_12287_1_301

@[reducible] noncomputable def ec73359_12287_1_407 :
    Nat :=
  Nat.add ec73359_12287_1_340 ec73359_12287_1_259

@[reducible] noncomputable def ec73359_12287_1_408 :
    Nat :=
  ec73359_12287_1_5 ec73359_12287_1_407

@[reducible] noncomputable def ec73359_12287_1_434 :
    Nat :=
  Nat.add ec73359_12287_1_360 ec73359_12287_1_338

@[reducible] noncomputable def ec73359_12287_1_438 :
    Nat :=
  Nat.add ec73359_12287_1_396 ec73359_12287_1_308

@[reducible] noncomputable def ec73359_12287_1_463 :
    Nat :=
  Nat.add ec73359_12287_1_400 ec73359_12287_1_371

@[reducible] noncomputable def ec73359_12287_1_466 :
    Nat :=
  Nat.add ec73359_12287_1_380 ec73359_12287_1_408

@[reducible] noncomputable def ec73359_12287_1_473 :
    Nat :=
  Nat.add ec73359_12287_1_335 ec73359_12287_1_434

@[reducible] noncomputable def ec73359_12287_1_483 :
    Nat :=
  Nat.add ec73359_12287_1_405 ec73359_12287_1_438

@[reducible] noncomputable def ec73359_12287_1_485 :
    Nat :=
  Nat.add ec73359_12287_1_357 ec73359_12287_1_466

@[reducible] noncomputable def ec73359_12287_1_516 :
    Nat :=
  Nat.add ec73359_12287_1_485 ec73359_12287_1_473

@[reducible] noncomputable def ec73359_13280_1_1 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false OAI.NumberTheory.ExtendedRiemannHypothesis.apertureMass

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Extract
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packet structure of a high seed

Extraction from the last fork. See "Geometry of the last multiplication".
-/

noncomputable section

/-! ## Numerical clock geometry -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

@[reducible] noncomputable def _root_.ec4519_1151_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4519_1151_1_0

@[reducible] noncomputable def _root_.ec4519_1151_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_1

@[reducible] noncomputable def _root_.ec4519_1151_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec4519_1151_1_2

@[reducible] noncomputable def _root_.ec4519_1151_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_1151_1_3

@[reducible] noncomputable def _root_.ec4519_1151_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1151_1_15

@[reducible] noncomputable def _root_.ec4519_1151_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1151_1_20

@[reducible] noncomputable def _root_.ec4519_1151_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1151_1_15

@[reducible] noncomputable def _root_.ec4519_1151_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1151_1_19

@[reducible] noncomputable def _root_.ec4519_1151_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1151_1_19

@[reducible] noncomputable def _root_.ec4519_1151_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1151_1_20

@[reducible] noncomputable def _root_.ec4519_1151_1_31 :
    Nat :=
  ec4519_1151_1_29 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_17

@[reducible] noncomputable def _root_.ec4519_1151_1_33 :
    Nat :=
  ec4519_1151_1_26 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_34 :
    Nat :=
  ec4519_1151_1_24 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_35 :
    Nat :=
  ec4519_1151_1_28 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_36 :
    Nat :=
  ec4519_1151_1_30 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_37 :
    Nat :=
  ec4519_1151_1_25 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_39 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1151_1_34

@[reducible] noncomputable def _root_.ec4519_1151_1_40 :
    Nat :=
  ec4519_1151_1_24 ec4519_1151_1_0

@[reducible] noncomputable def _root_.ec4519_1151_1_41 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1151_1_35

@[reducible] noncomputable def _root_.ec4519_1151_1_42 :
    Nat :=
  Nat.mul (nat_lit 100) ec4519_1151_1_31

@[reducible] noncomputable def _root_.ec4519_1151_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_32

@[reducible] noncomputable def _root_.ec4519_1151_1_44 :
    Nat :=
  ec4519_1151_1_28 ec4519_1151_1_2

@[reducible] noncomputable def _root_.ec4519_1151_1_45 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4519_1151_1_36

@[reducible] noncomputable def _root_.ec4519_1151_1_46 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1151_1_37

@[reducible] noncomputable def _root_.ec4519_1151_1_47 :
    Nat :=
  ec4519_1151_1_25 ec4519_1151_1_3

@[reducible] noncomputable def _root_.ec4519_1151_1_48 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1151_1_33

@[reducible] noncomputable def _root_.ec4519_1151_1_49 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8259504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) (nat_lit 1) ec4519_1151_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8259504))

@[reducible] noncomputable def _root_.ec4519_1151_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec4519_1151_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec4519_1151_1_51 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec4519_1151_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec4519_1151_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_43

@[reducible] noncomputable def _root_.ec4519_1151_1_53 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec4519_1151_1_46

@[reducible] noncomputable def _root_.ec4519_1151_1_54 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec4519_1151_1_41

@[reducible] noncomputable def _root_.ec4519_1151_1_56 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec4519_1151_1_39

@[reducible] noncomputable def _root_.ec4519_1151_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_52

@[reducible] noncomputable def _root_.ec4519_1151_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_57

@[reducible] noncomputable def _root_.ec4519_1151_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_58

@[reducible] noncomputable def _root_.ec4519_1151_1_61 :
    Nat :=
  Nat.add ec4519_1151_1_42 ec4519_1151_1_44

@[reducible] noncomputable def _root_.ec4519_1151_1_62 :
    Nat :=
  Nat.add ec4519_1151_1_45 ec4519_1151_1_47

@[reducible] noncomputable def _root_.ec4519_1151_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_59

@[reducible] noncomputable def _root_.ec4519_1151_1_65 :
    Nat :=
  Nat.add ec4519_1151_1_48 ec4519_1151_1_40

@[reducible] noncomputable def _root_.ec4519_1151_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_63

@[reducible] noncomputable def _root_.ec4519_1151_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_69

@[reducible] noncomputable def _root_.ec4519_1151_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_70

@[reducible] noncomputable def _root_.ec4519_1151_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_71

@[reducible] noncomputable def _root_.ec4519_1151_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_72

@[reducible] noncomputable def _root_.ec4519_1151_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_73

@[reducible] noncomputable def _root_.ec4519_1151_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_75

@[reducible] noncomputable def _root_.ec4519_1151_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1151_1_76

@[reducible] noncomputable def _root_.ec4519_1151_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1151_1_76

@[reducible] noncomputable def _root_.ec4519_1151_1_79 :
    Nat :=
  ec4519_1151_1_77 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_80 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4519_1151_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec4519_1151_1_0 ec4519_1151_1_67 ec4519_1151_1_50

@[reducible] noncomputable def _root_.ec4519_1151_1_81 :
    Nat :=
  ec4519_1151_1_78 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_83 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1151_1_79

@[reducible] noncomputable def _root_.ec4519_1151_1_84 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_1

@[reducible] noncomputable def _root_.ec4519_1151_1_85 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_1

@[reducible] noncomputable def _root_.ec4519_1151_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8259504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8259504) ec4519_1151_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_1 ec4519_1151_1_68 ec4519_1151_1_49

@[reducible] noncomputable def _root_.ec4519_1151_1_88 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_17

@[reducible] noncomputable def _root_.ec4519_1151_1_89 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_17

@[reducible] noncomputable def _root_.ec4519_1151_1_90 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_1151_1_84

@[reducible] noncomputable def _root_.ec4519_1151_1_91 :
    Nat :=
  ec4519_1151_1_6 ec4519_1151_1_83

@[reducible] noncomputable def _root_.ec4519_1151_1_92 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_32

@[reducible] noncomputable def _root_.ec4519_1151_1_93 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_32

@[reducible] noncomputable def _root_.ec4519_1151_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80

@[reducible] noncomputable def _root_.ec4519_1151_1_98 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_43

@[reducible] noncomputable def _root_.ec4519_1151_1_99 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_43

@[reducible] noncomputable def _root_.ec4519_1151_1_100 :
    Nat :=
  Nat.mul (nat_lit 210) ec4519_1151_1_93

@[reducible] noncomputable def _root_.ec4519_1151_1_101 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_52

@[reducible] noncomputable def _root_.ec4519_1151_1_102 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_52

@[reducible] noncomputable def _root_.ec4519_1151_1_103 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_57

@[reducible] noncomputable def _root_.ec4519_1151_1_104 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_57

@[reducible] noncomputable def _root_.ec4519_1151_1_105 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_58

@[reducible] noncomputable def _root_.ec4519_1151_1_106 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_58

@[reducible] noncomputable def _root_.ec4519_1151_1_107 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_59

@[reducible] noncomputable def _root_.ec4519_1151_1_108 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_59

@[reducible] noncomputable def _root_.ec4519_1151_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_1151_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec4519_1151_1_3 ec4519_1151_1_82 ec4519_1151_1_51

@[reducible] noncomputable def _root_.ec4519_1151_1_110 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_63

@[reducible] noncomputable def _root_.ec4519_1151_1_111 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_63

@[reducible] noncomputable def _root_.ec4519_1151_1_112 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_69

@[reducible] noncomputable def _root_.ec4519_1151_1_113 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_69

@[reducible] noncomputable def _root_.ec4519_1151_1_114 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_70

@[reducible] noncomputable def _root_.ec4519_1151_1_115 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_70

@[reducible] noncomputable def _root_.ec4519_1151_1_116 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109

@[reducible] noncomputable def _root_.ec4519_1151_1_119 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_1151_1_114

@[reducible] noncomputable def _root_.ec4519_1151_1_120 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1151_1_114

@[reducible] noncomputable def _root_.ec4519_1151_1_122 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_71

@[reducible] noncomputable def _root_.ec4519_1151_1_123 :
    Nat :=
  Nat.mul (nat_lit 3) ec4519_1151_1_115

@[reducible] noncomputable def _root_.ec4519_1151_1_124 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_71

@[reducible] noncomputable def _root_.ec4519_1151_1_125 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_72

@[reducible] noncomputable def _root_.ec4519_1151_1_126 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_72

@[reducible] noncomputable def _root_.ec4519_1151_1_127 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_73

@[reducible] noncomputable def _root_.ec4519_1151_1_128 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_73

@[reducible] noncomputable def _root_.ec4519_1151_1_129 :
    Nat :=
  ec4519_1151_1_78 ec4519_1151_1_75

@[reducible] noncomputable def _root_.ec4519_1151_1_130 :
    Nat :=
  ec4519_1151_1_77 ec4519_1151_1_75

@[reducible] noncomputable def _root_.ec4519_1151_1_131 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_1151_1_130

@[reducible] noncomputable def _root_.ec4519_1151_1_132 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_1151_1_129

@[reducible] noncomputable def _root_.ec4519_1151_1_133 :
    Nat :=
  Nat.mul (nat_lit 3) ec4519_1151_1_130

@[reducible] noncomputable def _root_.ec4519_1151_1_134 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1151_1_129

@[reducible] noncomputable def _root_.ec4519_1151_1_135 :
    Nat :=
  Nat.add ec4519_1151_1_81 ec4519_1151_1_85

@[reducible] noncomputable def _root_.ec4519_1151_1_136 :
    Nat :=
  ec4519_1151_1_6 ec4519_1151_1_135

@[reducible] noncomputable def _root_.ec4519_1151_1_137 :
    Nat :=
  Nat.add ec4519_1151_1_100 ec4519_1151_1_88

@[reducible] noncomputable def _root_.ec4519_1151_1_138 :
    Nat :=
  Nat.add ec4519_1151_1_98 ec4519_1151_1_92

@[reducible] noncomputable def _root_.ec4519_1151_1_139 :
    Nat :=
  ec4519_1151_1_4 ec4519_1151_1_137

@[reducible] noncomputable def _root_.ec4519_1151_1_140 :
    Nat :=
  ec4519_1151_1_5 ec4519_1151_1_138

@[reducible] noncomputable def _root_.ec4519_1151_1_141 :
    Nat :=
  Nat.add ec4519_1151_1_89 ec4519_1151_1_105

@[reducible] noncomputable def _root_.ec4519_1151_1_142 :
    Nat :=
  Nat.add ec4519_1151_1_103 ec4519_1151_1_92

@[reducible] noncomputable def _root_.ec4519_1151_1_143 :
    Nat :=
  ec4519_1151_1_4 ec4519_1151_1_141

@[reducible] noncomputable def _root_.ec4519_1151_1_144 :
    Nat :=
  ec4519_1151_1_4 ec4519_1151_1_142

@[reducible] noncomputable def _root_.ec4519_1151_1_145 :
    Nat :=
  Nat.add ec4519_1151_1_84 ec4519_1151_1_115

@[reducible] noncomputable def _root_.ec4519_1151_1_146 :
    Nat :=
  Nat.add ec4519_1151_1_107 ec4519_1151_1_99

@[reducible] noncomputable def _root_.ec4519_1151_1_147 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 213759)) ec4519_1151_1_145

@[reducible] noncomputable def _root_.ec4519_1151_1_148 :
    Nat :=
  ec4519_1151_1_5 ec4519_1151_1_146

@[reducible] noncomputable def _root_.ec4519_1151_1_149 :
    Nat :=
  Nat.add ec4519_1151_1_101 ec4519_1151_1_111

@[reducible] noncomputable def _root_.ec4519_1151_1_150 :
    Nat :=
  Nat.add ec4519_1151_1_102 ec4519_1151_1_112

@[reducible] noncomputable def _root_.ec4519_1151_1_151 :
    Nat :=
  Nat.add ec4519_1151_1_90 ec4519_1151_1_131

@[reducible] noncomputable def _root_.ec4519_1151_1_152 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 834)) ec4519_1151_1_151

@[reducible] noncomputable def _root_.ec4519_1151_1_154 :
    Nat :=
  Nat.add ec4519_1151_1_119 ec4519_1151_1_124

@[reducible] noncomputable def _root_.ec4519_1151_1_155 :
    Nat :=
  Nat.add ec4519_1151_1_120 ec4519_1151_1_125

@[reducible] noncomputable def _root_.ec4519_1151_1_156 :
    Nat :=
  Nat.add ec4519_1151_1_123 ec4519_1151_1_127

@[reducible] noncomputable def _root_.ec4519_1151_1_157 :
    Nat :=
  Nat.add ec4519_1151_1_132 ec4519_1151_1_122

@[reducible] noncomputable def _root_.ec4519_1151_1_158 :
    Nat :=
  Nat.add ec4519_1151_1_134 ec4519_1151_1_126

@[reducible] noncomputable def _root_.ec4519_1151_1_159 :
    Nat :=
  ec4519_1151_1_5 ec4519_1151_1_157

@[reducible] noncomputable def _root_.ec4519_1151_1_160 :
    Nat :=
  Nat.add ec4519_1151_1_128 ec4519_1151_1_133

@[reducible] noncomputable def _root_.ec4519_1151_1_161 :
    Nat :=
  ec4519_1151_1_4 ec4519_1151_1_158

@[reducible] noncomputable def _root_.ec4519_1151_1_162 :
    Nat :=
  Nat.add ec4519_1151_1_144 ec4519_1151_1_91

@[reducible] noncomputable def _root_.ec4519_1151_1_163 :
    Nat :=
  ec4519_1151_1_4 ec4519_1151_1_160

@[reducible] noncomputable def _root_.ec4519_1151_1_164 :
    Nat :=
  Nat.add ec4519_1151_1_149 ec4519_1151_1_104

@[reducible] noncomputable def _root_.ec4519_1151_1_165 :
    Nat :=
  ec4519_1151_1_4 ec4519_1151_1_164

@[reducible] noncomputable def _root_.ec4519_1151_1_166 :
    Nat :=
  Nat.add ec4519_1151_1_106 ec4519_1151_1_150

@[reducible] noncomputable def _root_.ec4519_1151_1_167 :
    Nat :=
  ec4519_1151_1_4 ec4519_1151_1_166

@[reducible] noncomputable def _root_.ec4519_1151_1_168 :
    Nat :=
  Nat.add ec4519_1151_1_136 ec4519_1151_1_139

@[reducible] noncomputable def _root_.ec4519_1151_1_170 :
    Nat :=
  Nat.add ec4519_1151_1_154 ec4519_1151_1_108

@[reducible] noncomputable def _root_.ec4519_1151_1_171 :
    Nat :=
  ec4519_1151_1_5 ec4519_1151_1_170

@[reducible] noncomputable def _root_.ec4519_1151_1_172 :
    Nat :=
  Nat.add ec4519_1151_1_155 ec4519_1151_1_110

@[reducible] noncomputable def _root_.ec4519_1151_1_173 :
    Nat :=
  ec4519_1151_1_4 ec4519_1151_1_172

@[reducible] noncomputable def _root_.ec4519_1151_1_174 :
    Nat :=
  Nat.add ec4519_1151_1_113 ec4519_1151_1_156

@[reducible] noncomputable def _root_.ec4519_1151_1_175 :
    Nat :=
  ec4519_1151_1_4 ec4519_1151_1_174

@[reducible] noncomputable def _root_.ec4519_1151_1_176 :
    Nat :=
  Nat.add ec4519_1151_1_152 ec4519_1151_1_140

@[reducible] noncomputable def _root_.ec4519_1151_1_177 :
    Nat :=
  Nat.add ec4519_1151_1_147 ec4519_1151_1_159

@[reducible] noncomputable def _root_.ec4519_1151_1_178 :
    Nat :=
  Nat.add ec4519_1151_1_167 ec4519_1151_1_143

@[reducible] noncomputable def _root_.ec4519_1151_1_179 :
    Nat :=
  Nat.add ec4519_1151_1_161 ec4519_1151_1_163

@[reducible] noncomputable def _root_.ec4519_1151_1_180 :
    Nat :=
  Nat.add ec4519_1151_1_148 ec4519_1151_1_171

@[reducible] noncomputable def _root_.ec4519_1151_1_181 :
    Nat :=
  Nat.add ec4519_1151_1_162 ec4519_1151_1_168

@[reducible] noncomputable def _root_.ec4519_1151_1_182 :
    Nat :=
  Nat.add ec4519_1151_1_173 ec4519_1151_1_175

@[reducible] noncomputable def _root_.ec4519_1151_1_183 :
    Nat :=
  Nat.add ec4519_1151_1_165 ec4519_1151_1_178

@[reducible] noncomputable def _root_.ec4519_1151_1_184 :
    Nat :=
  Nat.add ec4519_1151_1_177 ec4519_1151_1_179

@[reducible] noncomputable def _root_.ec4519_1151_1_185 :
    Nat :=
  Nat.add ec4519_1151_1_176 ec4519_1151_1_183

@[reducible] noncomputable def _root_.ec4519_1151_1_186 :
    Nat :=
  Nat.add ec4519_1151_1_180 ec4519_1151_1_182

@[reducible] noncomputable def _root_.ec4519_1151_1_187 :
    Nat :=
  Nat.add ec4519_1151_1_181 ec4519_1151_1_186

@[reducible] noncomputable def _root_.ec4519_1151_1_188 :
    Nat :=
  Nat.add ec4519_1151_1_184 ec4519_1151_1_185

@[reducible] noncomputable def _root_.ec4519_1231_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1231_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1231_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_1231_1_3

@[reducible] noncomputable def _root_.ec4519_1231_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_1

@[reducible] noncomputable def _root_.ec4519_1231_1_15 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1231_1_9

@[reducible] noncomputable def _root_.ec4519_1231_1_17 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1231_1_9

@[reducible] noncomputable def _root_.ec4519_1231_1_18 :
    Nat :=
  ec4519_1231_1_17 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1231_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_12

@[reducible] noncomputable def _root_.ec4519_1231_1_20 :
    Nat :=
  ec4519_1231_1_15 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1231_1_21 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1231_1_18

@[reducible] noncomputable def _root_.ec4519_1231_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_19

@[reducible] noncomputable def _root_.ec4519_1231_1_23 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4519_1231_1_20

@[reducible] noncomputable def _root_.ec4519_1231_1_24 :
    Nat :=
  ec4519_1231_1_17 ec4519_1231_1_3

@[reducible] noncomputable def _root_.ec4519_1231_1_25 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8862576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8862576) (nat_lit 1) ec4519_1231_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8862576))

@[reducible] noncomputable def _root_.ec4519_1231_1_26 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec4519_1231_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec4519_1231_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_22

@[reducible] noncomputable def _root_.ec4519_1231_1_29 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec4519_1231_1_21

@[reducible] noncomputable def _root_.ec4519_1231_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_27

@[reducible] noncomputable def _root_.ec4519_1231_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_30

@[reducible] noncomputable def _root_.ec4519_1231_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_31

@[reducible] noncomputable def _root_.ec4519_1231_1_34 :
    Nat :=
  Nat.add ec4519_1231_1_23 ec4519_1231_1_24

@[reducible] noncomputable def _root_.ec4519_1231_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_32

@[reducible] noncomputable def _root_.ec4519_1231_1_36 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8862576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8862576) ec4519_1231_1_1 ec4519_1231_1_5 ec4519_1231_1_25

@[reducible] noncomputable def _root_.ec4519_1231_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_35

@[reducible] noncomputable def _root_.ec4519_1231_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1231_1_37

@[reducible] noncomputable def _root_.ec4519_1231_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1231_1_37

@[reducible] noncomputable def _root_.ec4519_1231_1_41 :
    Nat :=
  ec4519_1231_1_39 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1231_1_42 :
    Nat :=
  ec4519_1231_1_40 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1231_1_43 :
    Nat :=
  ec4519_1231_1_40 ec4519_1231_1_1

@[reducible] noncomputable def _root_.ec4519_1231_1_44 :
    Nat :=
  ec4519_1231_1_39 ec4519_1231_1_1

@[reducible] noncomputable def _root_.ec4519_1231_1_45 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1231_1_42

@[reducible] noncomputable def _root_.ec4519_1231_1_46 :
    Nat :=
  ec4519_1231_1_39 ec4519_1231_1_12

@[reducible] noncomputable def _root_.ec4519_1231_1_47 :
    Nat :=
  ec4519_1231_1_40 ec4519_1231_1_12

@[reducible] noncomputable def _root_.ec4519_1231_1_48 :
    Nat :=
  ec4519_1231_1_2 ec4519_1231_1_45

@[reducible] noncomputable def _root_.ec4519_1231_1_49 :
    Nat :=
  ec4519_1231_1_39 ec4519_1231_1_19

@[reducible] noncomputable def _root_.ec4519_1231_1_50 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_1231_1_46

@[reducible] noncomputable def _root_.ec4519_1231_1_52 :
    Nat :=
  ec4519_1231_1_40 ec4519_1231_1_19

@[reducible] noncomputable def _root_.ec4519_1231_1_53 :
    Nat :=
  ec4519_1231_1_40 ec4519_1231_1_22

@[reducible] noncomputable def _root_.ec4519_1231_1_54 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_1231_1_49

@[reducible] noncomputable def _root_.ec4519_1231_1_55 :
    Nat :=
  ec4519_1231_1_39 ec4519_1231_1_22

@[reducible] noncomputable def _root_.ec4519_1231_1_56 :
    Nat :=
  ec4519_1231_1_39 ec4519_1231_1_27

@[reducible] noncomputable def _root_.ec4519_1231_1_57 :
    Nat :=
  ec4519_1231_1_40 ec4519_1231_1_27

@[reducible] noncomputable def _root_.ec4519_1231_1_58 :
    Nat :=
  ec4519_1231_1_39 ec4519_1231_1_30

@[reducible] noncomputable def _root_.ec4519_1231_1_59 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_1231_1_56

@[reducible] noncomputable def _root_.ec4519_1231_1_60 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_1231_1_57

@[reducible] noncomputable def _root_.ec4519_1231_1_61 :
    Nat :=
  ec4519_1231_1_40 ec4519_1231_1_30

@[reducible] noncomputable def _root_.ec4519_1231_1_63 :
    Nat :=
  ec4519_1231_1_40 ec4519_1231_1_31

@[reducible] noncomputable def _root_.ec4519_1231_1_64 :
    Nat :=
  ec4519_1231_1_39 ec4519_1231_1_31

@[reducible] noncomputable def _root_.ec4519_1231_1_66 :
    Nat :=
  Nat.mul (nat_lit 2000) ec4519_1231_1_64

@[reducible] noncomputable def _root_.ec4519_1231_1_67 :
    Nat :=
  Nat.mul (nat_lit 210) ec4519_1231_1_63

@[reducible] noncomputable def _root_.ec4519_1231_1_68 :
    Nat :=
  ec4519_1231_1_39 ec4519_1231_1_32

@[reducible] noncomputable def _root_.ec4519_1231_1_69 :
    Nat :=
  ec4519_1231_1_40 ec4519_1231_1_32

@[reducible] noncomputable def _root_.ec4519_1231_1_70 :
    Nat :=
  ec4519_1231_1_39 ec4519_1231_1_35

@[reducible] noncomputable def _root_.ec4519_1231_1_71 :
    Nat :=
  ec4519_1231_1_40 ec4519_1231_1_35

@[reducible] noncomputable def _root_.ec4519_1231_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8862576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8862576) ec4519_1231_1_12 ec4519_1231_1_38 ec4519_1231_1_36

@[reducible] noncomputable def _root_.ec4519_1231_1_73 :
    Nat :=
  Nat.add ec4519_1231_1_41 ec4519_1231_1_47

@[reducible] noncomputable def _root_.ec4519_1231_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_1231_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec4519_1231_1_3 ec4519_1231_1_62 ec4519_1231_1_26

@[reducible] noncomputable def _root_.ec4519_1231_1_75 :
    Nat :=
  ec4519_1231_1_2 ec4519_1231_1_73

@[reducible] noncomputable def _root_.ec4519_1231_1_76 :
    Nat :=
  Nat.add ec4519_1231_1_46 ec4519_1231_1_52

@[reducible] noncomputable def _root_.ec4519_1231_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74

@[reducible] noncomputable def _root_.ec4519_1231_1_81 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 229119)) ec4519_1231_1_76

@[reducible] noncomputable def _root_.ec4519_1231_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8862576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8862576) ec4519_1231_1_19 ec4519_1231_1_7 ec4519_1231_1_72

@[reducible] noncomputable def _root_.ec4519_1231_1_83 :
    Nat :=
  Nat.add ec4519_1231_1_54 ec4519_1231_1_55

@[reducible] noncomputable def _root_.ec4519_1231_1_84 :
    Nat :=
  Nat.add ec4519_1231_1_50 ec4519_1231_1_60

@[reducible] noncomputable def _root_.ec4519_1231_1_85 :
    Nat :=
  Nat.add ec4519_1231_1_59 ec4519_1231_1_53

@[reducible] noncomputable def _root_.ec4519_1231_1_86 :
    Nat :=
  Nat.add ec4519_1231_1_44 ec4519_1231_1_71

@[reducible] noncomputable def _root_.ec4519_1231_1_87 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 894)) ec4519_1231_1_84

@[reducible] noncomputable def _root_.ec4519_1231_1_88 :
    Nat :=
  ec4519_1231_1_0 ec4519_1231_1_86

@[reducible] noncomputable def _root_.ec4519_1231_1_89 :
    Nat :=
  ec4519_1231_1_0 ec4519_1231_1_85

@[reducible] noncomputable def _root_.ec4519_1231_1_90 :
    Nat :=
  Nat.add ec4519_1231_1_58 ec4519_1231_1_69

@[reducible] noncomputable def _root_.ec4519_1231_1_91 :
    Nat :=
  Nat.add ec4519_1231_1_66 ec4519_1231_1_61

@[reducible] noncomputable def _root_.ec4519_1231_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8862576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8862576) ec4519_1231_1_22 ec4519_1231_1_8 ec4519_1231_1_82

@[reducible] noncomputable def _root_.ec4519_1231_1_93 :
    Nat :=
  ec4519_1231_1_4 ec4519_1231_1_90

@[reducible] noncomputable def _root_.ec4519_1231_1_94 :
    Nat :=
  ec4519_1231_1_4 ec4519_1231_1_91

@[reducible] noncomputable def _root_.ec4519_1231_1_95 :
    Nat :=
  Nat.add ec4519_1231_1_70 ec4519_1231_1_63

@[reducible] noncomputable def _root_.ec4519_1231_1_96 :
    Nat :=
  Nat.add ec4519_1231_1_68 ec4519_1231_1_67

@[reducible] noncomputable def _root_.ec4519_1231_1_97 :
    Nat :=
  ec4519_1231_1_0 ec4519_1231_1_95

@[reducible] noncomputable def _root_.ec4519_1231_1_98 :
    Nat :=
  ec4519_1231_1_4 ec4519_1231_1_96

@[reducible] noncomputable def _root_.ec4519_1231_1_99 :
    Nat :=
  Nat.add ec4519_1231_1_83 ec4519_1231_1_43

@[reducible] noncomputable def _root_.ec4519_1231_1_100 :
    Nat :=
  ec4519_1231_1_0 ec4519_1231_1_99

@[reducible] noncomputable def _root_.ec4519_1231_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8862576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8862576) ec4519_1231_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8862576) ec4519_1231_1_27 ec4519_1231_1_6 ec4519_1231_1_92

@[reducible] noncomputable def _root_.ec4519_1231_1_102 :
    Nat :=
  Nat.add ec4519_1231_1_93 ec4519_1231_1_48

@[reducible] noncomputable def _root_.ec4519_1231_1_103 :
    Nat :=
  Nat.add ec4519_1231_1_87 ec4519_1231_1_97

@[reducible] noncomputable def _root_.ec4519_1231_1_104 :
    Nat :=
  Nat.add ec4519_1231_1_100 ec4519_1231_1_81

@[reducible] noncomputable def _root_.ec4519_1231_1_105 :
    Nat :=
  Nat.add ec4519_1231_1_94 ec4519_1231_1_98

@[reducible] noncomputable def _root_.ec4519_1231_1_107 :
    Nat :=
  Nat.add ec4519_1231_1_75 ec4519_1231_1_105

@[reducible] noncomputable def _root_.ec4519_1231_1_108 :
    Nat :=
  Nat.add ec4519_1231_1_89 ec4519_1231_1_103

@[reducible] noncomputable def _root_.ec4519_1231_1_109 :
    Nat :=
  Nat.add ec4519_1231_1_88 ec4519_1231_1_104

@[reducible] noncomputable def _root_.ec4519_1231_1_110 :
    Nat :=
  Nat.add ec4519_1231_1_102 ec4519_1231_1_107

@[reducible] noncomputable def _root_.ec4519_1231_1_111 :
    Nat :=
  Nat.add ec4519_1231_1_109 ec4519_1231_1_108

@[reducible] noncomputable def _root_.ec4519_1313_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1313_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1313_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_1313_1_2

@[reducible] noncomputable def _root_.ec4519_1313_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_3

@[reducible] noncomputable def _root_.ec4519_1313_1_15 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1313_1_12

@[reducible] noncomputable def _root_.ec4519_1313_1_18 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1313_1_12

@[reducible] noncomputable def _root_.ec4519_1313_1_19 :
    Nat :=
  ec4519_1313_1_18 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1313_1_20 :
    Nat :=
  ec4519_1313_1_15 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1313_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_14

@[reducible] noncomputable def _root_.ec4519_1313_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_21

@[reducible] noncomputable def _root_.ec4519_1313_1_23 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1313_1_19

@[reducible] noncomputable def _root_.ec4519_1313_1_24 :
    Nat :=
  ec4519_1313_1_18 ec4519_1313_1_2

@[reducible] noncomputable def _root_.ec4519_1313_1_25 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4519_1313_1_20

@[reducible] noncomputable def _root_.ec4519_1313_1_26 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec4519_1313_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec4519_1313_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_22

@[reducible] noncomputable def _root_.ec4519_1313_1_29 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec4519_1313_1_23

@[reducible] noncomputable def _root_.ec4519_1313_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_27

@[reducible] noncomputable def _root_.ec4519_1313_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_30

@[reducible] noncomputable def _root_.ec4519_1313_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_31

@[reducible] noncomputable def _root_.ec4519_1313_1_34 :
    Nat :=
  Nat.add ec4519_1313_1_25 ec4519_1313_1_24

@[reducible] noncomputable def _root_.ec4519_1313_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_32

@[reducible] noncomputable def _root_.ec4519_1313_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_35

@[reducible] noncomputable def _root_.ec4519_1313_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_36

@[reducible] noncomputable def _root_.ec4519_1313_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1313_1_38

@[reducible] noncomputable def _root_.ec4519_1313_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1313_1_38

@[reducible] noncomputable def _root_.ec4519_1313_1_41 :
    Nat :=
  ec4519_1313_1_40 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1313_1_42 :
    Nat :=
  ec4519_1313_1_39 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1313_1_43 :
    Nat :=
  ec4519_1313_1_40 ec4519_1313_1_3

@[reducible] noncomputable def _root_.ec4519_1313_1_44 :
    Nat :=
  ec4519_1313_1_39 ec4519_1313_1_3

@[reducible] noncomputable def _root_.ec4519_1313_1_46 :
    Nat :=
  ec4519_1313_1_40 ec4519_1313_1_14

@[reducible] noncomputable def _root_.ec4519_1313_1_47 :
    Nat :=
  ec4519_1313_1_39 ec4519_1313_1_14

@[reducible] noncomputable def _root_.ec4519_1313_1_48 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1313_1_44

@[reducible] noncomputable def _root_.ec4519_1313_1_49 :
    Nat :=
  ec4519_1313_1_40 ec4519_1313_1_21

@[reducible] noncomputable def _root_.ec4519_1313_1_50 :
    Nat :=
  ec4519_1313_1_39 ec4519_1313_1_21

@[reducible] noncomputable def _root_.ec4519_1313_1_51 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_1313_1_46

@[reducible] noncomputable def _root_.ec4519_1313_1_52 :
    Nat :=
  ec4519_1313_1_1 ec4519_1313_1_48

@[reducible] noncomputable def _root_.ec4519_1313_1_53 :
    Nat :=
  ec4519_1313_1_40 ec4519_1313_1_22

@[reducible] noncomputable def _root_.ec4519_1313_1_54 :
    Nat :=
  ec4519_1313_1_39 ec4519_1313_1_22

@[reducible] noncomputable def _root_.ec4519_1313_1_55 :
    Nat :=
  ec4519_1313_1_39 ec4519_1313_1_27

@[reducible] noncomputable def _root_.ec4519_1313_1_56 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_1313_1_53

@[reducible] noncomputable def _root_.ec4519_1313_1_57 :
    Nat :=
  ec4519_1313_1_40 ec4519_1313_1_27

@[reducible] noncomputable def _root_.ec4519_1313_1_59 :
    Nat :=
  ec4519_1313_1_39 ec4519_1313_1_30

@[reducible] noncomputable def _root_.ec4519_1313_1_60 :
    Nat :=
  ec4519_1313_1_40 ec4519_1313_1_30

@[reducible] noncomputable def _root_.ec4519_1313_1_62 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_1313_1_60

@[reducible] noncomputable def _root_.ec4519_1313_1_63 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_1313_1_59

@[reducible] noncomputable def _root_.ec4519_1313_1_64 :
    Nat :=
  ec4519_1313_1_39 ec4519_1313_1_31

@[reducible] noncomputable def _root_.ec4519_1313_1_65 :
    Nat :=
  ec4519_1313_1_40 ec4519_1313_1_31

@[reducible] noncomputable def _root_.ec4519_1313_1_66 :
    Nat :=
  ec4519_1313_1_40 ec4519_1313_1_32

@[reducible] noncomputable def _root_.ec4519_1313_1_67 :
    Nat :=
  ec4519_1313_1_39 ec4519_1313_1_32

@[reducible] noncomputable def _root_.ec4519_1313_1_68 :
    Nat :=
  Nat.mul (nat_lit 210) ec4519_1313_1_67

@[reducible] noncomputable def _root_.ec4519_1313_1_69 :
    Nat :=
  ec4519_1313_1_40 ec4519_1313_1_35

@[reducible] noncomputable def _root_.ec4519_1313_1_70 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7292368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) (nat_lit 1) ec4519_1313_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7292368))

@[reducible] noncomputable def _root_.ec4519_1313_1_71 :
    Nat :=
  Nat.mul (nat_lit 5000) ec4519_1313_1_66

@[reducible] noncomputable def _root_.ec4519_1313_1_72 :
    Nat :=
  ec4519_1313_1_39 ec4519_1313_1_35

@[reducible] noncomputable def _root_.ec4519_1313_1_73 :
    Nat :=
  ec4519_1313_1_40 ec4519_1313_1_36

@[reducible] noncomputable def _root_.ec4519_1313_1_74 :
    Nat :=
  ec4519_1313_1_39 ec4519_1313_1_36

@[reducible] noncomputable def _root_.ec4519_1313_1_75 :
    Nat :=
  Nat.mul (nat_lit 10) ec4519_1313_1_74

@[reducible] noncomputable def _root_.ec4519_1313_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_1313_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec4519_1313_1_2 ec4519_1313_1_58 ec4519_1313_1_26

@[reducible] noncomputable def _root_.ec4519_1313_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7292368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) ec4519_1313_1_3 ec4519_1313_1_17 ec4519_1313_1_70

@[reducible] noncomputable def _root_.ec4519_1313_1_78 :
    Nat :=
  Nat.add ec4519_1313_1_43 ec4519_1313_1_47

@[reducible] noncomputable def _root_.ec4519_1313_1_79 :
    Nat :=
  Nat.add ec4519_1313_1_49 ec4519_1313_1_42

@[reducible] noncomputable def _root_.ec4519_1313_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76

@[reducible] noncomputable def _root_.ec4519_1313_1_84 :
    Nat :=
  ec4519_1313_1_0 ec4519_1313_1_79

@[reducible] noncomputable def _root_.ec4519_1313_1_85 :
    Nat :=
  ec4519_1313_1_1 ec4519_1313_1_78

@[reducible] noncomputable def _root_.ec4519_1313_1_86 :
    Nat :=
  Nat.add ec4519_1313_1_46 ec4519_1313_1_54

@[reducible] noncomputable def _root_.ec4519_1313_1_87 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 185599)) ec4519_1313_1_86

@[reducible] noncomputable def _root_.ec4519_1313_1_88 :
    Nat :=
  Nat.add ec4519_1313_1_41 ec4519_1313_1_67

@[reducible] noncomputable def _root_.ec4519_1313_1_89 :
    Nat :=
  ec4519_1313_1_0 ec4519_1313_1_88

@[reducible] noncomputable def _root_.ec4519_1313_1_90 :
    Nat :=
  Nat.add ec4519_1313_1_51 ec4519_1313_1_63

@[reducible] noncomputable def _root_.ec4519_1313_1_91 :
    Nat :=
  Nat.add ec4519_1313_1_56 ec4519_1313_1_57

@[reducible] noncomputable def _root_.ec4519_1313_1_92 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 724)) ec4519_1313_1_90

@[reducible] noncomputable def _root_.ec4519_1313_1_93 :
    Nat :=
  Nat.add ec4519_1313_1_62 ec4519_1313_1_55

@[reducible] noncomputable def _root_.ec4519_1313_1_94 :
    Nat :=
  ec4519_1313_1_0 ec4519_1313_1_93

@[reducible] noncomputable def _root_.ec4519_1313_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7292368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) ec4519_1313_1_14 ec4519_1313_1_37 ec4519_1313_1_77

@[reducible] noncomputable def _root_.ec4519_1313_1_96 :
    Nat :=
  Nat.add ec4519_1313_1_65 ec4519_1313_1_72

@[reducible] noncomputable def _root_.ec4519_1313_1_97 :
    Nat :=
  Nat.add ec4519_1313_1_71 ec4519_1313_1_64

@[reducible] noncomputable def _root_.ec4519_1313_1_98 :
    Nat :=
  ec4519_1313_1_4 ec4519_1313_1_97

@[reducible] noncomputable def _root_.ec4519_1313_1_99 :
    Nat :=
  ec4519_1313_1_4 ec4519_1313_1_96

@[reducible] noncomputable def _root_.ec4519_1313_1_100 :
    Nat :=
  Nat.add ec4519_1313_1_73 ec4519_1313_1_68

@[reducible] noncomputable def _root_.ec4519_1313_1_101 :
    Nat :=
  Nat.add ec4519_1313_1_69 ec4519_1313_1_75

@[reducible] noncomputable def _root_.ec4519_1313_1_102 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 159)) ec4519_1313_1_100

@[reducible] noncomputable def _root_.ec4519_1313_1_103 :
    Nat :=
  Nat.add ec4519_1313_1_52 ec4519_1313_1_85

@[reducible] noncomputable def _root_.ec4519_1313_1_104 :
    Nat :=
  ec4519_1313_1_4 ec4519_1313_1_101

@[reducible] noncomputable def _root_.ec4519_1313_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7292368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) ec4519_1313_1_21 ec4519_1313_1_8 ec4519_1313_1_95

@[reducible] noncomputable def _root_.ec4519_1313_1_106 :
    Nat :=
  Nat.add ec4519_1313_1_91 ec4519_1313_1_50

@[reducible] noncomputable def _root_.ec4519_1313_1_107 :
    Nat :=
  ec4519_1313_1_0 ec4519_1313_1_106

@[reducible] noncomputable def _root_.ec4519_1313_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7292368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) ec4519_1313_1_22 ec4519_1313_1_5 ec4519_1313_1_105

@[reducible] noncomputable def _root_.ec4519_1313_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7292368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) ec4519_1313_1_27 ec4519_1313_1_6 ec4519_1313_1_108

@[reducible] noncomputable def _root_.ec4519_1313_1_110 :
    Nat :=
  Nat.add ec4519_1313_1_92 ec4519_1313_1_89

@[reducible] noncomputable def _root_.ec4519_1313_1_111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7292368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7292368) ec4519_1313_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) ec4519_1313_1_30 ec4519_1313_1_7 ec4519_1313_1_109

@[reducible] noncomputable def _root_.ec4519_1313_1_113 :
    Nat :=
  Nat.add ec4519_1313_1_107 ec4519_1313_1_87

@[reducible] noncomputable def _root_.ec4519_1313_1_114 :
    Nat :=
  Nat.add ec4519_1313_1_99 ec4519_1313_1_103

@[reducible] noncomputable def _root_.ec4519_1313_1_115 :
    Nat :=
  Nat.add ec4519_1313_1_104 ec4519_1313_1_102

@[reducible] noncomputable def _root_.ec4519_1313_1_116 :
    Nat :=
  Nat.add ec4519_1313_1_94 ec4519_1313_1_110

@[reducible] noncomputable def _root_.ec4519_1313_1_117 :
    Nat :=
  Nat.add ec4519_1313_1_84 ec4519_1313_1_113

@[reducible] noncomputable def _root_.ec4519_1313_1_118 :
    Nat :=
  Nat.add ec4519_1313_1_98 ec4519_1313_1_115

@[reducible] noncomputable def _root_.ec4519_1313_1_119 :
    Nat :=
  Nat.add ec4519_1313_1_114 ec4519_1313_1_118

@[reducible] noncomputable def _root_.ec4519_1313_1_120 :
    Nat :=
  Nat.add ec4519_1313_1_117 ec4519_1313_1_116

@[reducible] noncomputable def _root_.ec4519_1690_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_12

@[reducible] noncomputable def _root_.ec4519_1690_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec4519_1690_1_1

@[reducible] noncomputable def _root_.ec4519_1690_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4519_1690_1_11

@[reducible] noncomputable def _root_.ec4519_1690_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_8

@[reducible] noncomputable def _root_.ec4519_1690_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec4519_1690_1_7

@[reducible] noncomputable def _root_.ec4519_1690_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_10

@[reducible] noncomputable def _root_.ec4519_1690_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec4519_1690_1_5

@[reducible] noncomputable def _root_.ec4519_1690_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_1690_1_0

@[reducible] noncomputable def _root_.ec4519_1690_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1690_1_33

@[reducible] noncomputable def _root_.ec4519_1690_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1690_1_25

@[reducible] noncomputable def _root_.ec4519_1690_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1690_1_32

@[reducible] noncomputable def _root_.ec4519_1690_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1690_1_25

@[reducible] noncomputable def _root_.ec4519_1690_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1690_1_33

@[reducible] noncomputable def _root_.ec4519_1690_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1690_1_32

@[reducible] noncomputable def _root_.ec4519_1690_1_46 :
    Nat :=
  ec4519_1690_1_43 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_27

@[reducible] noncomputable def _root_.ec4519_1690_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec4519_1690_1_24

@[reducible] noncomputable def _root_.ec4519_1690_1_53 :
    Nat :=
  ec4519_1690_1_35 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_22

@[reducible] noncomputable def _root_.ec4519_1690_1_56 :
    Nat :=
  ec4519_1690_1_40 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_31

@[reducible] noncomputable def _root_.ec4519_1690_1_58 :
    Nat :=
  ec4519_1690_1_42 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec4519_1690_1_30

@[reducible] noncomputable def _root_.ec4519_1690_1_60 :
    Nat :=
  ec4519_1690_1_41 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_61 :
    Nat :=
  ec4519_1690_1_36 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_64 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1690_1_60

@[reducible] noncomputable def _root_.ec4519_1690_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_47

@[reducible] noncomputable def _root_.ec4519_1690_1_66 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1690_1_61

@[reducible] noncomputable def _root_.ec4519_1690_1_67 :
    Nat :=
  ec4519_1690_1_42 ec4519_1690_1_0

@[reducible] noncomputable def _root_.ec4519_1690_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_54

@[reducible] noncomputable def _root_.ec4519_1690_1_70 :
    Nat :=
  ec4519_1690_1_43 ec4519_1690_1_5

@[reducible] noncomputable def _root_.ec4519_1690_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec4519_1690_1_59

@[reducible] noncomputable def _root_.ec4519_1690_1_72 :
    Nat :=
  ec4519_1690_1_36 ec4519_1690_1_11

@[reducible] noncomputable def _root_.ec4519_1690_1_73 :
    Nat :=
  Nat.mul (nat_lit 100) ec4519_1690_1_56

@[reducible] noncomputable def _root_.ec4519_1690_1_74 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1690_1_58

@[reducible] noncomputable def _root_.ec4519_1690_1_75 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4519_1690_1_53

@[reducible] noncomputable def _root_.ec4519_1690_1_76 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1690_1_46

@[reducible] noncomputable def _root_.ec4519_1690_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec4519_1690_1_52

@[reducible] noncomputable def _root_.ec4519_1690_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_57

@[reducible] noncomputable def _root_.ec4519_1690_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec4519_1690_1_77

@[reducible] noncomputable def _root_.ec4519_1690_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_78

@[reducible] noncomputable def _root_.ec4519_1690_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 229616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 229616) (nat_lit 1) ec4519_1690_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 229616))

@[reducible] noncomputable def _root_.ec4519_1690_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec4519_1690_1_71

@[reducible] noncomputable def _root_.ec4519_1690_1_85 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec4519_1690_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec4519_1690_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec4519_1690_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec4519_1690_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_65

@[reducible] noncomputable def _root_.ec4519_1690_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 120) (nat_lit 1) ec4519_1690_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 120))

@[reducible] noncomputable def _root_.ec4519_1690_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_68

@[reducible] noncomputable def _root_.ec4519_1690_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) ec4519_1690_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

@[reducible] noncomputable def _root_.ec4519_1690_1_91 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 228592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 228592) (nat_lit 1) ec4519_1690_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 228592))

@[reducible] noncomputable def _root_.ec4519_1690_1_92 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec4519_1690_1_74

@[reducible] noncomputable def _root_.ec4519_1690_1_93 :
    Nat :=
  ec4519_1690_1_6 ec4519_1690_1_66

@[reducible] noncomputable def _root_.ec4519_1690_1_95 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec4519_1690_1_76

@[reducible] noncomputable def _root_.ec4519_1690_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_81

@[reducible] noncomputable def _root_.ec4519_1690_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec4519_1690_1_83

@[reducible] noncomputable def _root_.ec4519_1690_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_87

@[reducible] noncomputable def _root_.ec4519_1690_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec4519_1690_1_79

@[reducible] noncomputable def _root_.ec4519_1690_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_89

@[reducible] noncomputable def _root_.ec4519_1690_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1690_1_101

@[reducible] noncomputable def _root_.ec4519_1690_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1690_1_101

@[reducible] noncomputable def _root_.ec4519_1690_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_104

@[reducible] noncomputable def _root_.ec4519_1690_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_102

@[reducible] noncomputable def _root_.ec4519_1690_1_110 :
    Nat :=
  ec4519_1690_1_106 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_99

@[reducible] noncomputable def _root_.ec4519_1690_1_113 :
    Nat :=
  ec4519_1690_1_107 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec4519_1690_1_103

@[reducible] noncomputable def _root_.ec4519_1690_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_109

@[reducible] noncomputable def _root_.ec4519_1690_1_116 :
    Nat :=
  ec4519_1690_1_107 ec4519_1690_1_7

@[reducible] noncomputable def _root_.ec4519_1690_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec4519_1690_1_114

@[reducible] noncomputable def _root_.ec4519_1690_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_108

@[reducible] noncomputable def _root_.ec4519_1690_1_119 :
    Nat :=
  ec4519_1690_1_106 ec4519_1690_1_7

@[reducible] noncomputable def _root_.ec4519_1690_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_112

@[reducible] noncomputable def _root_.ec4519_1690_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_120

@[reducible] noncomputable def _root_.ec4519_1690_1_122 :
    Nat :=
  Nat.add ec4519_1690_1_73 ec4519_1690_1_70

@[reducible] noncomputable def _root_.ec4519_1690_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_115

@[reducible] noncomputable def _root_.ec4519_1690_1_124 :
    Nat :=
  Nat.add ec4519_1690_1_64 ec4519_1690_1_72

@[reducible] noncomputable def _root_.ec4519_1690_1_125 :
    Nat :=
  ec4519_1690_1_107 ec4519_1690_1_30

@[reducible] noncomputable def _root_.ec4519_1690_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec4519_1690_1_117

@[reducible] noncomputable def _root_.ec4519_1690_1_127 :
    Nat :=
  Nat.mul (nat_lit 1) ec4519_1690_1_116

@[reducible] noncomputable def _root_.ec4519_1690_1_128 :
    Nat :=
  ec4519_1690_1_106 ec4519_1690_1_30

@[reducible] noncomputable def _root_.ec4519_1690_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_118

@[reducible] noncomputable def _root_.ec4519_1690_1_132 :
    Nat :=
  Nat.add ec4519_1690_1_75 ec4519_1690_1_67

@[reducible] noncomputable def _root_.ec4519_1690_1_135 :
    Nat :=
  ec4519_1690_1_106 ec4519_1690_1_59

@[reducible] noncomputable def _root_.ec4519_1690_1_136 :
    Nat :=
  ec4519_1690_1_107 ec4519_1690_1_59

@[reducible] noncomputable def _root_.ec4519_1690_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec4519_1690_1_126

@[reducible] noncomputable def _root_.ec4519_1690_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_121

@[reducible] noncomputable def _root_.ec4519_1690_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_123

@[reducible] noncomputable def _root_.ec4519_1690_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_131

@[reducible] noncomputable def _root_.ec4519_1690_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1690_1_137

@[reducible] noncomputable def _root_.ec4519_1690_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1690_1_137

@[reducible] noncomputable def _root_.ec4519_1690_1_145 :
    Nat :=
  ec4519_1690_1_142 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_146 :
    Nat :=
  ec4519_1690_1_107 ec4519_1690_1_71

@[reducible] noncomputable def _root_.ec4519_1690_1_147 :
    Nat :=
  ec4519_1690_1_106 ec4519_1690_1_71

@[reducible] noncomputable def _root_.ec4519_1690_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_141

@[reducible] noncomputable def _root_.ec4519_1690_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_140

@[reducible] noncomputable def _root_.ec4519_1690_1_152 :
    Nat :=
  ec4519_1690_1_143 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_138

@[reducible] noncomputable def _root_.ec4519_1690_1_154 :
    Nat :=
  ec4519_1690_1_143 ec4519_1690_1_1

@[reducible] noncomputable def _root_.ec4519_1690_1_155 :
    Nat :=
  ec4519_1690_1_142 ec4519_1690_1_1

@[reducible] noncomputable def _root_.ec4519_1690_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_148

@[reducible] noncomputable def _root_.ec4519_1690_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 120) ec4519_1690_1_150

@[reducible] noncomputable def _root_.ec4519_1690_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_153

@[reducible] noncomputable def _root_.ec4519_1690_1_159 :
    Nat :=
  ec4519_1690_1_107 ec4519_1690_1_83

@[reducible] noncomputable def _root_.ec4519_1690_1_160 :
    Nat :=
  ec4519_1690_1_106 ec4519_1690_1_83

@[reducible] noncomputable def _root_.ec4519_1690_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1690_1_157

@[reducible] noncomputable def _root_.ec4519_1690_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1690_1_157

@[reducible] noncomputable def _root_.ec4519_1690_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_158

@[reducible] noncomputable def _root_.ec4519_1690_1_165 :
    Nat :=
  ec4519_1690_1_162 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_166 :
    Nat :=
  ec4519_1690_1_161 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_167 :
    Nat :=
  ec4519_1690_1_143 ec4519_1690_1_24

@[reducible] noncomputable def _root_.ec4519_1690_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_156

@[reducible] noncomputable def _root_.ec4519_1690_1_169 :
    Nat :=
  ec4519_1690_1_142 ec4519_1690_1_24

@[reducible] noncomputable def _root_.ec4519_1690_1_170 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_8

@[reducible] noncomputable def _root_.ec4519_1690_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_164

@[reducible] noncomputable def _root_.ec4519_1690_1_173 :
    Nat :=
  ec4519_1690_1_142 ec4519_1690_1_52

@[reducible] noncomputable def _root_.ec4519_1690_1_174 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_8

@[reducible] noncomputable def _root_.ec4519_1690_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_168

@[reducible] noncomputable def _root_.ec4519_1690_1_176 :
    Nat :=
  ec4519_1690_1_143 ec4519_1690_1_52

@[reducible] noncomputable def _root_.ec4519_1690_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_172

@[reducible] noncomputable def _root_.ec4519_1690_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 229616) ec4519_1690_1_175

@[reducible] noncomputable def _root_.ec4519_1690_1_179 :
    Nat :=
  ec4519_1690_1_143 ec4519_1690_1_77

@[reducible] noncomputable def _root_.ec4519_1690_1_180 :
    Nat :=
  ec4519_1690_1_142 ec4519_1690_1_77

@[reducible] noncomputable def _root_.ec4519_1690_1_181 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_27

@[reducible] noncomputable def _root_.ec4519_1690_1_182 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_27

@[reducible] noncomputable def _root_.ec4519_1690_1_183 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1690_1_176

@[reducible] noncomputable def _root_.ec4519_1690_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1690_1_177

@[reducible] noncomputable def _root_.ec4519_1690_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1690_1_178

@[reducible] noncomputable def _root_.ec4519_1690_1_186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1690_1_177

@[reducible] noncomputable def _root_.ec4519_1690_1_188 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1690_1_178

@[reducible] noncomputable def _root_.ec4519_1690_1_189 :
    Nat :=
  ec4519_1690_1_185 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_190 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_47

@[reducible] noncomputable def _root_.ec4519_1690_1_191 :
    Nat :=
  ec4519_1690_1_184 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_192 :
    Nat :=
  ec4519_1690_1_143 ec4519_1690_1_79

@[reducible] noncomputable def _root_.ec4519_1690_1_193 :
    Nat :=
  ec4519_1690_1_188 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_194 :
    Nat :=
  ec4519_1690_1_142 ec4519_1690_1_79

@[reducible] noncomputable def _root_.ec4519_1690_1_195 :
    Nat :=
  ec4519_1690_1_186 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_196 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_47

@[reducible] noncomputable def _root_.ec4519_1690_1_197 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1690_1_191

@[reducible] noncomputable def _root_.ec4519_1690_1_198 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_65

@[reducible] noncomputable def _root_.ec4519_1690_1_199 :
    Nat :=
  ec4519_1690_1_142 ec4519_1690_1_103

@[reducible] noncomputable def _root_.ec4519_1690_1_200 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1690_1_196

@[reducible] noncomputable def _root_.ec4519_1690_1_201 :
    Nat :=
  Nat.mul (nat_lit 8) ec4519_1690_1_190

@[reducible] noncomputable def _root_.ec4519_1690_1_202 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_1690_1_189

@[reducible] noncomputable def _root_.ec4519_1690_1_203 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_65

@[reducible] noncomputable def _root_.ec4519_1690_1_204 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_10

@[reducible] noncomputable def _root_.ec4519_1690_1_205 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_12

@[reducible] noncomputable def _root_.ec4519_1690_1_206 :
    Nat :=
  ec4519_1690_1_143 ec4519_1690_1_103

@[reducible] noncomputable def _root_.ec4519_1690_1_207 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_10

@[reducible] noncomputable def _root_.ec4519_1690_1_208 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_12

@[reducible] noncomputable def _root_.ec4519_1690_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4519_1690_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec4519_1690_1_11 ec4519_1690_1_129 ec4519_1690_1_86

@[reducible] noncomputable def _root_.ec4519_1690_1_210 :
    Nat :=
  Nat.add ec4519_1690_1_125 ec4519_1690_1_113

@[reducible] noncomputable def _root_.ec4519_1690_1_211 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1690_1_196

@[reducible] noncomputable def _root_.ec4519_1690_1_213 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_22

@[reducible] noncomputable def _root_.ec4519_1690_1_214 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_1690_1_207

@[reducible] noncomputable def _root_.ec4519_1690_1_215 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_87

@[reducible] noncomputable def _root_.ec4519_1690_1_216 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_22

@[reducible] noncomputable def _root_.ec4519_1690_1_217 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_87

@[reducible] noncomputable def _root_.ec4519_1690_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 228592) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 228592) ec4519_1690_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 228592) ec4519_1690_1_10 ec4519_1690_1_139 ec4519_1690_1_91

@[reducible] noncomputable def _root_.ec4519_1690_1_219 :
    Nat :=
  ec4519_1690_1_143 ec4519_1690_1_114

@[reducible] noncomputable def _root_.ec4519_1690_1_220 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_31

@[reducible] noncomputable def _root_.ec4519_1690_1_221 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1690_1_199

@[reducible] noncomputable def _root_.ec4519_1690_1_222 :
    Nat :=
  Nat.mul (nat_lit 3) ec4519_1690_1_204

@[reducible] noncomputable def _root_.ec4519_1690_1_223 :
    Nat :=
  ec4519_1690_1_142 ec4519_1690_1_114

@[reducible] noncomputable def _root_.ec4519_1690_1_225 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec4519_1690_1_200

@[reducible] noncomputable def _root_.ec4519_1690_1_226 :
    Nat :=
  ec4519_1690_1_13 ec4519_1690_1_197

@[reducible] noncomputable def _root_.ec4519_1690_1_227 :
    Nat :=
  ec4519_1690_1_14 ec4519_1690_1_202

@[reducible] noncomputable def _root_.ec4519_1690_1_228 :
    Nat :=
  ec4519_1690_1_142 ec4519_1690_1_117

@[reducible] noncomputable def _root_.ec4519_1690_1_229 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_102

@[reducible] noncomputable def _root_.ec4519_1690_1_230 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_57

@[reducible] noncomputable def _root_.ec4519_1690_1_231 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_57

@[reducible] noncomputable def _root_.ec4519_1690_1_232 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_54

@[reducible] noncomputable def _root_.ec4519_1690_1_233 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_102

@[reducible] noncomputable def _root_.ec4519_1690_1_234 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_1690_1_216

@[reducible] noncomputable def _root_.ec4519_1690_1_235 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_54

@[reducible] noncomputable def _root_.ec4519_1690_1_236 :
    Nat :=
  Nat.mul (nat_lit 1) ec4519_1690_1_213

@[reducible] noncomputable def _root_.ec4519_1690_1_237 :
    Nat :=
  ec4519_1690_1_143 ec4519_1690_1_117

@[reducible] noncomputable def _root_.ec4519_1690_1_238 :
    Nat :=
  Nat.add ec4519_1690_1_119 ec4519_1690_1_136

@[reducible] noncomputable def _root_.ec4519_1690_1_239 :
    Nat :=
  ec4519_1690_1_142 ec4519_1690_1_126

@[reducible] noncomputable def _root_.ec4519_1690_1_240 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_78

@[reducible] noncomputable def _root_.ec4519_1690_1_241 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_78

@[reducible] noncomputable def _root_.ec4519_1690_1_242 :
    Nat :=
  Nat.add ec4519_1690_1_128 ec4519_1690_1_135

@[reducible] noncomputable def _root_.ec4519_1690_1_243 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_109

@[reducible] noncomputable def _root_.ec4519_1690_1_244 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_68

@[reducible] noncomputable def _root_.ec4519_1690_1_245 :
    Nat :=
  ec4519_1690_1_143 ec4519_1690_1_126

@[reducible] noncomputable def _root_.ec4519_1690_1_246 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_68

@[reducible] noncomputable def _root_.ec4519_1690_1_247 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_109

@[reducible] noncomputable def _root_.ec4519_1690_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4519_1690_1_25 ec4519_1690_1_209

@[reducible] noncomputable def _root_.ec4519_1690_1_252 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_115

@[reducible] noncomputable def _root_.ec4519_1690_1_253 :
    Nat :=
  Nat.mul (nat_lit 12) ec4519_1690_1_244

@[reducible] noncomputable def _root_.ec4519_1690_1_254 :
    Nat :=
  Nat.add ec4519_1690_1_146 ec4519_1690_1_127

@[reducible] noncomputable def _root_.ec4519_1690_1_255 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_89

@[reducible] noncomputable def _root_.ec4519_1690_1_256 :
    Nat :=
  Nat.mul (nat_lit 12) ec4519_1690_1_240

@[reducible] noncomputable def _root_.ec4519_1690_1_257 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_115

@[reducible] noncomputable def _root_.ec4519_1690_1_258 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_81

@[reducible] noncomputable def _root_.ec4519_1690_1_259 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_89

@[reducible] noncomputable def _root_.ec4519_1690_1_260 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_81

@[reducible] noncomputable def _root_.ec4519_1690_1_261 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_123

@[reducible] noncomputable def _root_.ec4519_1690_1_262 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_104

@[reducible] noncomputable def _root_.ec4519_1690_1_263 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_123

@[reducible] noncomputable def _root_.ec4519_1690_1_264 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_99

@[reducible] noncomputable def _root_.ec4519_1690_1_265 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_99

@[reducible] noncomputable def _root_.ec4519_1690_1_266 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_104

@[reducible] noncomputable def _root_.ec4519_1690_1_267 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_108

@[reducible] noncomputable def _root_.ec4519_1690_1_268 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_112

@[reducible] noncomputable def _root_.ec4519_1690_1_269 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_108

@[reducible] noncomputable def _root_.ec4519_1690_1_270 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_140

@[reducible] noncomputable def _root_.ec4519_1690_1_271 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_112

@[reducible] noncomputable def _root_.ec4519_1690_1_272 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_140

@[reducible] noncomputable def _root_.ec4519_1690_1_273 :
    Nat :=
  ec4519_1690_1_161 ec4519_1690_1_150

@[reducible] noncomputable def _root_.ec4519_1690_1_274 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_118

@[reducible] noncomputable def _root_.ec4519_1690_1_275 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_120

@[reducible] noncomputable def _root_.ec4519_1690_1_276 :
    Nat :=
  Nat.add ec4519_1690_1_147 ec4519_1690_1_160

@[reducible] noncomputable def _root_.ec4519_1690_1_277 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_118

@[reducible] noncomputable def _root_.ec4519_1690_1_278 :
    Nat :=
  Nat.add ec4519_1690_1_145 ec4519_1690_1_154

@[reducible] noncomputable def _root_.ec4519_1690_1_279 :
    Nat :=
  ec4519_1690_1_162 ec4519_1690_1_150

@[reducible] noncomputable def _root_.ec4519_1690_1_280 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_120

@[reducible] noncomputable def _root_.ec4519_1690_1_281 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1690_1_280

@[reducible] noncomputable def _root_.ec4519_1690_1_282 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_1690_1_274

@[reducible] noncomputable def _root_.ec4519_1690_1_283 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_131

@[reducible] noncomputable def _root_.ec4519_1690_1_284 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_121

@[reducible] noncomputable def _root_.ec4519_1690_1_285 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_121

@[reducible] noncomputable def _root_.ec4519_1690_1_286 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_131

@[reducible] noncomputable def _root_.ec4519_1690_1_287 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_1690_1_280

@[reducible] noncomputable def _root_.ec4519_1690_1_288 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1690_1_274

@[reducible] noncomputable def _root_.ec4519_1690_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_1690_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec4519_1690_1_0 ec4519_1690_1_212 ec4519_1690_1_85

@[reducible] noncomputable def _root_.ec4519_1690_1_290 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_138

@[reducible] noncomputable def _root_.ec4519_1690_1_291 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_141

@[reducible] noncomputable def _root_.ec4519_1690_1_292 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_141

@[reducible] noncomputable def _root_.ec4519_1690_1_293 :
    Nat :=
  Nat.add ec4519_1690_1_155 ec4519_1690_1_167

@[reducible] noncomputable def _root_.ec4519_1690_1_294 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_138

@[reducible] noncomputable def _root_.ec4519_1690_1_295 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_148

@[reducible] noncomputable def _root_.ec4519_1690_1_296 :
    Nat :=
  Nat.add ec4519_1690_1_152 ec4519_1690_1_180

@[reducible] noncomputable def _root_.ec4519_1690_1_297 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_148

@[reducible] noncomputable def _root_.ec4519_1690_1_298 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_153

@[reducible] noncomputable def _root_.ec4519_1690_1_299 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_153

@[reducible] noncomputable def _root_.ec4519_1690_1_300 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_158

@[reducible] noncomputable def _root_.ec4519_1690_1_301 :
    Nat :=
  Nat.add ec4519_1690_1_166 ec4519_1690_1_170

@[reducible] noncomputable def _root_.ec4519_1690_1_302 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_156

@[reducible] noncomputable def _root_.ec4519_1690_1_303 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_156

@[reducible] noncomputable def _root_.ec4519_1690_1_304 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_158

@[reducible] noncomputable def _root_.ec4519_1690_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_1690_1_33 ec4519_1690_1_289

@[reducible] noncomputable def _root_.ec4519_1690_1_306 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_168

@[reducible] noncomputable def _root_.ec4519_1690_1_308 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_164

@[reducible] noncomputable def _root_.ec4519_1690_1_310 :
    Nat :=
  Nat.add ec4519_1690_1_110 ec4519_1690_1_254

@[reducible] noncomputable def _root_.ec4519_1690_1_311 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_164

@[reducible] noncomputable def _root_.ec4519_1690_1_313 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_168

@[reducible] noncomputable def _root_.ec4519_1690_1_314 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_1690_1_313

@[reducible] noncomputable def _root_.ec4519_1690_1_315 :
    Nat :=
  ec4519_1690_1_184 ec4519_1690_1_172

@[reducible] noncomputable def _root_.ec4519_1690_1_316 :
    Nat :=
  Nat.add ec4519_1690_1_174 ec4519_1690_1_181

@[reducible] noncomputable def _root_.ec4519_1690_1_317 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1690_1_306

@[reducible] noncomputable def _root_.ec4519_1690_1_318 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_1690_1_306

@[reducible] noncomputable def _root_.ec4519_1690_1_319 :
    Nat :=
  ec4519_1690_1_186 ec4519_1690_1_172

@[reducible] noncomputable def _root_.ec4519_1690_1_320 :
    Nat :=
  ec4519_1690_1_188 ec4519_1690_1_175

@[reducible] noncomputable def _root_.ec4519_1690_1_321 :
    Nat :=
  ec4519_1690_1_185 ec4519_1690_1_175

@[reducible] noncomputable def _root_.ec4519_1690_1_322 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_1690_1_315

@[reducible] noncomputable def _root_.ec4519_1690_1_323 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_1690_1_319

@[reducible] noncomputable def _root_.ec4519_1690_1_324 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_1690_1_319

@[reducible] noncomputable def _root_.ec4519_1690_1_325 :
    Nat :=
  Nat.add ec4519_1690_1_169 ec4519_1690_1_206

@[reducible] noncomputable def _root_.ec4519_1690_1_326 :
    Nat :=
  Nat.add ec4519_1690_1_165 ec4519_1690_1_198

@[reducible] noncomputable def _root_.ec4519_1690_1_327 :
    Nat :=
  Nat.add ec4519_1690_1_242 ec4519_1690_1_159

@[reducible] noncomputable def _root_.ec4519_1690_1_328 :
    Nat :=
  Nat.add ec4519_1690_1_223 ec4519_1690_1_183

@[reducible] noncomputable def _root_.ec4519_1690_1_329 :
    Nat :=
  Nat.add ec4519_1690_1_221 ec4519_1690_1_179

@[reducible] noncomputable def _root_.ec4519_1690_1_330 :
    Nat :=
  Nat.add ec4519_1690_1_195 ec4519_1690_1_204

@[reducible] noncomputable def _root_.ec4519_1690_1_332 :
    Nat :=
  Nat.add ec4519_1690_1_193 ec4519_1690_1_213

@[reducible] noncomputable def _root_.ec4519_1690_1_333 :
    Nat :=
  Nat.add ec4519_1690_1_194 ec4519_1690_1_219

@[reducible] noncomputable def _root_.ec4519_1690_1_334 :
    Nat :=
  ec4519_1690_1_13 ec4519_1690_1_330

@[reducible] noncomputable def _root_.ec4519_1690_1_335 :
    Nat :=
  Nat.add ec4519_1690_1_247 ec4519_1690_1_182

@[reducible] noncomputable def _root_.ec4519_1690_1_336 :
    Nat :=
  ec4519_1690_1_14 ec4519_1690_1_332

@[reducible] noncomputable def _root_.ec4519_1690_1_337 :
    Nat :=
  Nat.add ec4519_1690_1_235 ec4519_1690_1_208

@[reducible] noncomputable def _root_.ec4519_1690_1_338 :
    Nat :=
  ec4519_1690_1_6 ec4519_1690_1_335

@[reducible] noncomputable def _root_.ec4519_1690_1_339 :
    Nat :=
  Nat.add ec4519_1690_1_217 ec4519_1690_1_229

@[reducible] noncomputable def _root_.ec4519_1690_1_340 :
    Nat :=
  Nat.add ec4519_1690_1_201 ec4519_1690_1_243

@[reducible] noncomputable def _root_.ec4519_1690_1_341 :
    Nat :=
  Nat.add ec4519_1690_1_230 ec4519_1690_1_220

@[reducible] noncomputable def _root_.ec4519_1690_1_342 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_337

@[reducible] noncomputable def _root_.ec4519_1690_1_343 :
    Nat :=
  Nat.add ec4519_1690_1_257 ec4519_1690_1_211

@[reducible] noncomputable def _root_.ec4519_1690_1_344 :
    Nat :=
  ec4519_1690_1_6 ec4519_1690_1_339

@[reducible] noncomputable def _root_.ec4519_1690_1_345 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_341

@[reducible] noncomputable def _root_.ec4519_1690_1_346 :
    Nat :=
  Nat.add ec4519_1690_1_228 ec4519_1690_1_245

@[reducible] noncomputable def _root_.ec4519_1690_1_347 :
    Nat :=
  Nat.add ec4519_1690_1_252 ec4519_1690_1_215

@[reducible] noncomputable def _root_.ec4519_1690_1_348 :
    Nat :=
  ec4519_1690_1_6 ec4519_1690_1_343

@[reducible] noncomputable def _root_.ec4519_1690_1_349 :
    Nat :=
  ec4519_1690_1_6 ec4519_1690_1_347

@[reducible] noncomputable def _root_.ec4519_1690_1_350 :
    Nat :=
  Nat.add ec4519_1690_1_203 ec4519_1690_1_273

@[reducible] noncomputable def _root_.ec4519_1690_1_351 :
    Nat :=
  Nat.add ec4519_1690_1_255 ec4519_1690_1_246

@[reducible] noncomputable def _root_.ec4519_1690_1_352 :
    Nat :=
  Nat.add ec4519_1690_1_207 ec4519_1690_1_275

@[reducible] noncomputable def _root_.ec4519_1690_1_353 :
    Nat :=
  Nat.add ec4519_1690_1_260 ec4519_1690_1_241

@[reducible] noncomputable def _root_.ec4519_1690_1_354 :
    Nat :=
  Nat.add ec4519_1690_1_216 ec4519_1690_1_277

@[reducible] noncomputable def _root_.ec4519_1690_1_355 :
    Nat :=
  Nat.add ec4519_1690_1_266 ec4519_1690_1_246

@[reducible] noncomputable def _root_.ec4519_1690_1_356 :
    Nat :=
  Nat.add ec4519_1690_1_265 ec4519_1690_1_241

@[reducible] noncomputable def _root_.ec4519_1690_1_357 :
    Nat :=
  Nat.add ec4519_1690_1_267 ec4519_1690_1_236

@[reducible] noncomputable def _root_.ec4519_1690_1_358 :
    Nat :=
  Nat.add ec4519_1690_1_293 ec4519_1690_1_192

@[reducible] noncomputable def _root_.ec4519_1690_1_359 :
    Nat :=
  ec4519_1690_1_15 ec4519_1690_1_352

@[reducible] noncomputable def _root_.ec4519_1690_1_360 :
    Nat :=
  ec4519_1690_1_2 ec4519_1690_1_353

@[reducible] noncomputable def _root_.ec4519_1690_1_361 :
    Nat :=
  ec4519_1690_1_6 ec4519_1690_1_350

@[reducible] noncomputable def _root_.ec4519_1690_1_362 :
    Nat :=
  ec4519_1690_1_2 ec4519_1690_1_351

@[reducible] noncomputable def _root_.ec4519_1690_1_363 :
    Nat :=
  Nat.add ec4519_1690_1_278 ec4519_1690_1_237

@[reducible] noncomputable def _root_.ec4519_1690_1_364 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_356

@[reducible] noncomputable def _root_.ec4519_1690_1_365 :
    Nat :=
  ec4519_1690_1_15 ec4519_1690_1_354

@[reducible] noncomputable def _root_.ec4519_1690_1_366 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_355

@[reducible] noncomputable def _root_.ec4519_1690_1_367 :
    Nat :=
  Nat.add ec4519_1690_1_263 ec4519_1690_1_272

@[reducible] noncomputable def _root_.ec4519_1690_1_368 :
    Nat :=
  Nat.add ec4519_1690_1_231 ec4519_1690_1_290

@[reducible] noncomputable def _root_.ec4519_1690_1_369 :
    Nat :=
  Nat.add ec4519_1690_1_232 ec4519_1690_1_292

@[reducible] noncomputable def _root_.ec4519_1690_1_370 :
    Nat :=
  Nat.add ec4519_1690_1_285 ec4519_1690_1_258

@[reducible] noncomputable def _root_.ec4519_1690_1_371 :
    Nat :=
  Nat.add ec4519_1690_1_283 ec4519_1690_1_259

@[reducible] noncomputable def _root_.ec4519_1690_1_372 :
    Nat :=
  ec4519_1690_1_6 ec4519_1690_1_367

@[reducible] noncomputable def _root_.ec4519_1690_1_373 :
    Nat :=
  Nat.add ec4519_1690_1_239 ec4519_1690_1_296

@[reducible] noncomputable def _root_.ec4519_1690_1_374 :
    Nat :=
  ec4519_1690_1_2 ec4519_1690_1_371

@[reducible] noncomputable def _root_.ec4519_1690_1_375 :
    Nat :=
  ec4519_1690_1_2 ec4519_1690_1_370

@[reducible] noncomputable def _root_.ec4519_1690_1_376 :
    Nat :=
  Nat.add ec4519_1690_1_310 ec4519_1690_1_238

@[reducible] noncomputable def _root_.ec4519_1690_1_377 :
    Nat :=
  Nat.add ec4519_1690_1_256 ec4519_1690_1_300

@[reducible] noncomputable def _root_.ec4519_1690_1_378 :
    Nat :=
  Nat.add ec4519_1690_1_234 ec4519_1690_1_314

@[reducible] noncomputable def _root_.ec4519_1690_1_379 :
    Nat :=
  Nat.add ec4519_1690_1_214 ec4519_1690_1_322

@[reducible] noncomputable def _root_.ec4519_1690_1_380 :
    Nat :=
  Nat.add ec4519_1690_1_233 ec4519_1690_1_316

@[reducible] noncomputable def _root_.ec4519_1690_1_381 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_377

@[reducible] noncomputable def _root_.ec4519_1690_1_382 :
    Nat :=
  ec4519_1690_1_6 ec4519_1690_1_380

@[reducible] noncomputable def _root_.ec4519_1690_1_383 :
    Nat :=
  ec4519_1690_1_3 ec4519_1690_1_379

@[reducible] noncomputable def _root_.ec4519_1690_1_384 :
    Nat :=
  ec4519_1690_1_3 ec4519_1690_1_378

@[reducible] noncomputable def _root_.ec4519_1690_1_385 :
    Nat :=
  Nat.add ec4519_1690_1_253 ec4519_1690_1_321

@[reducible] noncomputable def _root_.ec4519_1690_1_386 :
    Nat :=
  Nat.add ec4519_1690_1_270 ec4519_1690_1_301

@[reducible] noncomputable def _root_.ec4519_1690_1_387 :
    Nat :=
  Nat.add ec4519_1690_1_271 ec4519_1690_1_304

@[reducible] noncomputable def _root_.ec4519_1690_1_388 :
    Nat :=
  Nat.add ec4519_1690_1_287 ec4519_1690_1_298

@[reducible] noncomputable def _root_.ec4519_1690_1_389 :
    Nat :=
  Nat.add ec4519_1690_1_282 ec4519_1690_1_295

@[reducible] noncomputable def _root_.ec4519_1690_1_390 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_385

@[reducible] noncomputable def _root_.ec4519_1690_1_391 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_387

@[reducible] noncomputable def _root_.ec4519_1690_1_392 :
    Nat :=
  ec4519_1690_1_6 ec4519_1690_1_386

@[reducible] noncomputable def _root_.ec4519_1690_1_393 :
    Nat :=
  Nat.add ec4519_1690_1_288 ec4519_1690_1_303

@[reducible] noncomputable def _root_.ec4519_1690_1_394 :
    Nat :=
  Nat.add ec4519_1690_1_326 ec4519_1690_1_261

@[reducible] noncomputable def _root_.ec4519_1690_1_395 :
    Nat :=
  Nat.add ec4519_1690_1_269 ec4519_1690_1_320

@[reducible] noncomputable def _root_.ec4519_1690_1_396 :
    Nat :=
  Nat.add ec4519_1690_1_281 ec4519_1690_1_308

@[reducible] noncomputable def _root_.ec4519_1690_1_397 :
    Nat :=
  Nat.add ec4519_1690_1_226 ec4519_1690_1_334

@[reducible] noncomputable def _root_.ec4519_1690_1_398 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_395

@[reducible] noncomputable def _root_.ec4519_1690_1_399 :
    Nat :=
  ec4519_1690_1_6 ec4519_1690_1_394

@[reducible] noncomputable def _root_.ec4519_1690_1_400 :
    Nat :=
  Nat.add ec4519_1690_1_225 ec4519_1690_1_340

@[reducible] noncomputable def _root_.ec4519_1690_1_402 :
    Nat :=
  Nat.add ec4519_1690_1_276 ec4519_1690_1_327

@[reducible] noncomputable def _root_.ec4519_1690_1_403 :
    Nat :=
  Nat.add ec4519_1690_1_318 ec4519_1690_1_297

@[reducible] noncomputable def _root_.ec4519_1690_1_404 :
    Nat :=
  Nat.add ec4519_1690_1_317 ec4519_1690_1_302

@[reducible] noncomputable def _root_.ec4519_1690_1_405 :
    Nat :=
  Nat.add ec4519_1690_1_324 ec4519_1690_1_299

@[reducible] noncomputable def _root_.ec4519_1690_1_406 :
    Nat :=
  ec4519_1690_1_2 ec4519_1690_1_403

@[reducible] noncomputable def _root_.ec4519_1690_1_407 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_404

@[reducible] noncomputable def _root_.ec4519_1690_1_408 :
    Nat :=
  ec4519_1690_1_2 ec4519_1690_1_405

@[reducible] noncomputable def _root_.ec4519_1690_1_409 :
    Nat :=
  Nat.add ec4519_1690_1_323 ec4519_1690_1_311

@[reducible] noncomputable def _root_.ec4519_1690_1_410 :
    Nat :=
  Nat.add ec4519_1690_1_205 ec4519_1690_1_357

@[reducible] noncomputable def _root_.ec4519_1690_1_411 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_409

@[reducible] noncomputable def _root_.ec4519_1690_1_412 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_410

@[reducible] noncomputable def _root_.ec4519_1690_1_413 :
    Nat :=
  Nat.add ec4519_1690_1_366 ec4519_1690_1_227

@[reducible] noncomputable def _root_.ec4519_1690_1_414 :
    Nat :=
  Nat.add ec4519_1690_1_325 ec4519_1690_1_329

@[reducible] noncomputable def _root_.ec4519_1690_1_415 :
    Nat :=
  Nat.add ec4519_1690_1_368 ec4519_1690_1_264

@[reducible] noncomputable def _root_.ec4519_1690_1_416 :
    Nat :=
  Nat.add ec4519_1690_1_369 ec4519_1690_1_262

@[reducible] noncomputable def _root_.ec4519_1690_1_417 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_415

@[reducible] noncomputable def _root_.ec4519_1690_1_418 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_416

@[reducible] noncomputable def _root_.ec4519_1690_1_419 :
    Nat :=
  Nat.add ec4519_1690_1_210 ec4519_1690_1_402

@[reducible] noncomputable def _root_.ec4519_1690_1_420 :
    Nat :=
  Nat.add ec4519_1690_1_333 ec4519_1690_1_346

@[reducible] noncomputable def _root_.ec4519_1690_1_421 :
    Nat :=
  Nat.add ec4519_1690_1_358 ec4519_1690_1_328

@[reducible] noncomputable def _root_.ec4519_1690_1_422 :
    Nat :=
  Nat.add ec4519_1690_1_388 ec4519_1690_1_284

@[reducible] noncomputable def _root_.ec4519_1690_1_423 :
    Nat :=
  Nat.add ec4519_1690_1_389 ec4519_1690_1_286

@[reducible] noncomputable def _root_.ec4519_1690_1_424 :
    Nat :=
  ec4519_1690_1_2 ec4519_1690_1_423

@[reducible] noncomputable def _root_.ec4519_1690_1_425 :
    Nat :=
  ec4519_1690_1_2 ec4519_1690_1_422

@[reducible] noncomputable def _root_.ec4519_1690_1_426 :
    Nat :=
  Nat.add ec4519_1690_1_393 ec4519_1690_1_291

@[reducible] noncomputable def _root_.ec4519_1690_1_427 :
    Nat :=
  Nat.add ec4519_1690_1_396 ec4519_1690_1_294

@[reducible] noncomputable def _root_.ec4519_1690_1_428 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_426

@[reducible] noncomputable def _root_.ec4519_1690_1_429 :
    Nat :=
  ec4519_1690_1_4 ec4519_1690_1_427

@[reducible] noncomputable def _root_.ec4519_1690_1_431 :
    Nat :=
  Nat.add ec4519_1690_1_365 ec4519_1690_1_342

@[reducible] noncomputable def _root_.ec4519_1690_1_432 :
    Nat :=
  Nat.add ec4519_1690_1_344 ec4519_1690_1_372

@[reducible] noncomputable def _root_.ec4519_1690_1_433 :
    Nat :=
  Nat.add ec4519_1690_1_392 ec4519_1690_1_338

@[reducible] noncomputable def _root_.ec4519_1690_1_434 :
    Nat :=
  Nat.add ec4519_1690_1_345 ec4519_1690_1_381

@[reducible] noncomputable def _root_.ec4519_1690_1_435 :
    Nat :=
  Nat.add ec4519_1690_1_336 ec4519_1690_1_398

@[reducible] noncomputable def _root_.ec4519_1690_1_436 :
    Nat :=
  Nat.add ec4519_1690_1_382 ec4519_1690_1_348

@[reducible] noncomputable def _root_.ec4519_1690_1_437 :
    Nat :=
  Nat.add ec4519_1690_1_363 ec4519_1690_1_373

@[reducible] noncomputable def _root_.ec4519_1690_1_438 :
    Nat :=
  Nat.add ec4519_1690_1_384 ec4519_1690_1_362

@[reducible] noncomputable def _root_.ec4519_1690_1_439 :
    Nat :=
  Nat.add ec4519_1690_1_391 ec4519_1690_1_359

@[reducible] noncomputable def _root_.ec4519_1690_1_440 :
    Nat :=
  Nat.add ec4519_1690_1_364 ec4519_1690_1_397

@[reducible] noncomputable def _root_.ec4519_1690_1_441 :
    Nat :=
  Nat.add ec4519_1690_1_361 ec4519_1690_1_400

@[reducible] noncomputable def _root_.ec4519_1690_1_442 :
    Nat :=
  Nat.add ec4519_1690_1_390 ec4519_1690_1_374

@[reducible] noncomputable def _root_.ec4519_1690_1_443 :
    Nat :=
  Nat.add ec4519_1690_1_360 ec4519_1690_1_417

@[reducible] noncomputable def _root_.ec4519_1690_1_444 :
    Nat :=
  Nat.add ec4519_1690_1_411 ec4519_1690_1_383

@[reducible] noncomputable def _root_.ec4519_1690_1_445 :
    Nat :=
  Nat.add ec4519_1690_1_406 ec4519_1690_1_407

@[reducible] noncomputable def _root_.ec4519_1690_1_446 :
    Nat :=
  Nat.add ec4519_1690_1_375 ec4519_1690_1_425

@[reducible] noncomputable def _root_.ec4519_1690_1_447 :
    Nat :=
  Nat.add ec4519_1690_1_418 ec4519_1690_1_412

@[reducible] noncomputable def _root_.ec4519_1690_1_448 :
    Nat :=
  Nat.add ec4519_1690_1_349 ec4519_1690_1_436

@[reducible] noncomputable def _root_.ec4519_1690_1_449 :
    Nat :=
  Nat.add ec4519_1690_1_429 ec4519_1690_1_408

@[reducible] noncomputable def _root_.ec4519_1690_1_450 :
    Nat :=
  Nat.add ec4519_1690_1_399 ec4519_1690_1_433

@[reducible] noncomputable def _root_.ec4519_1690_1_451 :
    Nat :=
  Nat.add ec4519_1690_1_420 ec4519_1690_1_421

@[reducible] noncomputable def _root_.ec4519_1690_1_452 :
    Nat :=
  Nat.add ec4519_1690_1_413 ec4519_1690_1_435

@[reducible] noncomputable def _root_.ec4519_1690_1_453 :
    Nat :=
  Nat.add ec4519_1690_1_437 ec4519_1690_1_414

@[reducible] noncomputable def _root_.ec4519_1690_1_454 :
    Nat :=
  Nat.add ec4519_1690_1_424 ec4519_1690_1_428

@[reducible] noncomputable def _root_.ec4519_1690_1_455 :
    Nat :=
  Nat.add ec4519_1690_1_431 ec4519_1690_1_442

@[reducible] noncomputable def _root_.ec4519_1690_1_456 :
    Nat :=
  Nat.add ec4519_1690_1_439 ec4519_1690_1_434

@[reducible] noncomputable def _root_.ec4519_1690_1_457 :
    Nat :=
  Nat.add ec4519_1690_1_432 ec4519_1690_1_448

@[reducible] noncomputable def _root_.ec4519_1690_1_458 :
    Nat :=
  Nat.add ec4519_1690_1_444 ec4519_1690_1_443

@[reducible] noncomputable def _root_.ec4519_1690_1_459 :
    Nat :=
  Nat.add ec4519_1690_1_438 ec4519_1690_1_447

@[reducible] noncomputable def _root_.ec4519_1690_1_460 :
    Nat :=
  Nat.add ec4519_1690_1_450 ec4519_1690_1_441

@[reducible] noncomputable def _root_.ec4519_1690_1_461 :
    Nat :=
  Nat.add ec4519_1690_1_446 ec4519_1690_1_449

@[reducible] noncomputable def _root_.ec4519_1690_1_462 :
    Nat :=
  Nat.add ec4519_1690_1_454 ec4519_1690_1_445

@[reducible] noncomputable def _root_.ec4519_1690_1_463 :
    Nat :=
  Nat.add ec4519_1690_1_440 ec4519_1690_1_456

@[reducible] noncomputable def _root_.ec4519_1690_1_464 :
    Nat :=
  Nat.add ec4519_1690_1_452 ec4519_1690_1_455

@[reducible] noncomputable def _root_.ec4519_1690_1_465 :
    Nat :=
  Nat.add ec4519_1690_1_461 ec4519_1690_1_458

@[reducible] noncomputable def _root_.ec4519_1690_1_466 :
    Nat :=
  Nat.add ec4519_1690_1_462 ec4519_1690_1_459

variable {p}

namespace Bin

@[reducible] noncomputable def _root_.ec4519_2161_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2161_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2161_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_1

@[reducible] noncomputable def _root_.ec4519_2161_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_2161_1_3

@[reducible] noncomputable def _root_.ec4519_2161_1_14 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_2161_1_13

@[reducible] noncomputable def _root_.ec4519_2161_1_16 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_2161_1_13

@[reducible] noncomputable def _root_.ec4519_2161_1_18 :
    Nat :=
  ec4519_2161_1_14 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2161_1_19 :
    Nat :=
  ec4519_2161_1_16 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2161_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_10

@[reducible] noncomputable def _root_.ec4519_2161_1_21 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4519_2161_1_18

@[reducible] noncomputable def _root_.ec4519_2161_1_22 :
    Nat :=
  ec4519_2161_1_16 ec4519_2161_1_3

@[reducible] noncomputable def _root_.ec4519_2161_1_23 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_2161_1_19

@[reducible] noncomputable def _root_.ec4519_2161_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_20

@[reducible] noncomputable def _root_.ec4519_2161_1_25 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51472) (nat_lit 1) ec4519_2161_1_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51472))

@[reducible] noncomputable def _root_.ec4519_2161_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_24

@[reducible] noncomputable def _root_.ec4519_2161_1_27 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec4519_2161_1_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec4519_2161_1_28 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec4519_2161_1_23

@[reducible] noncomputable def _root_.ec4519_2161_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_26

@[reducible] noncomputable def _root_.ec4519_2161_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_30

@[reducible] noncomputable def _root_.ec4519_2161_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_31

@[reducible] noncomputable def _root_.ec4519_2161_1_33 :
    Nat :=
  Nat.add ec4519_2161_1_21 ec4519_2161_1_22

@[reducible] noncomputable def _root_.ec4519_2161_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_32

@[reducible] noncomputable def _root_.ec4519_2161_1_36 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51472) ec4519_2161_1_1 ec4519_2161_1_7 ec4519_2161_1_25

@[reducible] noncomputable def _root_.ec4519_2161_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_34

@[reducible] noncomputable def _root_.ec4519_2161_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_2161_1_38

@[reducible] noncomputable def _root_.ec4519_2161_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_2161_1_38

@[reducible] noncomputable def _root_.ec4519_2161_1_41 :
    Nat :=
  ec4519_2161_1_39 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2161_1_42 :
    Nat :=
  ec4519_2161_1_40 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2161_1_43 :
    Nat :=
  ec4519_2161_1_40 ec4519_2161_1_1

@[reducible] noncomputable def _root_.ec4519_2161_1_44 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_2161_1_42

@[reducible] noncomputable def _root_.ec4519_2161_1_45 :
    Nat :=
  ec4519_2161_1_39 ec4519_2161_1_1

@[reducible] noncomputable def _root_.ec4519_2161_1_46 :
    Nat :=
  ec4519_2161_1_40 ec4519_2161_1_10

@[reducible] noncomputable def _root_.ec4519_2161_1_47 :
    Nat :=
  ec4519_2161_1_39 ec4519_2161_1_10

@[reducible] noncomputable def _root_.ec4519_2161_1_48 :
    Nat :=
  ec4519_2161_1_2 ec4519_2161_1_44

@[reducible] noncomputable def _root_.ec4519_2161_1_49 :
    Nat :=
  ec4519_2161_1_40 ec4519_2161_1_20

@[reducible] noncomputable def _root_.ec4519_2161_1_51 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_2161_1_47

@[reducible] noncomputable def _root_.ec4519_2161_1_52 :
    Nat :=
  ec4519_2161_1_39 ec4519_2161_1_20

@[reducible] noncomputable def _root_.ec4519_2161_1_53 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_2161_1_52

@[reducible] noncomputable def _root_.ec4519_2161_1_54 :
    Nat :=
  ec4519_2161_1_40 ec4519_2161_1_24

@[reducible] noncomputable def _root_.ec4519_2161_1_55 :
    Nat :=
  ec4519_2161_1_39 ec4519_2161_1_24

@[reducible] noncomputable def _root_.ec4519_2161_1_56 :
    Nat :=
  ec4519_2161_1_39 ec4519_2161_1_26

@[reducible] noncomputable def _root_.ec4519_2161_1_57 :
    Nat :=
  ec4519_2161_1_40 ec4519_2161_1_26

@[reducible] noncomputable def _root_.ec4519_2161_1_58 :
    Nat :=
  ec4519_2161_1_40 ec4519_2161_1_30

@[reducible] noncomputable def _root_.ec4519_2161_1_59 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_2161_1_56

@[reducible] noncomputable def _root_.ec4519_2161_1_60 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_2161_1_57

@[reducible] noncomputable def _root_.ec4519_2161_1_61 :
    Nat :=
  ec4519_2161_1_39 ec4519_2161_1_30

@[reducible] noncomputable def _root_.ec4519_2161_1_63 :
    Nat :=
  ec4519_2161_1_40 ec4519_2161_1_31

@[reducible] noncomputable def _root_.ec4519_2161_1_64 :
    Nat :=
  ec4519_2161_1_39 ec4519_2161_1_31

@[reducible] noncomputable def _root_.ec4519_2161_1_66 :
    Nat :=
  ec4519_2161_1_39 ec4519_2161_1_32

@[reducible] noncomputable def _root_.ec4519_2161_1_67 :
    Nat :=
  Nat.mul (nat_lit 130) ec4519_2161_1_63

@[reducible] noncomputable def _root_.ec4519_2161_1_68 :
    Nat :=
  Nat.mul (nat_lit 210) ec4519_2161_1_64

@[reducible] noncomputable def _root_.ec4519_2161_1_69 :
    Nat :=
  ec4519_2161_1_40 ec4519_2161_1_32

@[reducible] noncomputable def _root_.ec4519_2161_1_70 :
    Nat :=
  ec4519_2161_1_39 ec4519_2161_1_34

@[reducible] noncomputable def _root_.ec4519_2161_1_71 :
    Nat :=
  ec4519_2161_1_40 ec4519_2161_1_34

@[reducible] noncomputable def _root_.ec4519_2161_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51472) ec4519_2161_1_10 ec4519_2161_1_37 ec4519_2161_1_36

@[reducible] noncomputable def _root_.ec4519_2161_1_73 :
    Nat :=
  Nat.add ec4519_2161_1_41 ec4519_2161_1_46

@[reducible] noncomputable def _root_.ec4519_2161_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_2161_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec4519_2161_1_3 ec4519_2161_1_62 ec4519_2161_1_27

@[reducible] noncomputable def _root_.ec4519_2161_1_75 :
    Nat :=
  ec4519_2161_1_2 ec4519_2161_1_73

@[reducible] noncomputable def _root_.ec4519_2161_1_76 :
    Nat :=
  Nat.add ec4519_2161_1_47 ec4519_2161_1_49

@[reducible] noncomputable def _root_.ec4519_2161_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74

@[reducible] noncomputable def _root_.ec4519_2161_1_81 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec4519_2161_1_76

@[reducible] noncomputable def _root_.ec4519_2161_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51472) ec4519_2161_1_20 ec4519_2161_1_8 ec4519_2161_1_72

@[reducible] noncomputable def _root_.ec4519_2161_1_83 :
    Nat :=
  Nat.add ec4519_2161_1_53 ec4519_2161_1_55

@[reducible] noncomputable def _root_.ec4519_2161_1_84 :
    Nat :=
  Nat.add ec4519_2161_1_51 ec4519_2161_1_60

@[reducible] noncomputable def _root_.ec4519_2161_1_85 :
    Nat :=
  Nat.add ec4519_2161_1_59 ec4519_2161_1_54

@[reducible] noncomputable def _root_.ec4519_2161_1_86 :
    Nat :=
  Nat.add ec4519_2161_1_45 ec4519_2161_1_71

@[reducible] noncomputable def _root_.ec4519_2161_1_87 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec4519_2161_1_84

@[reducible] noncomputable def _root_.ec4519_2161_1_88 :
    Nat :=
  ec4519_2161_1_0 ec4519_2161_1_85

@[reducible] noncomputable def _root_.ec4519_2161_1_89 :
    Nat :=
  ec4519_2161_1_0 ec4519_2161_1_86

@[reducible] noncomputable def _root_.ec4519_2161_1_90 :
    Nat :=
  Nat.add ec4519_2161_1_61 ec4519_2161_1_69

@[reducible] noncomputable def _root_.ec4519_2161_1_91 :
    Nat :=
  Nat.add ec4519_2161_1_68 ec4519_2161_1_58

@[reducible] noncomputable def _root_.ec4519_2161_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51472) ec4519_2161_1_24 ec4519_2161_1_5 ec4519_2161_1_82

@[reducible] noncomputable def _root_.ec4519_2161_1_93 :
    Nat :=
  ec4519_2161_1_4 ec4519_2161_1_91

@[reducible] noncomputable def _root_.ec4519_2161_1_94 :
    Nat :=
  ec4519_2161_1_4 ec4519_2161_1_90

@[reducible] noncomputable def _root_.ec4519_2161_1_95 :
    Nat :=
  Nat.add ec4519_2161_1_70 ec4519_2161_1_63

@[reducible] noncomputable def _root_.ec4519_2161_1_96 :
    Nat :=
  Nat.add ec4519_2161_1_66 ec4519_2161_1_67

@[reducible] noncomputable def _root_.ec4519_2161_1_97 :
    Nat :=
  ec4519_2161_1_4 ec4519_2161_1_96

@[reducible] noncomputable def _root_.ec4519_2161_1_98 :
    Nat :=
  ec4519_2161_1_0 ec4519_2161_1_95

@[reducible] noncomputable def _root_.ec4519_2161_1_99 :
    Nat :=
  Nat.add ec4519_2161_1_83 ec4519_2161_1_43

@[reducible] noncomputable def _root_.ec4519_2161_1_100 :
    Nat :=
  ec4519_2161_1_0 ec4519_2161_1_99

@[reducible] noncomputable def _root_.ec4519_2161_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 51472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 51472) ec4519_2161_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51472) ec4519_2161_1_26 ec4519_2161_1_6 ec4519_2161_1_92

@[reducible] noncomputable def _root_.ec4519_2161_1_102 :
    Nat :=
  Nat.add ec4519_2161_1_94 ec4519_2161_1_48

@[reducible] noncomputable def _root_.ec4519_2161_1_103 :
    Nat :=
  Nat.add ec4519_2161_1_87 ec4519_2161_1_98

@[reducible] noncomputable def _root_.ec4519_2161_1_104 :
    Nat :=
  Nat.add ec4519_2161_1_100 ec4519_2161_1_81

@[reducible] noncomputable def _root_.ec4519_2161_1_105 :
    Nat :=
  Nat.add ec4519_2161_1_93 ec4519_2161_1_97

@[reducible] noncomputable def _root_.ec4519_2161_1_107 :
    Nat :=
  Nat.add ec4519_2161_1_75 ec4519_2161_1_105

@[reducible] noncomputable def _root_.ec4519_2161_1_108 :
    Nat :=
  Nat.add ec4519_2161_1_88 ec4519_2161_1_103

@[reducible] noncomputable def _root_.ec4519_2161_1_109 :
    Nat :=
  Nat.add ec4519_2161_1_89 ec4519_2161_1_104

@[reducible] noncomputable def _root_.ec4519_2161_1_110 :
    Nat :=
  Nat.add ec4519_2161_1_102 ec4519_2161_1_107

@[reducible] noncomputable def _root_.ec4519_2161_1_111 :
    Nat :=
  Nat.add ec4519_2161_1_109 ec4519_2161_1_108

@[reducible] noncomputable def _root_.ec4519_2720_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4519_2720_1_1

@[reducible] noncomputable def _root_.ec4519_2720_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec4519_2720_1_3

@[reducible] noncomputable def _root_.ec4519_2720_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_8

@[reducible] noncomputable def _root_.ec4519_2720_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_2720_1_5

@[reducible] noncomputable def _root_.ec4519_2720_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_2720_1_17

@[reducible] noncomputable def _root_.ec4519_2720_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_2720_1_22

@[reducible] noncomputable def _root_.ec4519_2720_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_2720_1_17

@[reducible] noncomputable def _root_.ec4519_2720_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_2720_1_22

@[reducible] noncomputable def _root_.ec4519_2720_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_2720_1_18

@[reducible] noncomputable def _root_.ec4519_2720_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_2720_1_18

@[reducible] noncomputable def _root_.ec4519_2720_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_21

@[reducible] noncomputable def _root_.ec4519_2720_1_33 :
    Nat :=
  ec4519_2720_1_27 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_34 :
    Nat :=
  ec4519_2720_1_23 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_35 :
    Nat :=
  ec4519_2720_1_26 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_37 :
    Nat :=
  ec4519_2720_1_28 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_38 :
    Nat :=
  ec4519_2720_1_31 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_39 :
    Nat :=
  ec4519_2720_1_24 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_40 :
    Nat :=
  Nat.mul (nat_lit 100) ec4519_2720_1_38

@[reducible] noncomputable def _root_.ec4519_2720_1_41 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_2720_1_34

@[reducible] noncomputable def _root_.ec4519_2720_1_42 :
    Nat :=
  ec4519_2720_1_28 ec4519_2720_1_3

@[reducible] noncomputable def _root_.ec4519_2720_1_43 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_2720_1_35

@[reducible] noncomputable def _root_.ec4519_2720_1_44 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4519_2720_1_39

@[reducible] noncomputable def _root_.ec4519_2720_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_32

@[reducible] noncomputable def _root_.ec4519_2720_1_46 :
    Nat :=
  ec4519_2720_1_27 ec4519_2720_1_5

@[reducible] noncomputable def _root_.ec4519_2720_1_47 :
    Nat :=
  ec4519_2720_1_23 ec4519_2720_1_1

@[reducible] noncomputable def _root_.ec4519_2720_1_48 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_2720_1_33

@[reducible] noncomputable def _root_.ec4519_2720_1_49 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_2720_1_37

@[reducible] noncomputable def _root_.ec4519_2720_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 538768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 538768) (nat_lit 1) ec4519_2720_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 538768))

@[reducible] noncomputable def _root_.ec4519_2720_1_51 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec4519_2720_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec4519_2720_1_52 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec4519_2720_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec4519_2720_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_45

@[reducible] noncomputable def _root_.ec4519_2720_1_54 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec4519_2720_1_48

@[reducible] noncomputable def _root_.ec4519_2720_1_55 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec4519_2720_1_49

@[reducible] noncomputable def _root_.ec4519_2720_1_56 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec4519_2720_1_41

@[reducible] noncomputable def _root_.ec4519_2720_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_53

@[reducible] noncomputable def _root_.ec4519_2720_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_58

@[reducible] noncomputable def _root_.ec4519_2720_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_59

@[reducible] noncomputable def _root_.ec4519_2720_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_60

@[reducible] noncomputable def _root_.ec4519_2720_1_63 :
    Nat :=
  Nat.add ec4519_2720_1_40 ec4519_2720_1_42

@[reducible] noncomputable def _root_.ec4519_2720_1_65 :
    Nat :=
  Nat.add ec4519_2720_1_43 ec4519_2720_1_47

@[reducible] noncomputable def _root_.ec4519_2720_1_66 :
    Nat :=
  Nat.add ec4519_2720_1_44 ec4519_2720_1_46

@[reducible] noncomputable def _root_.ec4519_2720_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_61

@[reducible] noncomputable def _root_.ec4519_2720_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_69

@[reducible] noncomputable def _root_.ec4519_2720_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_70

@[reducible] noncomputable def _root_.ec4519_2720_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_71

@[reducible] noncomputable def _root_.ec4519_2720_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_72

@[reducible] noncomputable def _root_.ec4519_2720_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_73

@[reducible] noncomputable def _root_.ec4519_2720_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_75

@[reducible] noncomputable def _root_.ec4519_2720_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_76

@[reducible] noncomputable def _root_.ec4519_2720_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4519_2720_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec4519_2720_1_1 ec4519_2720_1_62 ec4519_2720_1_51

@[reducible] noncomputable def _root_.ec4519_2720_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_77

@[reducible] noncomputable def _root_.ec4519_2720_1_81 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 538768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 538768) ec4519_2720_1_8 ec4519_2720_1_68 ec4519_2720_1_50

@[reducible] noncomputable def _root_.ec4519_2720_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_80

@[reducible] noncomputable def _root_.ec4519_2720_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_83

@[reducible] noncomputable def _root_.ec4519_2720_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4519_2720_1_17 ec4519_2720_1_78

@[reducible] noncomputable def _root_.ec4519_2720_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_84

@[reducible] noncomputable def _root_.ec4519_2720_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_2720_1_89

@[reducible] noncomputable def _root_.ec4519_2720_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_2720_1_89

@[reducible] noncomputable def _root_.ec4519_2720_1_92 :
    Nat :=
  ec4519_2720_1_90 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_93 :
    Nat :=
  ec4519_2720_1_91 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_94 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_2720_1_93

@[reducible] noncomputable def _root_.ec4519_2720_1_95 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_8

@[reducible] noncomputable def _root_.ec4519_2720_1_96 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_8

@[reducible] noncomputable def _root_.ec4519_2720_1_97 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_21

@[reducible] noncomputable def _root_.ec4519_2720_1_98 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_2720_1_95

@[reducible] noncomputable def _root_.ec4519_2720_1_99 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_21

@[reducible] noncomputable def _root_.ec4519_2720_1_100 :
    Nat :=
  ec4519_2720_1_2 ec4519_2720_1_94

@[reducible] noncomputable def _root_.ec4519_2720_1_101 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_32

@[reducible] noncomputable def _root_.ec4519_2720_1_102 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_32

@[reducible] noncomputable def _root_.ec4519_2720_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_2720_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec4519_2720_1_5 ec4519_2720_1_79 ec4519_2720_1_52

@[reducible] noncomputable def _root_.ec4519_2720_1_104 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_45

@[reducible] noncomputable def _root_.ec4519_2720_1_105 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_45

@[reducible] noncomputable def _root_.ec4519_2720_1_106 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_53

@[reducible] noncomputable def _root_.ec4519_2720_1_107 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_53

@[reducible] noncomputable def _root_.ec4519_2720_1_108 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_58

@[reducible] noncomputable def _root_.ec4519_2720_1_109 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_58

@[reducible] noncomputable def _root_.ec4519_2720_1_111 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_59

@[reducible] noncomputable def _root_.ec4519_2720_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_2720_1_22 ec4519_2720_1_103

@[reducible] noncomputable def _root_.ec4519_2720_1_114 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_59

@[reducible] noncomputable def _root_.ec4519_2720_1_116 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_60

@[reducible] noncomputable def _root_.ec4519_2720_1_117 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_2720_1_114

@[reducible] noncomputable def _root_.ec4519_2720_1_118 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_2720_1_114

@[reducible] noncomputable def _root_.ec4519_2720_1_119 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_60

@[reducible] noncomputable def _root_.ec4519_2720_1_120 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_61

@[reducible] noncomputable def _root_.ec4519_2720_1_121 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_61

@[reducible] noncomputable def _root_.ec4519_2720_1_122 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_69

@[reducible] noncomputable def _root_.ec4519_2720_1_123 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_69

@[reducible] noncomputable def _root_.ec4519_2720_1_124 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_2720_1_122

@[reducible] noncomputable def _root_.ec4519_2720_1_125 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_70

@[reducible] noncomputable def _root_.ec4519_2720_1_126 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_2720_1_123

@[reducible] noncomputable def _root_.ec4519_2720_1_127 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_70

@[reducible] noncomputable def _root_.ec4519_2720_1_128 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_2720_1_123

@[reducible] noncomputable def _root_.ec4519_2720_1_129 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_71

@[reducible] noncomputable def _root_.ec4519_2720_1_130 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_71

@[reducible] noncomputable def _root_.ec4519_2720_1_131 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_72

@[reducible] noncomputable def _root_.ec4519_2720_1_132 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_72

@[reducible] noncomputable def _root_.ec4519_2720_1_133 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_73

@[reducible] noncomputable def _root_.ec4519_2720_1_134 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_73

@[reducible] noncomputable def _root_.ec4519_2720_1_135 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_75

@[reducible] noncomputable def _root_.ec4519_2720_1_136 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_75

@[reducible] noncomputable def _root_.ec4519_2720_1_137 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_76

@[reducible] noncomputable def _root_.ec4519_2720_1_138 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_76

@[reducible] noncomputable def _root_.ec4519_2720_1_139 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_77

@[reducible] noncomputable def _root_.ec4519_2720_1_140 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_77

@[reducible] noncomputable def _root_.ec4519_2720_1_141 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_80

@[reducible] noncomputable def _root_.ec4519_2720_1_142 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_80

@[reducible] noncomputable def _root_.ec4519_2720_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 538768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 538768) ec4519_2720_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 538768) ec4519_2720_1_21 ec4519_2720_1_82 ec4519_2720_1_81

@[reducible] noncomputable def _root_.ec4519_2720_1_144 :
    Nat :=
  Nat.mul (nat_lit 250) ec4519_2720_1_141

@[reducible] noncomputable def _root_.ec4519_2720_1_145 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_83

@[reducible] noncomputable def _root_.ec4519_2720_1_146 :
    Nat :=
  Nat.mul (nat_lit 200) ec4519_2720_1_142

@[reducible] noncomputable def _root_.ec4519_2720_1_147 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_83

@[reducible] noncomputable def _root_.ec4519_2720_1_148 :
    Nat :=
  ec4519_2720_1_91 ec4519_2720_1_84

@[reducible] noncomputable def _root_.ec4519_2720_1_149 :
    Nat :=
  ec4519_2720_1_90 ec4519_2720_1_84

@[reducible] noncomputable def _root_.ec4519_2720_1_150 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_2720_1_148

@[reducible] noncomputable def _root_.ec4519_2720_1_151 :
    Nat :=
  Nat.add ec4519_2720_1_92 ec4519_2720_1_96

@[reducible] noncomputable def _root_.ec4519_2720_1_152 :
    Nat :=
  ec4519_2720_1_2 ec4519_2720_1_151

@[reducible] noncomputable def _root_.ec4519_2720_1_153 :
    Nat :=
  Nat.add ec4519_2720_1_106 ec4519_2720_1_99

@[reducible] noncomputable def _root_.ec4519_2720_1_154 :
    Nat :=
  Nat.add ec4519_2720_1_95 ec4519_2720_1_111

@[reducible] noncomputable def _root_.ec4519_2720_1_155 :
    Nat :=
  ec4519_2720_1_4 ec4519_2720_1_153

@[reducible] noncomputable def _root_.ec4519_2720_1_156 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12543)) ec4519_2720_1_154

@[reducible] noncomputable def _root_.ec4519_2720_1_158 :
    Nat :=
  Nat.add ec4519_2720_1_98 ec4519_2720_1_124

@[reducible] noncomputable def _root_.ec4519_2720_1_159 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 48)) ec4519_2720_1_158

@[reducible] noncomputable def _root_.ec4519_2720_1_160 :
    Nat :=
  Nat.add ec4519_2720_1_117 ec4519_2720_1_116

@[reducible] noncomputable def _root_.ec4519_2720_1_161 :
    Nat :=
  Nat.add ec4519_2720_1_105 ec4519_2720_1_132

@[reducible] noncomputable def _root_.ec4519_2720_1_162 :
    Nat :=
  Nat.add ec4519_2720_1_118 ec4519_2720_1_120

@[reducible] noncomputable def _root_.ec4519_2720_1_163 :
    Nat :=
  ec4519_2720_1_7 ec4519_2720_1_161

@[reducible] noncomputable def _root_.ec4519_2720_1_164 :
    Nat :=
  Nat.add ec4519_2720_1_135 ec4519_2720_1_104

@[reducible] noncomputable def _root_.ec4519_2720_1_165 :
    Nat :=
  Nat.add ec4519_2720_1_128 ec4519_2720_1_119

@[reducible] noncomputable def _root_.ec4519_2720_1_166 :
    Nat :=
  Nat.add ec4519_2720_1_126 ec4519_2720_1_121

@[reducible] noncomputable def _root_.ec4519_2720_1_167 :
    Nat :=
  Nat.add ec4519_2720_1_97 ec4519_2720_1_142

@[reducible] noncomputable def _root_.ec4519_2720_1_168 :
    Nat :=
  ec4519_2720_1_4 ec4519_2720_1_165

@[reducible] noncomputable def _root_.ec4519_2720_1_169 :
    Nat :=
  ec4519_2720_1_7 ec4519_2720_1_164

@[reducible] noncomputable def _root_.ec4519_2720_1_170 :
    Nat :=
  Nat.add ec4519_2720_1_102 ec4519_2720_1_142

@[reducible] noncomputable def _root_.ec4519_2720_1_171 :
    Nat :=
  ec4519_2720_1_6 ec4519_2720_1_166

@[reducible] noncomputable def _root_.ec4519_2720_1_172 :
    Nat :=
  ec4519_2720_1_4 ec4519_2720_1_167

@[reducible] noncomputable def _root_.ec4519_2720_1_173 :
    Nat :=
  ec4519_2720_1_6 ec4519_2720_1_170

@[reducible] noncomputable def _root_.ec4519_2720_1_174 :
    Nat :=
  Nat.add ec4519_2720_1_129 ec4519_2720_1_125

@[reducible] noncomputable def _root_.ec4519_2720_1_175 :
    Nat :=
  ec4519_2720_1_7 ec4519_2720_1_174

@[reducible] noncomputable def _root_.ec4519_2720_1_176 :
    Nat :=
  Nat.add ec4519_2720_1_149 ec4519_2720_1_109

@[reducible] noncomputable def _root_.ec4519_2720_1_177 :
    Nat :=
  Nat.add ec4519_2720_1_131 ec4519_2720_1_134

@[reducible] noncomputable def _root_.ec4519_2720_1_178 :
    Nat :=
  Nat.add ec4519_2720_1_127 ec4519_2720_1_138

@[reducible] noncomputable def _root_.ec4519_2720_1_179 :
    Nat :=
  ec4519_2720_1_7 ec4519_2720_1_177

@[reducible] noncomputable def _root_.ec4519_2720_1_180 :
    Nat :=
  ec4519_2720_1_7 ec4519_2720_1_178

@[reducible] noncomputable def _root_.ec4519_2720_1_181 :
    Nat :=
  Nat.add ec4519_2720_1_130 ec4519_2720_1_146

@[reducible] noncomputable def _root_.ec4519_2720_1_182 :
    Nat :=
  ec4519_2720_1_7 ec4519_2720_1_181

@[reducible] noncomputable def _root_.ec4519_2720_1_183 :
    Nat :=
  Nat.add ec4519_2720_1_137 ec4519_2720_1_139

@[reducible] noncomputable def _root_.ec4519_2720_1_184 :
    Nat :=
  Nat.add ec4519_2720_1_144 ec4519_2720_1_133

@[reducible] noncomputable def _root_.ec4519_2720_1_185 :
    Nat :=
  ec4519_2720_1_7 ec4519_2720_1_184

@[reducible] noncomputable def _root_.ec4519_2720_1_186 :
    Nat :=
  Nat.add ec4519_2720_1_147 ec4519_2720_1_140

@[reducible] noncomputable def _root_.ec4519_2720_1_187 :
    Nat :=
  ec4519_2720_1_7 ec4519_2720_1_186

@[reducible] noncomputable def _root_.ec4519_2720_1_189 :
    Nat :=
  Nat.add ec4519_2720_1_145 ec4519_2720_1_150

@[reducible] noncomputable def _root_.ec4519_2720_1_190 :
    Nat :=
  ec4519_2720_1_7 ec4519_2720_1_189

@[reducible] noncomputable def _root_.ec4519_2720_1_191 :
    Nat :=
  Nat.add ec4519_2720_1_160 ec4519_2720_1_107

@[reducible] noncomputable def _root_.ec4519_2720_1_192 :
    Nat :=
  ec4519_2720_1_4 ec4519_2720_1_191

@[reducible] noncomputable def _root_.ec4519_2720_1_193 :
    Nat :=
  Nat.add ec4519_2720_1_162 ec4519_2720_1_108

@[reducible] noncomputable def _root_.ec4519_2720_1_194 :
    Nat :=
  ec4519_2720_1_6 ec4519_2720_1_193

@[reducible] noncomputable def _root_.ec4519_2720_1_195 :
    Nat :=
  Nat.add ec4519_2720_1_173 ec4519_2720_1_100

@[reducible] noncomputable def _root_.ec4519_2720_1_196 :
    Nat :=
  Nat.add ec4519_2720_1_176 ec4519_2720_1_101

@[reducible] noncomputable def _root_.ec4519_2720_1_197 :
    Nat :=
  ec4519_2720_1_6 ec4519_2720_1_196

@[reducible] noncomputable def _root_.ec4519_2720_1_198 :
    Nat :=
  Nat.add ec4519_2720_1_183 ec4519_2720_1_136

@[reducible] noncomputable def _root_.ec4519_2720_1_199 :
    Nat :=
  ec4519_2720_1_7 ec4519_2720_1_198

@[reducible] noncomputable def _root_.ec4519_2720_1_200 :
    Nat :=
  Nat.add ec4519_2720_1_171 ec4519_2720_1_159

@[reducible] noncomputable def _root_.ec4519_2720_1_201 :
    Nat :=
  Nat.add ec4519_2720_1_175 ec4519_2720_1_179

@[reducible] noncomputable def _root_.ec4519_2720_1_202 :
    Nat :=
  Nat.add ec4519_2720_1_155 ec4519_2720_1_192

@[reducible] noncomputable def _root_.ec4519_2720_1_203 :
    Nat :=
  Nat.add ec4519_2720_1_194 ec4519_2720_1_156

@[reducible] noncomputable def _root_.ec4519_2720_1_204 :
    Nat :=
  Nat.add ec4519_2720_1_185 ec4519_2720_1_187

@[reducible] noncomputable def _root_.ec4519_2720_1_205 :
    Nat :=
  Nat.add ec4519_2720_1_197 ec4519_2720_1_180

@[reducible] noncomputable def _root_.ec4519_2720_1_206 :
    Nat :=
  Nat.add ec4519_2720_1_169 ec4519_2720_1_199

@[reducible] noncomputable def _root_.ec4519_2720_1_207 :
    Nat :=
  Nat.add ec4519_2720_1_152 ec4519_2720_1_201

@[reducible] noncomputable def _root_.ec4519_2720_1_208 :
    Nat :=
  Nat.add ec4519_2720_1_168 ec4519_2720_1_200

@[reducible] noncomputable def _root_.ec4519_2720_1_209 :
    Nat :=
  Nat.add ec4519_2720_1_190 ec4519_2720_1_202

@[reducible] noncomputable def _root_.ec4519_2720_1_210 :
    Nat :=
  Nat.add ec4519_2720_1_172 ec4519_2720_1_205

@[reducible] noncomputable def _root_.ec4519_2720_1_211 :
    Nat :=
  Nat.add ec4519_2720_1_182 ec4519_2720_1_204

@[reducible] noncomputable def _root_.ec4519_2720_1_212 :
    Nat :=
  Nat.add ec4519_2720_1_163 ec4519_2720_1_206

@[reducible] noncomputable def _root_.ec4519_2720_1_213 :
    Nat :=
  Nat.add ec4519_2720_1_195 ec4519_2720_1_207

@[reducible] noncomputable def _root_.ec4519_2720_1_214 :
    Nat :=
  Nat.add ec4519_2720_1_203 ec4519_2720_1_208

@[reducible] noncomputable def _root_.ec4519_2720_1_215 :
    Nat :=
  Nat.add ec4519_2720_1_211 ec4519_2720_1_209

@[reducible] noncomputable def _root_.ec4519_2720_1_216 :
    Nat :=
  Nat.add ec4519_2720_1_210 ec4519_2720_1_212

@[reducible] noncomputable def _root_.ec4519_2720_1_217 :
    Nat :=
  Nat.add ec4519_2720_1_213 ec4519_2720_1_215

@[reducible] noncomputable def _root_.ec4519_2720_1_219 :
    Nat :=
  Nat.add ec4519_2720_1_214 ec4519_2720_1_216

@[reducible] noncomputable def _root_.ec4519_2930_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2930_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2930_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_2930_1_0

@[reducible] noncomputable def _root_.ec4519_2930_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_3

@[reducible] noncomputable def _root_.ec4519_2930_1_15 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_2930_1_12

@[reducible] noncomputable def _root_.ec4519_2930_1_16 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_2930_1_12

@[reducible] noncomputable def _root_.ec4519_2930_1_19 :
    Nat :=
  ec4519_2930_1_15 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2930_1_20 :
    Nat :=
  ec4519_2930_1_16 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2930_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_14

@[reducible] noncomputable def _root_.ec4519_2930_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_21

@[reducible] noncomputable def _root_.ec4519_2930_1_23 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_2930_1_20

@[reducible] noncomputable def _root_.ec4519_2930_1_24 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4519_2930_1_19

@[reducible] noncomputable def _root_.ec4519_2930_1_25 :
    Nat :=
  ec4519_2930_1_16 ec4519_2930_1_0

@[reducible] noncomputable def _root_.ec4519_2930_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_22

@[reducible] noncomputable def _root_.ec4519_2930_1_27 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75600) (nat_lit 1) ec4519_2930_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 75600))

@[reducible] noncomputable def _root_.ec4519_2930_1_28 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec4519_2930_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec4519_2930_1_29 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec4519_2930_1_23

@[reducible] noncomputable def _root_.ec4519_2930_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_26

@[reducible] noncomputable def _root_.ec4519_2930_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_31

@[reducible] noncomputable def _root_.ec4519_2930_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_32

@[reducible] noncomputable def _root_.ec4519_2930_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_33

@[reducible] noncomputable def _root_.ec4519_2930_1_36 :
    Nat :=
  Nat.add ec4519_2930_1_24 ec4519_2930_1_25

@[reducible] noncomputable def _root_.ec4519_2930_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_35

@[reducible] noncomputable def _root_.ec4519_2930_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_38

@[reducible] noncomputable def _root_.ec4519_2930_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_39

@[reducible] noncomputable def _root_.ec4519_2930_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_40

@[reducible] noncomputable def _root_.ec4519_2930_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_2930_1_41

@[reducible] noncomputable def _root_.ec4519_2930_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_2930_1_41

@[reducible] noncomputable def _root_.ec4519_2930_1_44 :
    Nat :=
  ec4519_2930_1_43 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2930_1_45 :
    Nat :=
  ec4519_2930_1_42 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2930_1_47 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_2930_1_45

@[reducible] noncomputable def _root_.ec4519_2930_1_48 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_3

@[reducible] noncomputable def _root_.ec4519_2930_1_49 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_3

@[reducible] noncomputable def _root_.ec4519_2930_1_50 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_2930_1_49

@[reducible] noncomputable def _root_.ec4519_2930_1_51 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_14

@[reducible] noncomputable def _root_.ec4519_2930_1_52 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_14

@[reducible] noncomputable def _root_.ec4519_2930_1_53 :
    Nat :=
  ec4519_2930_1_1 ec4519_2930_1_47

@[reducible] noncomputable def _root_.ec4519_2930_1_54 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_21

@[reducible] noncomputable def _root_.ec4519_2930_1_55 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_21

@[reducible] noncomputable def _root_.ec4519_2930_1_57 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_22

@[reducible] noncomputable def _root_.ec4519_2930_1_58 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_22

@[reducible] noncomputable def _root_.ec4519_2930_1_59 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75600) ec4519_2930_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75600) ec4519_2930_1_3 ec4519_2930_1_37 ec4519_2930_1_27

@[reducible] noncomputable def _root_.ec4519_2930_1_61 :
    Nat :=
  Nat.mul (nat_lit 210) ec4519_2930_1_58

@[reducible] noncomputable def _root_.ec4519_2930_1_62 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_26

@[reducible] noncomputable def _root_.ec4519_2930_1_63 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_26

@[reducible] noncomputable def _root_.ec4519_2930_1_64 :
    Nat :=
  Nat.mul (nat_lit 200) ec4519_2930_1_57

@[reducible] noncomputable def _root_.ec4519_2930_1_65 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_31

@[reducible] noncomputable def _root_.ec4519_2930_1_66 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_31

@[reducible] noncomputable def _root_.ec4519_2930_1_67 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_32

@[reducible] noncomputable def _root_.ec4519_2930_1_68 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_32

@[reducible] noncomputable def _root_.ec4519_2930_1_69 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_33

@[reducible] noncomputable def _root_.ec4519_2930_1_70 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_33

@[reducible] noncomputable def _root_.ec4519_2930_1_71 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_35

@[reducible] noncomputable def _root_.ec4519_2930_1_72 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_35

@[reducible] noncomputable def _root_.ec4519_2930_1_73 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_38

@[reducible] noncomputable def _root_.ec4519_2930_1_74 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_38

@[reducible] noncomputable def _root_.ec4519_2930_1_75 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_2930_1_74

@[reducible] noncomputable def _root_.ec4519_2930_1_76 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_39

@[reducible] noncomputable def _root_.ec4519_2930_1_77 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_39

@[reducible] noncomputable def _root_.ec4519_2930_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_2930_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec4519_2930_1_0 ec4519_2930_1_56 ec4519_2930_1_28

@[reducible] noncomputable def _root_.ec4519_2930_1_79 :
    Nat :=
  ec4519_2930_1_42 ec4519_2930_1_40

@[reducible] noncomputable def _root_.ec4519_2930_1_80 :
    Nat :=
  ec4519_2930_1_43 ec4519_2930_1_40

@[reducible] noncomputable def _root_.ec4519_2930_1_81 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_2930_1_80

@[reducible] noncomputable def _root_.ec4519_2930_1_82 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_2930_1_79

@[reducible] noncomputable def _root_.ec4519_2930_1_85 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_2930_1_12 ec4519_2930_1_78

@[reducible] noncomputable def _root_.ec4519_2930_1_87 :
    Nat :=
  Nat.add ec4519_2930_1_44 ec4519_2930_1_48

@[reducible] noncomputable def _root_.ec4519_2930_1_88 :
    Nat :=
  ec4519_2930_1_1 ec4519_2930_1_87

@[reducible] noncomputable def _root_.ec4519_2930_1_89 :
    Nat :=
  Nat.add ec4519_2930_1_55 ec4519_2930_1_52

@[reducible] noncomputable def _root_.ec4519_2930_1_90 :
    Nat :=
  ec4519_2930_1_4 ec4519_2930_1_89

@[reducible] noncomputable def _root_.ec4519_2930_1_91 :
    Nat :=
  Nat.add ec4519_2930_1_54 ec4519_2930_1_64

@[reducible] noncomputable def _root_.ec4519_2930_1_92 :
    Nat :=
  ec4519_2930_1_4 ec4519_2930_1_91

@[reducible] noncomputable def _root_.ec4519_2930_1_93 :
    Nat :=
  Nat.add ec4519_2930_1_51 ec4519_2930_1_69

@[reducible] noncomputable def _root_.ec4519_2930_1_94 :
    Nat :=
  Nat.add ec4519_2930_1_49 ec4519_2930_1_73

@[reducible] noncomputable def _root_.ec4519_2930_1_95 :
    Nat :=
  Nat.add ec4519_2930_1_63 ec4519_2930_1_65

@[reducible] noncomputable def _root_.ec4519_2930_1_96 :
    Nat :=
  Nat.add ec4519_2930_1_68 ec4519_2930_1_57

@[reducible] noncomputable def _root_.ec4519_2930_1_97 :
    Nat :=
  Nat.add ec4519_2930_1_61 ec4519_2930_1_66

@[reducible] noncomputable def _root_.ec4519_2930_1_98 :
    Nat :=
  ec4519_2930_1_4 ec4519_2930_1_93

@[reducible] noncomputable def _root_.ec4519_2930_1_99 :
    Nat :=
  ec4519_2930_1_4 ec4519_2930_1_97

@[reducible] noncomputable def _root_.ec4519_2930_1_100 :
    Nat :=
  ec4519_2930_1_2 ec4519_2930_1_96

@[reducible] noncomputable def _root_.ec4519_2930_1_101 :
    Nat :=
  ec4519_2930_1_4 ec4519_2930_1_95

@[reducible] noncomputable def _root_.ec4519_2930_1_102 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec4519_2930_1_94

@[reducible] noncomputable def _root_.ec4519_2930_1_103 :
    Nat :=
  Nat.add ec4519_2930_1_70 ec4519_2930_1_62

@[reducible] noncomputable def _root_.ec4519_2930_1_104 :
    Nat :=
  ec4519_2930_1_4 ec4519_2930_1_103

@[reducible] noncomputable def _root_.ec4519_2930_1_105 :
    Nat :=
  Nat.add ec4519_2930_1_50 ec4519_2930_1_82

@[reducible] noncomputable def _root_.ec4519_2930_1_106 :
    Nat :=
  Nat.add ec4519_2930_1_71 ec4519_2930_1_67

@[reducible] noncomputable def _root_.ec4519_2930_1_107 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec4519_2930_1_105

@[reducible] noncomputable def _root_.ec4519_2930_1_108 :
    Nat :=
  ec4519_2930_1_2 ec4519_2930_1_106

@[reducible] noncomputable def _root_.ec4519_2930_1_109 :
    Nat :=
  Nat.add ec4519_2930_1_53 ec4519_2930_1_88

@[reducible] noncomputable def _root_.ec4519_2930_1_110 :
    Nat :=
  Nat.add ec4519_2930_1_75 ec4519_2930_1_76

@[reducible] noncomputable def _root_.ec4519_2930_1_111 :
    Nat :=
  Nat.add ec4519_2930_1_81 ec4519_2930_1_77

@[reducible] noncomputable def _root_.ec4519_2930_1_112 :
    Nat :=
  ec4519_2930_1_2 ec4519_2930_1_111

@[reducible] noncomputable def _root_.ec4519_2930_1_113 :
    Nat :=
  Nat.add ec4519_2930_1_110 ec4519_2930_1_72

@[reducible] noncomputable def _root_.ec4519_2930_1_114 :
    Nat :=
  ec4519_2930_1_2 ec4519_2930_1_113

@[reducible] noncomputable def _root_.ec4519_2930_1_115 :
    Nat :=
  Nat.add ec4519_2930_1_90 ec4519_2930_1_104

@[reducible] noncomputable def _root_.ec4519_2930_1_116 :
    Nat :=
  Nat.add ec4519_2930_1_92 ec4519_2930_1_101

@[reducible] noncomputable def _root_.ec4519_2930_1_118 :
    Nat :=
  Nat.add ec4519_2930_1_107 ec4519_2930_1_100

@[reducible] noncomputable def _root_.ec4519_2930_1_119 :
    Nat :=
  Nat.add ec4519_2930_1_98 ec4519_2930_1_109

@[reducible] noncomputable def _root_.ec4519_2930_1_120 :
    Nat :=
  Nat.add ec4519_2930_1_102 ec4519_2930_1_112

@[reducible] noncomputable def _root_.ec4519_2930_1_121 :
    Nat :=
  Nat.add ec4519_2930_1_108 ec4519_2930_1_114

@[reducible] noncomputable def _root_.ec4519_2930_1_122 :
    Nat :=
  Nat.add ec4519_2930_1_115 ec4519_2930_1_116

@[reducible] noncomputable def _root_.ec4519_2930_1_123 :
    Nat :=
  Nat.add ec4519_2930_1_99 ec4519_2930_1_121

@[reducible] noncomputable def _root_.ec4519_2930_1_124 :
    Nat :=
  Nat.add ec4519_2930_1_120 ec4519_2930_1_118

@[reducible] noncomputable def _root_.ec4519_2930_1_125 :
    Nat :=
  Nat.add ec4519_2930_1_119 ec4519_2930_1_122

@[reducible] noncomputable def _root_.ec4519_2930_1_126 :
    Nat :=
  Nat.add ec4519_2930_1_123 ec4519_2930_1_124

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

/-! ## Packet certificates -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}

namespace Extract

@[reducible] noncomputable def _root_.ec4519_4562_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_6

@[reducible] noncomputable def _root_.ec4519_4562_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4519_4562_1_2

@[reducible] noncomputable def _root_.ec4519_4562_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_4562_1_0

@[reducible] noncomputable def _root_.ec4519_4562_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_4562_1_15

@[reducible] noncomputable def _root_.ec4519_4562_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_4562_1_15

@[reducible] noncomputable def _root_.ec4519_4562_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_4562_1_16

@[reducible] noncomputable def _root_.ec4519_4562_1_22 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_4562_1_16

@[reducible] noncomputable def _root_.ec4519_4562_1_24 :
    Nat :=
  ec4519_4562_1_19 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_25 :
    Nat :=
  ec4519_4562_1_20 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_12

@[reducible] noncomputable def _root_.ec4519_4562_1_27 :
    Nat :=
  ec4519_4562_1_22 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_28 :
    Nat :=
  ec4519_4562_1_21 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_26

@[reducible] noncomputable def _root_.ec4519_4562_1_31 :
    Nat :=
  ec4519_4562_1_20 ec4519_4562_1_2

@[reducible] noncomputable def _root_.ec4519_4562_1_32 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_4562_1_25

@[reducible] noncomputable def _root_.ec4519_4562_1_33 :
    Nat :=
  ec4519_4562_1_21 ec4519_4562_1_0

@[reducible] noncomputable def _root_.ec4519_4562_1_34 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_4562_1_28

@[reducible] noncomputable def _root_.ec4519_4562_1_35 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4519_4562_1_27

@[reducible] noncomputable def _root_.ec4519_4562_1_36 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_4562_1_31

@[reducible] noncomputable def _root_.ec4519_4562_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_30

@[reducible] noncomputable def _root_.ec4519_4562_1_38 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec4519_4562_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec4519_4562_1_39 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16081584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) (nat_lit 1) ec4519_4562_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16081584))

@[reducible] noncomputable def _root_.ec4519_4562_1_41 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec4519_4562_1_34

@[reducible] noncomputable def _root_.ec4519_4562_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_37

@[reducible] noncomputable def _root_.ec4519_4562_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_42

@[reducible] noncomputable def _root_.ec4519_4562_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_43

@[reducible] noncomputable def _root_.ec4519_4562_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_44

@[reducible] noncomputable def _root_.ec4519_4562_1_46 :
    Nat :=
  Nat.add ec4519_4562_1_35 ec4519_4562_1_33

@[reducible] noncomputable def _root_.ec4519_4562_1_47 :
    Nat :=
  Nat.add ec4519_4562_1_24 ec4519_4562_1_36

@[reducible] noncomputable def _root_.ec4519_4562_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_45

@[reducible] noncomputable def _root_.ec4519_4562_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_50

@[reducible] noncomputable def _root_.ec4519_4562_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_51

@[reducible] noncomputable def _root_.ec4519_4562_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_52

@[reducible] noncomputable def _root_.ec4519_4562_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_53

@[reducible] noncomputable def _root_.ec4519_4562_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16081584) ec4519_4562_1_54

@[reducible] noncomputable def _root_.ec4519_4562_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_4562_1_56

@[reducible] noncomputable def _root_.ec4519_4562_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_4562_1_56

@[reducible] noncomputable def _root_.ec4519_4562_1_59 :
    Nat :=
  ec4519_4562_1_57 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_60 :
    Nat :=
  ec4519_4562_1_58 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_61 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_6

@[reducible] noncomputable def _root_.ec4519_4562_1_62 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_4562_1_60

@[reducible] noncomputable def _root_.ec4519_4562_1_63 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_6

@[reducible] noncomputable def _root_.ec4519_4562_1_65 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_12

@[reducible] noncomputable def _root_.ec4519_4562_1_66 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_12

@[reducible] noncomputable def _root_.ec4519_4562_1_67 :
    Nat :=
  ec4519_4562_1_5 ec4519_4562_1_62

@[reducible] noncomputable def _root_.ec4519_4562_1_69 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_26

@[reducible] noncomputable def _root_.ec4519_4562_1_70 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_26

@[reducible] noncomputable def _root_.ec4519_4562_1_71 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_30

@[reducible] noncomputable def _root_.ec4519_4562_1_72 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_30

@[reducible] noncomputable def _root_.ec4519_4562_1_73 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_37

@[reducible] noncomputable def _root_.ec4519_4562_1_74 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_37

@[reducible] noncomputable def _root_.ec4519_4562_1_75 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_4562_1_72

@[reducible] noncomputable def _root_.ec4519_4562_1_76 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_42

@[reducible] noncomputable def _root_.ec4519_4562_1_77 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_42

@[reducible] noncomputable def _root_.ec4519_4562_1_78 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_43

@[reducible] noncomputable def _root_.ec4519_4562_1_79 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_4562_1_77

@[reducible] noncomputable def _root_.ec4519_4562_1_80 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_43

@[reducible] noncomputable def _root_.ec4519_4562_1_81 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_44

@[reducible] noncomputable def _root_.ec4519_4562_1_82 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_44

@[reducible] noncomputable def _root_.ec4519_4562_1_83 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_4562_1_81

@[reducible] noncomputable def _root_.ec4519_4562_1_84 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_4562_1_82

@[reducible] noncomputable def _root_.ec4519_4562_1_85 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_45

@[reducible] noncomputable def _root_.ec4519_4562_1_86 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_45

@[reducible] noncomputable def _root_.ec4519_4562_1_87 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_4562_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec4519_4562_1_0 ec4519_4562_1_64 ec4519_4562_1_38

@[reducible] noncomputable def _root_.ec4519_4562_1_88 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_50

@[reducible] noncomputable def _root_.ec4519_4562_1_89 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_50

@[reducible] noncomputable def _root_.ec4519_4562_1_90 :
    Nat :=
  Nat.mul (nat_lit 2000) ec4519_4562_1_89

@[reducible] noncomputable def _root_.ec4519_4562_1_91 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_51

@[reducible] noncomputable def _root_.ec4519_4562_1_92 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_51

@[reducible] noncomputable def _root_.ec4519_4562_1_93 :
    Nat :=
  Nat.mul (nat_lit 381) ec4519_4562_1_88

@[reducible] noncomputable def _root_.ec4519_4562_1_94 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_52

@[reducible] noncomputable def _root_.ec4519_4562_1_95 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_52

@[reducible] noncomputable def _root_.ec4519_4562_1_97 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_53

@[reducible] noncomputable def _root_.ec4519_4562_1_98 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_53

@[reducible] noncomputable def _root_.ec4519_4562_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87

@[reducible] noncomputable def _root_.ec4519_4562_1_102 :
    Nat :=
  ec4519_4562_1_58 ec4519_4562_1_54

@[reducible] noncomputable def _root_.ec4519_4562_1_103 :
    Nat :=
  ec4519_4562_1_57 ec4519_4562_1_54

@[reducible] noncomputable def _root_.ec4519_4562_1_104 :
    Nat :=
  Nat.add ec4519_4562_1_63 ec4519_4562_1_65

@[reducible] noncomputable def _root_.ec4519_4562_1_105 :
    Nat :=
  Nat.add ec4519_4562_1_59 ec4519_4562_1_71

@[reducible] noncomputable def _root_.ec4519_4562_1_106 :
    Nat :=
  ec4519_4562_1_1 ec4519_4562_1_104

@[reducible] noncomputable def _root_.ec4519_4562_1_107 :
    Nat :=
  Nat.add ec4519_4562_1_66 ec4519_4562_1_69

@[reducible] noncomputable def _root_.ec4519_4562_1_108 :
    Nat :=
  ec4519_4562_1_5 ec4519_4562_1_105

@[reducible] noncomputable def _root_.ec4519_4562_1_109 :
    Nat :=
  ec4519_4562_1_1 ec4519_4562_1_107

@[reducible] noncomputable def _root_.ec4519_4562_1_110 :
    Nat :=
  Nat.add ec4519_4562_1_72 ec4519_4562_1_76

@[reducible] noncomputable def _root_.ec4519_4562_1_111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 414399)) ec4519_4562_1_110

@[reducible] noncomputable def _root_.ec4519_4562_1_112 :
    Nat :=
  Nat.add ec4519_4562_1_91 ec4519_4562_1_61

@[reducible] noncomputable def _root_.ec4519_4562_1_113 :
    Nat :=
  ec4519_4562_1_1 ec4519_4562_1_112

@[reducible] noncomputable def _root_.ec4519_4562_1_114 :
    Nat :=
  Nat.add ec4519_4562_1_75 ec4519_4562_1_83

@[reducible] noncomputable def _root_.ec4519_4562_1_115 :
    Nat :=
  Nat.add ec4519_4562_1_79 ec4519_4562_1_80

@[reducible] noncomputable def _root_.ec4519_4562_1_116 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1618)) ec4519_4562_1_114

@[reducible] noncomputable def _root_.ec4519_4562_1_117 :
    Nat :=
  Nat.add ec4519_4562_1_84 ec4519_4562_1_78

@[reducible] noncomputable def _root_.ec4519_4562_1_118 :
    Nat :=
  ec4519_4562_1_4 ec4519_4562_1_117

@[reducible] noncomputable def _root_.ec4519_4562_1_119 :
    Nat :=
  Nat.add ec4519_4562_1_74 ec4519_4562_1_97

@[reducible] noncomputable def _root_.ec4519_4562_1_120 :
    Nat :=
  ec4519_4562_1_4 ec4519_4562_1_119

@[reducible] noncomputable def _root_.ec4519_4562_1_121 :
    Nat :=
  Nat.add ec4519_4562_1_90 ec4519_4562_1_86

@[reducible] noncomputable def _root_.ec4519_4562_1_122 :
    Nat :=
  Nat.add ec4519_4562_1_85 ec4519_4562_1_92

@[reducible] noncomputable def _root_.ec4519_4562_1_123 :
    Nat :=
  Nat.add ec4519_4562_1_102 ec4519_4562_1_76

@[reducible] noncomputable def _root_.ec4519_4562_1_124 :
    Nat :=
  ec4519_4562_1_1 ec4519_4562_1_122

@[reducible] noncomputable def _root_.ec4519_4562_1_125 :
    Nat :=
  ec4519_4562_1_1 ec4519_4562_1_121

@[reducible] noncomputable def _root_.ec4519_4562_1_126 :
    Nat :=
  Nat.add ec4519_4562_1_98 ec4519_4562_1_88

@[reducible] noncomputable def _root_.ec4519_4562_1_127 :
    Nat :=
  Nat.add ec4519_4562_1_94 ec4519_4562_1_93

@[reducible] noncomputable def _root_.ec4519_4562_1_128 :
    Nat :=
  ec4519_4562_1_1 ec4519_4562_1_127

@[reducible] noncomputable def _root_.ec4519_4562_1_129 :
    Nat :=
  ec4519_4562_1_4 ec4519_4562_1_126

@[reducible] noncomputable def _root_.ec4519_4562_1_130 :
    Nat :=
  Nat.add ec4519_4562_1_103 ec4519_4562_1_95

@[reducible] noncomputable def _root_.ec4519_4562_1_131 :
    Nat :=
  ec4519_4562_1_1 ec4519_4562_1_130

@[reducible] noncomputable def _root_.ec4519_4562_1_132 :
    Nat :=
  Nat.add ec4519_4562_1_115 ec4519_4562_1_73

@[reducible] noncomputable def _root_.ec4519_4562_1_133 :
    Nat :=
  ec4519_4562_1_4 ec4519_4562_1_132

@[reducible] noncomputable def _root_.ec4519_4562_1_134 :
    Nat :=
  Nat.add ec4519_4562_1_70 ec4519_4562_1_123

@[reducible] noncomputable def _root_.ec4519_4562_1_135 :
    Nat :=
  ec4519_4562_1_1 ec4519_4562_1_134

@[reducible] noncomputable def _root_.ec4519_4562_1_136 :
    Nat :=
  Nat.add ec4519_4562_1_131 ec4519_4562_1_67

@[reducible] noncomputable def _root_.ec4519_4562_1_138 :
    Nat :=
  Nat.add ec4519_4562_1_109 ec4519_4562_1_120

@[reducible] noncomputable def _root_.ec4519_4562_1_139 :
    Nat :=
  Nat.add ec4519_4562_1_124 ec4519_4562_1_106

@[reducible] noncomputable def _root_.ec4519_4562_1_140 :
    Nat :=
  Nat.add ec4519_4562_1_108 ec4519_4562_1_125

@[reducible] noncomputable def _root_.ec4519_4562_1_141 :
    Nat :=
  Nat.add ec4519_4562_1_118 ec4519_4562_1_116

@[reducible] noncomputable def _root_.ec4519_4562_1_142 :
    Nat :=
  Nat.add ec4519_4562_1_128 ec4519_4562_1_113

@[reducible] noncomputable def _root_.ec4519_4562_1_143 :
    Nat :=
  Nat.add ec4519_4562_1_133 ec4519_4562_1_111

@[reducible] noncomputable def _root_.ec4519_4562_1_144 :
    Nat :=
  Nat.add ec4519_4562_1_129 ec4519_4562_1_135

@[reducible] noncomputable def _root_.ec4519_4562_1_145 :
    Nat :=
  Nat.add ec4519_4562_1_136 ec4519_4562_1_140

@[reducible] noncomputable def _root_.ec4519_4562_1_146 :
    Nat :=
  Nat.add ec4519_4562_1_142 ec4519_4562_1_138

@[reducible] noncomputable def _root_.ec4519_4562_1_147 :
    Nat :=
  Nat.add ec4519_4562_1_143 ec4519_4562_1_141

@[reducible] noncomputable def _root_.ec4519_4562_1_148 :
    Nat :=
  Nat.add ec4519_4562_1_144 ec4519_4562_1_139

@[reducible] noncomputable def _root_.ec4519_4562_1_149 :
    Nat :=
  Nat.add ec4519_4562_1_145 ec4519_4562_1_146

@[reducible] noncomputable def _root_.ec4519_4562_1_150 :
    Nat :=
  Nat.add ec4519_4562_1_147 ec4519_4562_1_148

@[reducible] noncomputable def _root_.ec4519_4721_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_0

@[reducible] noncomputable def _root_.ec4519_4721_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4519_4721_1_1

@[reducible] noncomputable def _root_.ec4519_4721_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_4721_1_6

@[reducible] noncomputable def _root_.ec4519_4721_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_4721_1_18

@[reducible] noncomputable def _root_.ec4519_4721_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_4721_1_14

@[reducible] noncomputable def _root_.ec4519_4721_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_4721_1_14

@[reducible] noncomputable def _root_.ec4519_4721_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_4721_1_18

@[reducible] noncomputable def _root_.ec4519_4721_1_25 :
    Nat :=
  ec4519_4721_1_21 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_27 :
    Nat :=
  ec4519_4721_1_19 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_28 :
    Nat :=
  ec4519_4721_1_24 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_29 :
    Nat :=
  ec4519_4721_1_20 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_13

@[reducible] noncomputable def _root_.ec4519_4721_1_33 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_4721_1_29

@[reducible] noncomputable def _root_.ec4519_4721_1_34 :
    Nat :=
  ec4519_4721_1_20 ec4519_4721_1_1

@[reducible] noncomputable def _root_.ec4519_4721_1_35 :
    Nat :=
  ec4519_4721_1_19 ec4519_4721_1_6

@[reducible] noncomputable def _root_.ec4519_4721_1_36 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_4721_1_27

@[reducible] noncomputable def _root_.ec4519_4721_1_37 :
    Nat :=
  Nat.mul (nat_lit 10000) ec4519_4721_1_28

@[reducible] noncomputable def _root_.ec4519_4721_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_31

@[reducible] noncomputable def _root_.ec4519_4721_1_39 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec4519_4721_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def _root_.ec4519_4721_1_40 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_4721_1_34

@[reducible] noncomputable def _root_.ec4519_4721_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_38

@[reducible] noncomputable def _root_.ec4519_4721_1_43 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec4519_4721_1_36

@[reducible] noncomputable def _root_.ec4519_4721_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_41

@[reducible] noncomputable def _root_.ec4519_4721_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_44

@[reducible] noncomputable def _root_.ec4519_4721_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_45

@[reducible] noncomputable def _root_.ec4519_4721_1_47 :
    Nat :=
  Nat.add ec4519_4721_1_37 ec4519_4721_1_35

@[reducible] noncomputable def _root_.ec4519_4721_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_46

@[reducible] noncomputable def _root_.ec4519_4721_1_50 :
    Nat :=
  Nat.add ec4519_4721_1_25 ec4519_4721_1_40

@[reducible] noncomputable def _root_.ec4519_4721_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_48

@[reducible] noncomputable def _root_.ec4519_4721_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_51

@[reducible] noncomputable def _root_.ec4519_4721_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_53

@[reducible] noncomputable def _root_.ec4519_4721_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_54

@[reducible] noncomputable def _root_.ec4519_4721_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_55

@[reducible] noncomputable def _root_.ec4519_4721_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_56

@[reducible] noncomputable def _root_.ec4519_4721_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_58

@[reducible] noncomputable def _root_.ec4519_4721_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_59

@[reducible] noncomputable def _root_.ec4519_4721_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_60

@[reducible] noncomputable def _root_.ec4519_4721_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756240) ec4519_4721_1_62

@[reducible] noncomputable def _root_.ec4519_4721_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_4721_1_64

@[reducible] noncomputable def _root_.ec4519_4721_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_4721_1_64

@[reducible] noncomputable def _root_.ec4519_4721_1_67 :
    Nat :=
  ec4519_4721_1_66 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_68 :
    Nat :=
  ec4519_4721_1_65 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_69 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_0

@[reducible] noncomputable def _root_.ec4519_4721_1_70 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_0

@[reducible] noncomputable def _root_.ec4519_4721_1_71 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_13

@[reducible] noncomputable def _root_.ec4519_4721_1_72 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_13

@[reducible] noncomputable def _root_.ec4519_4721_1_73 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_4721_1_70

@[reducible] noncomputable def _root_.ec4519_4721_1_74 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_31

@[reducible] noncomputable def _root_.ec4519_4721_1_75 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_31

@[reducible] noncomputable def _root_.ec4519_4721_1_76 :
    Nat :=
  ec4519_4721_1_3 ec4519_4721_1_73

@[reducible] noncomputable def _root_.ec4519_4721_1_77 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_4721_1_75

@[reducible] noncomputable def _root_.ec4519_4721_1_78 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_38

@[reducible] noncomputable def _root_.ec4519_4721_1_79 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_38

@[reducible] noncomputable def _root_.ec4519_4721_1_80 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_41

@[reducible] noncomputable def _root_.ec4519_4721_1_81 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_41

@[reducible] noncomputable def _root_.ec4519_4721_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec4519_4721_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec4519_4721_1_6 ec4519_4721_1_61 ec4519_4721_1_39

@[reducible] noncomputable def _root_.ec4519_4721_1_83 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_44

@[reducible] noncomputable def _root_.ec4519_4721_1_84 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_44

@[reducible] noncomputable def _root_.ec4519_4721_1_85 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_45

@[reducible] noncomputable def _root_.ec4519_4721_1_86 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_45

@[reducible] noncomputable def _root_.ec4519_4721_1_87 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_46

@[reducible] noncomputable def _root_.ec4519_4721_1_88 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_46

@[reducible] noncomputable def _root_.ec4519_4721_1_89 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_48

@[reducible] noncomputable def _root_.ec4519_4721_1_91 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82

@[reducible] noncomputable def _root_.ec4519_4721_1_92 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_48

@[reducible] noncomputable def _root_.ec4519_4721_1_95 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_51

@[reducible] noncomputable def _root_.ec4519_4721_1_96 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_51

@[reducible] noncomputable def _root_.ec4519_4721_1_97 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_53

@[reducible] noncomputable def _root_.ec4519_4721_1_98 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_53

@[reducible] noncomputable def _root_.ec4519_4721_1_99 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_4721_1_96

@[reducible] noncomputable def _root_.ec4519_4721_1_100 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_54

@[reducible] noncomputable def _root_.ec4519_4721_1_101 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_54

@[reducible] noncomputable def _root_.ec4519_4721_1_102 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_55

@[reducible] noncomputable def _root_.ec4519_4721_1_103 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_55

@[reducible] noncomputable def _root_.ec4519_4721_1_104 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_56

@[reducible] noncomputable def _root_.ec4519_4721_1_105 :
    Nat :=
  Nat.mul (nat_lit 381) ec4519_4721_1_102

@[reducible] noncomputable def _root_.ec4519_4721_1_106 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_56

@[reducible] noncomputable def _root_.ec4519_4721_1_107 :
    Nat :=
  Nat.mul (nat_lit 2000) ec4519_4721_1_103

@[reducible] noncomputable def _root_.ec4519_4721_1_108 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_4721_1_104

@[reducible] noncomputable def _root_.ec4519_4721_1_109 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_58

@[reducible] noncomputable def _root_.ec4519_4721_1_110 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_58

@[reducible] noncomputable def _root_.ec4519_4721_1_111 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_4721_1_106

@[reducible] noncomputable def _root_.ec4519_4721_1_112 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_59

@[reducible] noncomputable def _root_.ec4519_4721_1_113 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_59

@[reducible] noncomputable def _root_.ec4519_4721_1_114 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_60

@[reducible] noncomputable def _root_.ec4519_4721_1_115 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_60

@[reducible] noncomputable def _root_.ec4519_4721_1_116 :
    Nat :=
  ec4519_4721_1_65 ec4519_4721_1_62

@[reducible] noncomputable def _root_.ec4519_4721_1_117 :
    Nat :=
  ec4519_4721_1_66 ec4519_4721_1_62

@[reducible] noncomputable def _root_.ec4519_4721_1_118 :
    Nat → Nat :=
  Nat.add ec4519_4721_1_116

@[reducible] noncomputable def _root_.ec4519_4721_1_119 :
    Nat :=
  Nat.add ec4519_4721_1_67 ec4519_4721_1_72

@[reducible] noncomputable def _root_.ec4519_4721_1_120 :
    Nat :=
  ec4519_4721_1_7 ec4519_4721_1_119

@[reducible] noncomputable def _root_.ec4519_4721_1_121 :
    Nat :=
  Nat.add ec4519_4721_1_69 ec4519_4721_1_74

@[reducible] noncomputable def _root_.ec4519_4721_1_122 :
    Nat :=
  ec4519_4721_1_3 ec4519_4721_1_121

@[reducible] noncomputable def _root_.ec4519_4721_1_123 :
    Nat :=
  Nat.add ec4519_4721_1_81 ec4519_4721_1_83

@[reducible] noncomputable def _root_.ec4519_4721_1_124 :
    Nat :=
  ec4519_4721_1_7 ec4519_4721_1_123

@[reducible] noncomputable def _root_.ec4519_4721_1_125 :
    Nat :=
  Nat.add ec4519_4721_1_92 ec4519_4721_1_79

@[reducible] noncomputable def _root_.ec4519_4721_1_126 :
    Nat :=
  Nat.add ec4519_4721_1_84 ec4519_4721_1_85

@[reducible] noncomputable def _root_.ec4519_4721_1_127 :
    Nat :=
  Nat.add ec4519_4721_1_75 ec4519_4721_1_95

@[reducible] noncomputable def _root_.ec4519_4721_1_128 :
    Nat :=
  ec4519_4721_1_2 ec4519_4721_1_125

@[reducible] noncomputable def _root_.ec4519_4721_1_129 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 219327)) ec4519_4721_1_127

@[reducible] noncomputable def _root_.ec4519_4721_1_130 :
    Nat :=
  ec4519_4721_1_7 ec4519_4721_1_126

@[reducible] noncomputable def _root_.ec4519_4721_1_131 :
    Nat :=
  Nat.add ec4519_4721_1_78 ec4519_4721_1_102

@[reducible] noncomputable def _root_.ec4519_4721_1_132 :
    Nat :=
  Nat.add ec4519_4721_1_87 ec4519_4721_1_95

@[reducible] noncomputable def _root_.ec4519_4721_1_133 :
    Nat :=
  ec4519_4721_1_118 ec4519_4721_1_68

@[reducible] noncomputable def _root_.ec4519_4721_1_134 :
    Nat :=
  ec4519_4721_1_2 ec4519_4721_1_131

@[reducible] noncomputable def _root_.ec4519_4721_1_135 :
    Nat :=
  Nat.add ec4519_4721_1_77 ec4519_4721_1_111

@[reducible] noncomputable def _root_.ec4519_4721_1_136 :
    Nat :=
  Nat.add ec4519_4721_1_109 ec4519_4721_1_80

@[reducible] noncomputable def _root_.ec4519_4721_1_137 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 856)) ec4519_4721_1_135

@[reducible] noncomputable def _root_.ec4519_4721_1_138 :
    Nat :=
  ec4519_4721_1_7 ec4519_4721_1_136

@[reducible] noncomputable def _root_.ec4519_4721_1_139 :
    Nat :=
  Nat.add ec4519_4721_1_99 ec4519_4721_1_101

@[reducible] noncomputable def _root_.ec4519_4721_1_140 :
    Nat :=
  Nat.add ec4519_4721_1_88 ec4519_4721_1_114

@[reducible] noncomputable def _root_.ec4519_4721_1_141 :
    Nat :=
  Nat.add ec4519_4721_1_107 ec4519_4721_1_98

@[reducible] noncomputable def _root_.ec4519_4721_1_142 :
    Nat :=
  Nat.add ec4519_4721_1_97 ec4519_4721_1_110

@[reducible] noncomputable def _root_.ec4519_4721_1_143 :
    Nat :=
  ec4519_4721_1_7 ec4519_4721_1_140

@[reducible] noncomputable def _root_.ec4519_4721_1_144 :
    Nat :=
  ec4519_4721_1_7 ec4519_4721_1_141

@[reducible] noncomputable def _root_.ec4519_4721_1_145 :
    Nat :=
  Nat.add ec4519_4721_1_108 ec4519_4721_1_100

@[reducible] noncomputable def _root_.ec4519_4721_1_146 :
    Nat :=
  ec4519_4721_1_7 ec4519_4721_1_142

@[reducible] noncomputable def _root_.ec4519_4721_1_147 :
    Nat :=
  ec4519_4721_1_2 ec4519_4721_1_145

@[reducible] noncomputable def _root_.ec4519_4721_1_148 :
    Nat :=
  Nat.add ec4519_4721_1_112 ec4519_4721_1_105

@[reducible] noncomputable def _root_.ec4519_4721_1_149 :
    Nat :=
  ec4519_4721_1_4 ec4519_4721_1_148

@[reducible] noncomputable def _root_.ec4519_4721_1_150 :
    Nat :=
  Nat.add ec4519_4721_1_117 ec4519_4721_1_113

@[reducible] noncomputable def _root_.ec4519_4721_1_151 :
    Nat :=
  ec4519_4721_1_4 ec4519_4721_1_150

@[reducible] noncomputable def _root_.ec4519_4721_1_152 :
    Nat :=
  ec4519_4721_1_118 ec4519_4721_1_116

@[reducible] noncomputable def _root_.ec4519_4721_1_154 :
    Nat :=
  Nat.add ec4519_4721_1_86 ec4519_4721_1_132

@[reducible] noncomputable def _root_.ec4519_4721_1_155 :
    Nat :=
  ec4519_4721_1_7 ec4519_4721_1_154

@[reducible] noncomputable def _root_.ec4519_4721_1_156 :
    Nat :=
  Nat.add ec4519_4721_1_139 ec4519_4721_1_89

@[reducible] noncomputable def _root_.ec4519_4721_1_157 :
    Nat :=
  ec4519_4721_1_2 ec4519_4721_1_156

@[reducible] noncomputable def _root_.ec4519_4721_1_158 :
    Nat :=
  Nat.add ec4519_4721_1_115 ec4519_4721_1_133

@[reducible] noncomputable def _root_.ec4519_4721_1_159 :
    Nat :=
  ec4519_4721_1_7 ec4519_4721_1_158

@[reducible] noncomputable def _root_.ec4519_4721_1_160 :
    Nat :=
  Nat.add ec4519_4721_1_71 ec4519_4721_1_152

@[reducible] noncomputable def _root_.ec4519_4721_1_161 :
    Nat :=
  Nat.add ec4519_4721_1_120 ec4519_4721_1_128

@[reducible] noncomputable def _root_.ec4519_4721_1_162 :
    Nat :=
  ec4519_4721_1_7 ec4519_4721_1_160

@[reducible] noncomputable def _root_.ec4519_4721_1_163 :
    Nat :=
  Nat.add ec4519_4721_1_138 ec4519_4721_1_130

@[reducible] noncomputable def _root_.ec4519_4721_1_164 :
    Nat :=
  Nat.add ec4519_4721_1_137 ec4519_4721_1_134

@[reducible] noncomputable def _root_.ec4519_4721_1_165 :
    Nat :=
  Nat.add ec4519_4721_1_162 ec4519_4721_1_76

@[reducible] noncomputable def _root_.ec4519_4721_1_166 :
    Nat :=
  Nat.add ec4519_4721_1_151 ec4519_4721_1_124

@[reducible] noncomputable def _root_.ec4519_4721_1_167 :
    Nat :=
  Nat.add ec4519_4721_1_144 ec4519_4721_1_149

@[reducible] noncomputable def _root_.ec4519_4721_1_168 :
    Nat :=
  Nat.add ec4519_4721_1_157 ec4519_4721_1_129

@[reducible] noncomputable def _root_.ec4519_4721_1_169 :
    Nat :=
  Nat.add ec4519_4721_1_143 ec4519_4721_1_161

@[reducible] noncomputable def _root_.ec4519_4721_1_170 :
    Nat :=
  Nat.add ec4519_4721_1_159 ec4519_4721_1_155

@[reducible] noncomputable def _root_.ec4519_4721_1_171 :
    Nat :=
  Nat.add ec4519_4721_1_122 ec4519_4721_1_167

@[reducible] noncomputable def _root_.ec4519_4721_1_172 :
    Nat :=
  Nat.add ec4519_4721_1_147 ec4519_4721_1_164

@[reducible] noncomputable def _root_.ec4519_4721_1_173 :
    Nat :=
  Nat.add ec4519_4721_1_146 ec4519_4721_1_166

@[reducible] noncomputable def _root_.ec4519_4721_1_174 :
    Nat :=
  Nat.add ec4519_4721_1_163 ec4519_4721_1_169

@[reducible] noncomputable def _root_.ec4519_4721_1_175 :
    Nat :=
  Nat.add ec4519_4721_1_165 ec4519_4721_1_171

@[reducible] noncomputable def _root_.ec4519_4721_1_176 :
    Nat :=
  Nat.add ec4519_4721_1_168 ec4519_4721_1_172

@[reducible] noncomputable def _root_.ec4519_4721_1_177 :
    Nat :=
  Nat.add ec4519_4721_1_170 ec4519_4721_1_173

@[reducible] noncomputable def _root_.ec4519_4721_1_178 :
    Nat :=
  Nat.add ec4519_4721_1_175 ec4519_4721_1_174

@[reducible] noncomputable def _root_.ec4519_4721_1_179 :
    Nat :=
  Nat.add ec4519_4721_1_176 ec4519_4721_1_177

section Projection

open Filter

variable {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} {P : Momentum}

@[reducible] noncomputable def _root_.ec4519_5863_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25165836) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2856321024) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22020108) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17825820) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec4519_5863_1_0

@[reducible] noncomputable def _root_.ec4519_5863_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec4519_5863_1_15

@[reducible] noncomputable def _root_.ec4519_5863_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25165836) ec4519_5863_1_3

@[reducible] noncomputable def _root_.ec4519_5863_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4519_5863_1_1

@[reducible] noncomputable def _root_.ec4519_5863_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17825820) ec4519_5863_1_8

@[reducible] noncomputable def _root_.ec4519_5863_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2856321024) ec4519_5863_1_4

@[reducible] noncomputable def _root_.ec4519_5863_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec4519_5863_1_13

@[reducible] noncomputable def _root_.ec4519_5863_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec4519_5863_1_9

@[reducible] noncomputable def _root_.ec4519_5863_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22020108) ec4519_5863_1_6

@[reducible] noncomputable def _root_.ec4519_5863_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec4519_5863_1_14

@[reducible] noncomputable def _root_.ec4519_5863_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_5863_1_30

@[reducible] noncomputable def _root_.ec4519_5863_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_5863_1_25

@[reducible] noncomputable def _root_.ec4519_5863_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_5863_1_30

@[reducible] noncomputable def _root_.ec4519_5863_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_5863_1_25

@[reducible] noncomputable def _root_.ec4519_5863_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec4519_5863_1_29

@[reducible] noncomputable def _root_.ec4519_5863_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec4519_5863_1_21

@[reducible] noncomputable def _root_.ec4519_5863_1_45 :
    Nat :=
  ec4519_5863_1_37 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22020108) ec4519_5863_1_31

@[reducible] noncomputable def _root_.ec4519_5863_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25165836) ec4519_5863_1_24

@[reducible] noncomputable def _root_.ec4519_5863_1_48 :
    Nat :=
  ec4519_5863_1_38 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_49 :
    Nat :=
  ec4519_5863_1_41 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_50 :
    Nat :=
  ec4519_5863_1_33 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec4519_5863_1_32

@[reducible] noncomputable def _root_.ec4519_5863_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17825820) ec4519_5863_1_26

@[reducible] noncomputable def _root_.ec4519_5863_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec4519_5863_1_20

@[reducible] noncomputable def _root_.ec4519_5863_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2856321024) ec4519_5863_1_27

@[reducible] noncomputable def _root_.ec4519_5863_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_5863_1_53

@[reducible] noncomputable def _root_.ec4519_5863_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_5863_1_51

@[reducible] noncomputable def _root_.ec4519_5863_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_5863_1_46

@[reducible] noncomputable def _root_.ec4519_5863_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_5863_1_47

@[reducible] noncomputable def _root_.ec4519_5863_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_5863_1_51

@[reducible] noncomputable def _root_.ec4519_5863_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_5863_1_44

@[reducible] noncomputable def _root_.ec4519_5863_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_5863_1_52

@[reducible] noncomputable def _root_.ec4519_5863_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_5863_1_47

@[reducible] noncomputable def _root_.ec4519_5863_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_5863_1_53

@[reducible] noncomputable def _root_.ec4519_5863_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_5863_1_46

@[reducible] noncomputable def _root_.ec4519_5863_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_5863_1_52

@[reducible] noncomputable def _root_.ec4519_5863_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_5863_1_44

@[reducible] noncomputable def _root_.ec4519_5863_1_72 :
    Nat :=
  ec4519_5863_1_69 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_73 :
    Nat :=
  ec4519_5863_1_33 ec4519_5863_1_9

@[reducible] noncomputable def _root_.ec4519_5863_1_74 :
    Nat :=
  Nat.mul (nat_lit 100) ec4519_5863_1_48

@[reducible] noncomputable def _root_.ec4519_5863_1_75 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_5863_1_45

@[reducible] noncomputable def _root_.ec4519_5863_1_76 :
    Nat :=
  ec4519_5863_1_55 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_77 :
    Nat :=
  ec4519_5863_1_63 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_78 :
    Nat :=
  ec4519_5863_1_59 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_79 :
    Nat :=
  ec4519_5863_1_68 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_80 :
    Nat :=
  ec4519_5863_1_41 ec4519_5863_1_1

@[reducible] noncomputable def _root_.ec4519_5863_1_81 :
    Nat :=
  ec4519_5863_1_71 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec4519_5863_1_43

@[reducible] noncomputable def _root_.ec4519_5863_1_83 :
    Nat :=
  ec4519_5863_1_57 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_84 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_5863_1_50

@[reducible] noncomputable def _root_.ec4519_5863_1_85 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_5863_1_49

@[reducible] noncomputable def _root_.ec4519_5863_1_86 :
    Nat :=
  ec4519_5863_1_64 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_87 :
    Nat :=
  ec4519_5863_1_70 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_88 :
    Nat :=
  ec4519_5863_1_67 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2856321024) ec4519_5863_1_54

@[reducible] noncomputable def _root_.ec4519_5863_1_90 :
    Nat :=
  ec4519_5863_1_60 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_91 :
    Nat :=
  ec4519_5863_1_66 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_5863_1_89

@[reducible] noncomputable def _root_.ec4519_5863_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_5863_1_82

@[reducible] noncomputable def _root_.ec4519_5863_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_5863_1_89

@[reducible] noncomputable def _root_.ec4519_5863_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_5863_1_82

@[reducible] noncomputable def _root_.ec4519_5863_1_96 :
    Nat :=
  ec4519_5863_1_57 ec4519_5863_1_14

@[reducible] noncomputable def _root_.ec4519_5863_1_97 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec4519_5863_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def _root_.ec4519_5863_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec4519_5863_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def _root_.ec4519_5863_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec4519_5863_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def _root_.ec4519_5863_1_100 :
    Nat :=
  ec4519_5863_1_63 ec4519_5863_1_14

@[reducible] noncomputable def _root_.ec4519_5863_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) (nat_lit 1) ec4519_5863_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

@[reducible] noncomputable def _root_.ec4519_5863_1_102 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) (nat_lit 1) ec4519_5863_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3912))

@[reducible] noncomputable def _root_.ec4519_5863_1_103 :
    Nat :=
  ec4519_5863_1_70 ec4519_5863_1_8

@[reducible] noncomputable def _root_.ec4519_5863_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22020108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22020108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22020108) (nat_lit 1) ec4519_5863_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22020108))

@[reducible] noncomputable def _root_.ec4519_5863_1_105 :
    Nat :=
  Nat.mul (nat_lit 297) ec4519_5863_1_77

@[reducible] noncomputable def _root_.ec4519_5863_1_106 :
    Nat :=
  ec4519_5863_1_55 ec4519_5863_1_0

@[reducible] noncomputable def _root_.ec4519_5863_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17825820) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17825820) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17825820) (nat_lit 1) ec4519_5863_1_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17825820))

@[reducible] noncomputable def _root_.ec4519_5863_1_108 :
    Nat :=
  ec4519_5863_1_94 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_109 :
    Nat :=
  ec4519_5863_1_95 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_110 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4519_5863_1_91

@[reducible] noncomputable def _root_.ec4519_5863_1_111 :
    Nat :=
  ec4519_5863_1_71 ec4519_5863_1_15

@[reducible] noncomputable def _root_.ec4519_5863_1_112 :
    Nat :=
  Nat.mul (nat_lit 4194307) ec4519_5863_1_78

@[reducible] noncomputable def _root_.ec4519_5863_1_113 :
    Nat :=
  ec4519_5863_1_69 ec4519_5863_1_6

@[reducible] noncomputable def _root_.ec4519_5863_1_114 :
    Nat :=
  ec4519_5863_1_64 ec4519_5863_1_15

@[reducible] noncomputable def _root_.ec4519_5863_1_115 :
    Nat :=
  Nat.mul (nat_lit 3) ec4519_5863_1_79

@[reducible] noncomputable def _root_.ec4519_5863_1_116 :
    Nat :=
  ec4519_5863_1_60 ec4519_5863_1_3

@[reducible] noncomputable def _root_.ec4519_5863_1_117 :
    Nat :=
  ec4519_5863_1_66 ec4519_5863_1_8

@[reducible] noncomputable def _root_.ec4519_5863_1_118 :
    Nat :=
  ec4519_5863_1_92 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_119 :
    Nat :=
  ec4519_5863_1_59 ec4519_5863_1_6

@[reducible] noncomputable def _root_.ec4519_5863_1_120 :
    Nat :=
  Nat.mul (nat_lit 3) ec4519_5863_1_91

@[reducible] noncomputable def _root_.ec4519_5863_1_121 :
    Nat :=
  ec4519_5863_1_67 ec4519_5863_1_3

@[reducible] noncomputable def _root_.ec4519_5863_1_122 :
    Nat :=
  ec4519_5863_1_93 (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_123 :
    Nat :=
  ec4519_5863_1_68 ec4519_5863_1_0

@[reducible] noncomputable def _root_.ec4519_5863_1_124 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec4519_5863_1_84

@[reducible] noncomputable def _root_.ec4519_5863_1_125 :
    Nat :=
  ec4519_5863_1_10 ec4519_5863_1_85

@[reducible] noncomputable def _root_.ec4519_5863_1_126 :
    Nat :=
  Nat.mul (nat_lit 4194307) ec4519_5863_1_116

@[reducible] noncomputable def _root_.ec4519_5863_1_127 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_5863_1_103

@[reducible] noncomputable def _root_.ec4519_5863_1_128 :
    Nat :=
  ec4519_5863_1_59 ec4519_5863_1_31

@[reducible] noncomputable def _root_.ec4519_5863_1_129 :
    Nat :=
  ec4519_5863_1_92 ec4519_5863_1_4

@[reducible] noncomputable def _root_.ec4519_5863_1_130 :
    Nat :=
  ec4519_5863_1_68 ec4519_5863_1_20

@[reducible] noncomputable def _root_.ec4519_5863_1_131 :
    Nat :=
  ec4519_5863_1_66 ec4519_5863_1_26

@[reducible] noncomputable def _root_.ec4519_5863_1_132 :
    Nat :=
  Nat.mul (nat_lit 262144) ec4519_5863_1_113

@[reducible] noncomputable def _root_.ec4519_5863_1_133 :
    Nat :=
  ec4519_5863_1_64 ec4519_5863_1_21

@[reducible] noncomputable def _root_.ec4519_5863_1_134 :
    Nat :=
  ec4519_5863_1_63 ec4519_5863_1_32

@[reducible] noncomputable def _root_.ec4519_5863_1_135 :
    Nat :=
  ec4519_5863_1_95 ec4519_5863_1_13

@[reducible] noncomputable def _root_.ec4519_5863_1_136 :
    Nat :=
  ec4519_5863_1_70 ec4519_5863_1_26

@[reducible] noncomputable def _root_.ec4519_5863_1_137 :
    Nat :=
  ec4519_5863_1_69 ec4519_5863_1_31

@[reducible] noncomputable def _root_.ec4519_5863_1_138 :
    Nat :=
  ec4519_5863_1_94 ec4519_5863_1_4

@[reducible] noncomputable def _root_.ec4519_5863_1_139 :
    Nat :=
  ec4519_5863_1_60 ec4519_5863_1_24

@[reducible] noncomputable def _root_.ec4519_5863_1_140 :
    Nat :=
  Nat.mul (nat_lit 297) ec4519_5863_1_122

@[reducible] noncomputable def _root_.ec4519_5863_1_141 :
    Nat :=
  ec4519_5863_1_67 ec4519_5863_1_24

@[reducible] noncomputable def _root_.ec4519_5863_1_142 :
    Nat :=
  ec4519_5863_1_93 ec4519_5863_1_13

@[reducible] noncomputable def _root_.ec4519_5863_1_143 :
    Nat :=
  Nat.mul (nat_lit 594) ec4519_5863_1_111

@[reducible] noncomputable def _root_.ec4519_5863_1_144 :
    Nat :=
  ec4519_5863_1_55 ec4519_5863_1_20

@[reducible] noncomputable def _root_.ec4519_5863_1_145 :
    Nat :=
  ec4519_5863_1_71 ec4519_5863_1_21

@[reducible] noncomputable def _root_.ec4519_5863_1_146 :
    Nat :=
  ec4519_5863_1_57 ec4519_5863_1_32

@[reducible] noncomputable def _root_.ec4519_5863_1_147 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4519_5863_1_108

@[reducible] noncomputable def _root_.ec4519_5863_1_148 :
    Nat :=
  Nat.mul (nat_lit 425) ec4519_5863_1_138

@[reducible] noncomputable def _root_.ec4519_5863_1_149 :
    Nat :=
  ec4519_5863_1_92 ec4519_5863_1_27

@[reducible] noncomputable def _root_.ec4519_5863_1_150 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_5863_1_137

@[reducible] noncomputable def _root_.ec4519_5863_1_151 :
    Nat :=
  Nat.mul (nat_lit 4194307) ec4519_5863_1_129

@[reducible] noncomputable def _root_.ec4519_5863_1_152 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4519_5863_1_136

@[reducible] noncomputable def _root_.ec4519_5863_1_153 :
    Nat :=
  ec4519_5863_1_95 ec4519_5863_1_29

@[reducible] noncomputable def _root_.ec4519_5863_1_154 :
    Nat :=
  ec4519_5863_1_93 ec4519_5863_1_29

@[reducible] noncomputable def _root_.ec4519_5863_1_155 :
    Nat :=
  ec4519_5863_1_94 ec4519_5863_1_27

@[reducible] noncomputable def _root_.ec4519_5863_1_156 :
    Nat :=
  Nat.add (nat_lit 0) ec4519_5863_1_129

@[reducible] noncomputable def _root_.ec4519_5863_1_157 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4519_5863_1_141

@[reducible] noncomputable def _root_.ec4519_5863_1_158 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_5863_1_134

@[reducible] noncomputable def _root_.ec4519_5863_1_159 :
    Nat :=
  Nat.mul (nat_lit 128) ec4519_5863_1_146

@[reducible] noncomputable def _root_.ec4519_5863_1_160 :
    Nat :=
  Nat.mul (nat_lit 4) ec4519_5863_1_144

@[reducible] noncomputable def _root_.ec4519_5863_1_161 :
    Nat :=
  Nat.mul (nat_lit 256) ec4519_5863_1_133

@[reducible] noncomputable def _root_.ec4519_5863_1_162 :
    Nat :=
  ec4519_5863_1_94 ec4519_5863_1_54

@[reducible] noncomputable def _root_.ec4519_5863_1_163 :
    Nat :=
  ec4519_5863_1_93 ec4519_5863_1_43

@[reducible] noncomputable def _root_.ec4519_5863_1_164 :
    Nat :=
  ec4519_5863_1_92 ec4519_5863_1_54

@[reducible] noncomputable def _root_.ec4519_5863_1_165 :
    Nat :=
  Nat.mul (nat_lit 64) ec4519_5863_1_149

@[reducible] noncomputable def _root_.ec4519_5863_1_166 :
    Nat :=
  ec4519_5863_1_95 ec4519_5863_1_43

@[reducible] noncomputable def _root_.ec4519_5863_1_167 :
    Nat :=
  Nat.mul (nat_lit 2) ec4519_5863_1_154

@[reducible] noncomputable def _root_.ec4519_5863_1_168 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 244318015)) ec4519_5863_1_156

@[reducible] noncomputable def _root_.ec4519_5863_1_172 :
    Nat :=
  Nat.add ec4519_5863_1_74 ec4519_5863_1_73

@[reducible] noncomputable def _root_.ec4519_5863_1_173 :
    Nat :=
  Nat.mul (nat_lit 64) ec4519_5863_1_166

@[reducible] noncomputable def _root_.ec4519_5863_1_174 :
    Nat :=
  Nat.add ec4519_5863_1_75 ec4519_5863_1_80

@[reducible] noncomputable def _root_.ec4519_5863_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec4519_5863_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec4519_5863_1_13 ec4519_5863_1_18 ec4519_5863_1_101

@[reducible] noncomputable def _root_.ec4519_5863_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec4519_5863_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) ec4519_5863_1_14 ec4519_5863_1_17 ec4519_5863_1_102

@[reducible] noncomputable def _root_.ec4519_5863_1_178 :
    Nat :=
  Nat.add ec4519_5863_1_81 ec4519_5863_1_114

@[reducible] noncomputable def _root_.ec4519_5863_1_181 :
    Nat :=
  Nat.add ec4519_5863_1_117 ec4519_5863_1_110

@[reducible] noncomputable def _root_.ec4519_5863_1_182 :
    Nat :=
  Nat.add ec4519_5863_1_88 ec4519_5863_1_139

@[reducible] noncomputable def _root_.ec4519_5863_1_183 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec4519_5863_1_178

@[reducible] noncomputable def _root_.ec4519_5863_1_184 :
    Nat :=
  Nat.add ec4519_5863_1_132 ec4519_5863_1_112

@[reducible] noncomputable def _root_.ec4519_5863_1_185 :
    Nat :=
  Nat.add ec4519_5863_1_106 ec4519_5863_1_130

@[reducible] noncomputable def _root_.ec4519_5863_1_186 :
    Nat :=
  Nat.add ec4519_5863_1_127 ec4519_5863_1_120

@[reducible] noncomputable def _root_.ec4519_5863_1_187 :
    Nat :=
  ec4519_5863_1_12 ec4519_5863_1_182

@[reducible] noncomputable def _root_.ec4519_5863_1_188 :
    Nat :=
  Nat.add ec4519_5863_1_150 ec4519_5863_1_119

@[reducible] noncomputable def _root_.ec4519_5863_1_189 :
    Nat :=
  Nat.add ec4519_5863_1_158 ec4519_5863_1_96

@[reducible] noncomputable def _root_.ec4519_5863_1_190 :
    Nat :=
  Nat.add ec4519_5863_1_122 ec4519_5863_1_153

@[reducible] noncomputable def _root_.ec4519_5863_1_191 :
    Nat :=
  Nat.add ec4519_5863_1_105 ec4519_5863_1_159

@[reducible] noncomputable def _root_.ec4519_5863_1_192 :
    Nat :=
  Nat.add ec4519_5863_1_160 ec4519_5863_1_115

@[reducible] noncomputable def _root_.ec4519_5863_1_193 :
    Nat :=
  ec4519_5863_1_5 ec4519_5863_1_185

@[reducible] noncomputable def _root_.ec4519_5863_1_195 :
    Nat :=
  Nat.add ec4519_5863_1_147 ec4519_5863_1_151

@[reducible] noncomputable def _root_.ec4519_5863_1_196 :
    Nat :=
  Nat.add ec4519_5863_1_143 ec4519_5863_1_161

@[reducible] noncomputable def _root_.ec4519_5863_1_197 :
    Nat :=
  Nat.add ec4519_5863_1_157 ec4519_5863_1_126

@[reducible] noncomputable def _root_.ec4519_5863_1_198 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262143)) ec4519_5863_1_188

@[reducible] noncomputable def _root_.ec4519_5863_1_199 :
    Nat :=
  ec4519_5863_1_7 ec4519_5863_1_190

@[reducible] noncomputable def _root_.ec4519_5863_1_200 :
    Nat :=
  ec4519_5863_1_7 ec4519_5863_1_189

@[reducible] noncomputable def _root_.ec4519_5863_1_201 :
    Nat :=
  ec4519_5863_1_10 ec4519_5863_1_191

@[reducible] noncomputable def _root_.ec4519_5863_1_202 :
    Nat :=
  Nat.add ec4519_5863_1_138 ec4519_5863_1_164

@[reducible] noncomputable def _root_.ec4519_5863_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) ec4519_5863_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) ec4519_5863_1_32 ec4519_5863_1_16 ec4519_5863_1_177

@[reducible] noncomputable def _root_.ec4519_5863_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec4519_5863_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec4519_5863_1_29 ec4519_5863_1_19 ec4519_5863_1_176

@[reducible] noncomputable def _root_.ec4519_5863_1_205 :
    Nat :=
  ec4519_5863_1_11 ec4519_5863_1_195

@[reducible] noncomputable def _root_.ec4519_5863_1_206 :
    Nat :=
  Nat.add ec4519_5863_1_148 ec4519_5863_1_165

@[reducible] noncomputable def _root_.ec4519_5863_1_207 :
    Nat :=
  Nat.add ec4519_5863_1_162 ec4519_5863_1_155

@[reducible] noncomputable def _root_.ec4519_5863_1_208 :
    Nat :=
  Nat.add ec4519_5863_1_140 ec4519_5863_1_173

@[reducible] noncomputable def _root_.ec4519_5863_1_209 :
    Nat :=
  ec4519_5863_1_2 ec4519_5863_1_202

@[reducible] noncomputable def _root_.ec4519_5863_1_210 :
    Nat :=
  Nat.add ec4519_5863_1_167 ec4519_5863_1_163

@[reducible] noncomputable def _root_.ec4519_5863_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec4519_5863_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec4519_5863_1_1 ec4519_5863_1_169 ec4519_5863_1_97

@[reducible] noncomputable def _root_.ec4519_5863_1_212 :
    Nat :=
  ec4519_5863_1_12 ec4519_5863_1_206

@[reducible] noncomputable def _root_.ec4519_5863_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec4519_5863_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec4519_5863_1_15 ec4519_5863_1_179 ec4519_5863_1_99

@[reducible] noncomputable def _root_.ec4519_5863_1_214 :
    Nat :=
  Nat.add ec4519_5863_1_152 ec4519_5863_1_181

@[reducible] noncomputable def _root_.ec4519_5863_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3912) ec4519_5863_1_51 ec4519_5863_1_203

@[reducible] noncomputable def _root_.ec4519_5863_1_224 :
    Nat :=
  ec4519_5863_1_5 ec4519_5863_1_214

@[reducible] noncomputable def _root_.ec4519_5863_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4519_5863_1_25 ec4519_5863_1_211

@[reducible] noncomputable def _root_.ec4519_5863_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec4519_5863_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec4519_5863_1_43 ec4519_5863_1_17 ec4519_5863_1_204

@[reducible] noncomputable def _root_.ec4519_5863_1_229 :
    Nat :=
  Nat.add ec4519_5863_1_207 ec4519_5863_1_118

@[reducible] noncomputable def _root_.ec4519_5863_1_232 :
    Nat :=
  ec4519_5863_1_2 ec4519_5863_1_229

@[reducible] noncomputable def _root_.ec4519_5863_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec4519_5863_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec4519_5863_1_21 ec4519_5863_1_16 ec4519_5863_1_213

@[reducible] noncomputable def _root_.ec4519_5863_1_234 :
    Nat :=
  Nat.add ec4519_5863_1_210 ec4519_5863_1_135

@[reducible] noncomputable def _root_.ec4519_5863_1_236 :
    Nat :=
  ec4519_5863_1_11 ec4519_5863_1_234

@[reducible] noncomputable def _root_.ec4519_5863_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec4519_5863_1_82 ec4519_5863_1_228

@[reducible] noncomputable def _root_.ec4519_5863_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec4519_5863_1_44 ec4519_5863_1_233

@[reducible] noncomputable def _root_.ec4519_5863_1_256 :
    Nat :=
  Nat.add ec4519_5863_1_168 ec4519_5863_1_232

@[reducible] noncomputable def _root_.ec4519_5863_1_257 :
    Nat :=
  Nat.add ec4519_5863_1_209 ec4519_5863_1_212

@[reducible] noncomputable def _root_.ec4519_5863_1_258 :
    Nat :=
  Nat.add ec4519_5863_1_208 ec4519_5863_1_236

@[reducible] noncomputable def _root_.ec4519_5863_1_259 :
    Nat :=
  Nat.add ec4519_5863_1_205 ec4519_5863_1_256

end Projection

end Extract

open Extract

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Localize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

@[reducible] noncomputable def ec57982_3315_1_43 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)

@[reducible] noncomputable def ec57982_3315_1_44 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_43 Iy a

@[reducible] noncomputable def ec57982_3315_1_46 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real :=
  fun (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ ec57982_3315_1_43 Iy (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.hi Ix)

@[reducible] noncomputable def ec57982_3315_1_50 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_44 Iy a)

@[reducible] noncomputable def ec57982_3315_1_54 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real :=
  fun (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_46 Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_85 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_27 (ec57982_3315_1_58 M) (ec57982_3315_1_44 Iy a)

@[reducible] noncomputable def ec57982_3315_1_88 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_85 M Iy a)

@[reducible] noncomputable def ec57982_3315_1_130 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real :=
  fun (q : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ ec57982_3315_1_27 (ec57982_3315_1_100 q) (ec57982_3315_1_46 Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_133 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real :=
  fun (q : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_130 q Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_147 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_5) :=
  fun (q : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_5 (ec57982_3315_1_133 q Ix Iy) ec57982_3315_1_35

@[reducible] noncomputable def ec57982_3315_1_155 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_13) :=
  fun (q : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_13 (ec57982_3315_1_77 q) (ec57982_3315_1_147 q Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_169 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_34) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_34 (ec57982_3315_1_65 M) (ec57982_3315_1_155 q Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_175 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_38) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_38 (ec57982_3315_1_112 q) (ec57982_3315_1_169 q M Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_177 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_47) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_47 (ec57982_3315_1_54 Ix Iy) (ec57982_3315_1_175 q M Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_180 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_53) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_53 ec57982_3315_1_67 (ec57982_3315_1_177 q M Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_184 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_55) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_55 ec57982_3315_1_10 (ec57982_3315_1_180 q M Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_186 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_57) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_57 ec57982_3315_1_11 (ec57982_3315_1_184 q M Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_187 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_63) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_63 ec57982_3315_1_7 (ec57982_3315_1_186 q M Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_189 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_68) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_68 (ec57982_3315_1_88 M Iy a) (ec57982_3315_1_187 q M Ix Iy)

@[reducible] noncomputable def ec57982_3315_1_190 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_69) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_69 (ec57982_3315_1_66 M) (ec57982_3315_1_189 q M Ix Iy a)

@[reducible] noncomputable def ec57982_3315_1_192 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_70) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_70 (ec57982_3315_1_50 Iy a) (ec57982_3315_1_190 q M Ix Iy a)

@[reducible] noncomputable def ec57982_3315_1_193 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_75) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_75 (ec57982_3315_1_83 q) (ec57982_3315_1_192 q M Ix Iy a)

@[reducible] noncomputable def ec57982_3315_1_196 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_79) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_79 (ec57982_3315_1_22 M) (ec57982_3315_1_193 q M Ix Iy a)

@[reducible] noncomputable def ec57982_3315_1_197 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_82) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_82 (ec57982_3315_1_0 M) (ec57982_3315_1_196 q M Ix Iy a)

@[reducible] noncomputable def ec57982_3315_1_199 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_84) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_84 (ec57982_3315_1_76 q) (ec57982_3315_1_197 q M Ix Iy a)

@[reducible] noncomputable def ec57982_3315_1_200 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_86) :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec57982_3315_1_86 (ec57982_3315_1_6 q) (ec57982_3315_1_199 q M Ix Iy a)

@[reducible] noncomputable def ec57982_3315_1_205 :
    Real → Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q M : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec57982_3315_1_87 (ec57982_3315_1_200 q M Ix Iy a)

@[reducible] noncomputable def ec57982_3315_1_339 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_44 Iy a

@[reducible] noncomputable def ec57982_3315_1_341 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real → Real :=
  fun (M : Real) (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) (a : Real) ↦ ec57982_3315_1_85 M Iy a

@[reducible] noncomputable def ec57982_3315_1_342 :
    Real → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real :=
  fun (q : Real) (Ix Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ ec57982_3315_1_130 q Ix Iy

@[reducible] noncomputable def ec57982_3632_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_3 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_18 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_27 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)

@[reducible] noncomputable def ec57982_3632_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec57982_3632_1_12

@[reducible] noncomputable def ec57982_3632_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec57982_3632_1_8

@[reducible] noncomputable def ec57982_3632_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec57982_3632_1_5

@[reducible] noncomputable def ec57982_3632_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec57982_3632_1_13

@[reducible] noncomputable def ec57982_3632_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_15

@[reducible] noncomputable def ec57982_3632_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_0

@[reducible] noncomputable def ec57982_3632_1_37 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec57982_3632_1_5 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec57982_3632_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec57982_3632_1_5

@[reducible] noncomputable def ec57982_3632_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec57982_3632_1_20

@[reducible] noncomputable def ec57982_3632_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_3632_1_19

@[reducible] noncomputable def ec57982_3632_1_43 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_3632_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_3632_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec57982_3632_1_19

@[reducible] noncomputable def ec57982_3632_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_2

@[reducible] noncomputable def ec57982_3632_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec57982_3632_1_6

@[reducible] noncomputable def ec57982_3632_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_30

@[reducible] noncomputable def ec57982_3632_1_51 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ ec57982_3632_1_23 (OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector.lo Iy)

@[reducible] noncomputable def ec57982_3632_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_40

@[reducible] noncomputable def ec57982_3632_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_40

@[reducible] noncomputable def ec57982_3632_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_30

@[reducible] noncomputable def ec57982_3632_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_32

@[reducible] noncomputable def ec57982_3632_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_38

@[reducible] noncomputable def ec57982_3632_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_45

@[reducible] noncomputable def ec57982_3632_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_32

@[reducible] noncomputable def ec57982_3632_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_45

@[reducible] noncomputable def ec57982_3632_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_38

@[reducible] noncomputable def ec57982_3632_1_63 :
    Nat :=
  ec57982_3632_1_55 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_65 :
    Nat :=
  ec57982_3632_1_56 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_35

@[reducible] noncomputable def ec57982_3632_1_72 :
    Nat :=
  ec57982_3632_1_58 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_75 :
    Nat :=
  ec57982_3632_1_61 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_76 :
    Nat :=
  ec57982_3632_1_52 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_77 :
    Nat :=
  ec57982_3632_1_59 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec57982_3632_1_33

@[reducible] noncomputable def ec57982_3632_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_3632_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3632_1_40

@[reducible] noncomputable def ec57982_3632_1_80 :
    Nat :=
  ec57982_3632_1_60 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_82 :
    Nat :=
  ec57982_3632_1_50 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec57982_3632_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec57982_3632_1_32

@[reducible] noncomputable def ec57982_3632_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec57982_3632_1_29

@[reducible] noncomputable def ec57982_3632_1_88 :
    Nat :=
  ec57982_3632_1_53 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_36

@[reducible] noncomputable def ec57982_3632_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_44

@[reducible] noncomputable def ec57982_3632_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_85

@[reducible] noncomputable def ec57982_3632_1_93 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector → Real :=
  fun (Iy : OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_51 Iy)

@[reducible] noncomputable def ec57982_3632_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_78

@[reducible] noncomputable def ec57982_3632_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_78

@[reducible] noncomputable def ec57982_3632_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_85

@[reducible] noncomputable def ec57982_3632_1_97 :
    Nat :=
  ec57982_3632_1_94 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_98 :
    Nat :=
  ec57982_3632_1_52 ec57982_3632_1_19

@[reducible] noncomputable def ec57982_3632_1_99 :
    Nat :=
  ec57982_3632_1_61 ec57982_3632_1_20

@[reducible] noncomputable def ec57982_3632_1_100 :
    Nat :=
  ec57982_3632_1_55 ec57982_3632_1_5

@[reducible] noncomputable def ec57982_3632_1_101 :
    Nat :=
  Nat.add ec57982_3632_1_77 (nat_lit 0)

@[reducible] noncomputable def ec57982_3632_1_102 :
    Nat :=
  Nat.mul (nat_lit 594) ec57982_3632_1_80

@[reducible] noncomputable def ec57982_3632_1_103 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3632_1_88

@[reducible] noncomputable def ec57982_3632_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec57982_3632_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec57982_3632_1_105 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_3632_1_88

@[reducible] noncomputable def ec57982_3632_1_106 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_3632_1_76

@[reducible] noncomputable def ec57982_3632_1_107 :
    Nat :=
  ec57982_3632_1_96 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_108 :
    Nat :=
  ec57982_3632_1_54 ec57982_3632_1_8

@[reducible] noncomputable def ec57982_3632_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec57982_3632_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec57982_3632_1_110 :
    Nat :=
  ec57982_3632_1_53 ec57982_3632_1_19

@[reducible] noncomputable def ec57982_3632_1_111 :
    Nat :=
  ec57982_3632_1_50 ec57982_3632_1_8

@[reducible] noncomputable def ec57982_3632_1_112 :
    Nat :=
  ec57982_3632_1_95 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_113 :
    Nat :=
  ec57982_3632_1_58 ec57982_3632_1_6

@[reducible] noncomputable def ec57982_3632_1_114 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3632_1_72

@[reducible] noncomputable def ec57982_3632_1_115 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3632_1_75

@[reducible] noncomputable def ec57982_3632_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_90

@[reducible] noncomputable def ec57982_3632_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_66

@[reducible] noncomputable def ec57982_3632_1_118 :
    Nat :=
  Nat.mul (nat_lit 1000) ec57982_3632_1_65

@[reducible] noncomputable def ec57982_3632_1_119 :
    Nat :=
  ec57982_3632_1_59 ec57982_3632_1_5

@[reducible] noncomputable def ec57982_3632_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_89

@[reducible] noncomputable def ec57982_3632_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec57982_3632_1_116

@[reducible] noncomputable def ec57982_3632_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231888) (nat_lit 1) ec57982_3632_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 231888))

@[reducible] noncomputable def ec57982_3632_1_124 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_3632_1_112

@[reducible] noncomputable def ec57982_3632_1_126 :
    Nat :=
  ec57982_3632_1_91 ec57982_3632_1_12

@[reducible] noncomputable def ec57982_3632_1_127 :
    Nat :=
  ec57982_3632_1_96 ec57982_3632_1_12

@[reducible] noncomputable def ec57982_3632_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_120

@[reducible] noncomputable def ec57982_3632_1_129 :
    Nat :=
  Nat.mul (nat_lit 3) ec57982_3632_1_108

@[reducible] noncomputable def ec57982_3632_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_117

@[reducible] noncomputable def ec57982_3632_1_131 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3632_1_110

@[reducible] noncomputable def ec57982_3632_1_132 :
    Nat :=
  ec57982_3632_1_95 ec57982_3632_1_13

@[reducible] noncomputable def ec57982_3632_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) (nat_lit 1) ec57982_3632_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32304))

@[reducible] noncomputable def ec57982_3632_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) ec57982_3632_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec57982_3632_1_135 :
    Nat :=
  Nat.mul (nat_lit 256) ec57982_3632_1_113

@[reducible] noncomputable def ec57982_3632_1_136 :
    Nat :=
  ec57982_3632_1_94 ec57982_3632_1_13

@[reducible] noncomputable def ec57982_3632_1_137 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3632_1_111

@[reducible] noncomputable def ec57982_3632_1_140 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec57982_3632_1_115

@[reducible] noncomputable def ec57982_3632_1_141 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec57982_3632_1_114

@[reducible] noncomputable def ec57982_3632_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_122

@[reducible] noncomputable def ec57982_3632_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_122

@[reducible] noncomputable def ec57982_3632_1_144 :
    Nat :=
  ec57982_3632_1_11 ec57982_3632_1_103

@[reducible] noncomputable def ec57982_3632_1_151 :
    Nat :=
  ec57982_3632_1_96 ec57982_3632_1_29

@[reducible] noncomputable def ec57982_3632_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_128

@[reducible] noncomputable def ec57982_3632_1_153 :
    Nat :=
  ec57982_3632_1_143 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_130

@[reducible] noncomputable def ec57982_3632_1_155 :
    Nat :=
  ec57982_3632_1_91 ec57982_3632_1_29

@[reducible] noncomputable def ec57982_3632_1_156 :
    Nat :=
  ec57982_3632_1_142 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_157 :
    Nat :=
  ec57982_3632_1_95 ec57982_3632_1_33

@[reducible] noncomputable def ec57982_3632_1_158 :
    Nat :=
  Nat.mul (nat_lit 3) ec57982_3632_1_126

@[reducible] noncomputable def ec57982_3632_1_159 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3632_1_127

@[reducible] noncomputable def ec57982_3632_1_160 :
    Nat :=
  ec57982_3632_1_94 ec57982_3632_1_33

@[reducible] noncomputable def ec57982_3632_1_161 :
    Nat :=
  ec57982_3632_1_7 ec57982_3632_1_137

@[reducible] noncomputable def ec57982_3632_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_152

@[reducible] noncomputable def ec57982_3632_1_163 :
    Nat :=
  ec57982_3632_1_142 ec57982_3632_1_2

@[reducible] noncomputable def ec57982_3632_1_164 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_3632_1_156

@[reducible] noncomputable def ec57982_3632_1_165 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3632_1_151

@[reducible] noncomputable def ec57982_3632_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_154

@[reducible] noncomputable def ec57982_3632_1_167 :
    Nat :=
  ec57982_3632_1_7 ec57982_3632_1_159

@[reducible] noncomputable def ec57982_3632_1_168 :
    Nat :=
  ec57982_3632_1_142 ec57982_3632_1_44

@[reducible] noncomputable def ec57982_3632_1_169 :
    Nat :=
  ec57982_3632_1_143 ec57982_3632_1_44

@[reducible] noncomputable def ec57982_3632_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_162

@[reducible] noncomputable def ec57982_3632_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_166

@[reducible] noncomputable def ec57982_3632_1_172 :
    Nat :=
  Nat.add ec57982_3632_1_63 ec57982_3632_1_100

@[reducible] noncomputable def ec57982_3632_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec57982_3632_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec57982_3632_1_8 ec57982_3632_1_28 ec57982_3632_1_109

@[reducible] noncomputable def ec57982_3632_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec57982_3632_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec57982_3632_1_12 ec57982_3632_1_26 ec57982_3632_1_104

@[reducible] noncomputable def ec57982_3632_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_170

@[reducible] noncomputable def ec57982_3632_1_178 :
    Nat :=
  Nat.add ec57982_3632_1_98 ec57982_3632_1_105

@[reducible] noncomputable def ec57982_3632_1_179 :
    Nat :=
  Nat.add ec57982_3632_1_118 ec57982_3632_1_99

@[reducible] noncomputable def ec57982_3632_1_180 :
    Nat :=
  Nat.add ec57982_3632_1_106 ec57982_3632_1_110

@[reducible] noncomputable def ec57982_3632_1_181 :
    Nat :=
  ec57982_3632_1_143 ec57982_3632_1_90

@[reducible] noncomputable def ec57982_3632_1_182 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3632_1_169

@[reducible] noncomputable def ec57982_3632_1_183 :
    Nat :=
  ec57982_3632_1_142 ec57982_3632_1_90

@[reducible] noncomputable def ec57982_3632_1_184 :
    Nat :=
  Nat.add ec57982_3632_1_129 ec57982_3632_1_82

@[reducible] noncomputable def ec57982_3632_1_186 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_3632_1_168

@[reducible] noncomputable def ec57982_3632_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_171

@[reducible] noncomputable def ec57982_3632_1_193 :
    Nat :=
  Nat.add ec57982_3632_1_97 ec57982_3632_1_132

@[reducible] noncomputable def ec57982_3632_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_177

@[reducible] noncomputable def ec57982_3632_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_188

@[reducible] noncomputable def ec57982_3632_1_201 :
    Nat :=
  Nat.add ec57982_3632_1_102 ec57982_3632_1_135

@[reducible] noncomputable def ec57982_3632_1_202 :
    Nat :=
  ec57982_3632_1_142 ec57982_3632_1_116

@[reducible] noncomputable def ec57982_3632_1_203 :
    Nat :=
  ec57982_3632_1_143 ec57982_3632_1_116

@[reducible] noncomputable def ec57982_3632_1_206 :
    Nat :=
  ec57982_3632_1_11 ec57982_3632_1_182

@[reducible] noncomputable def ec57982_3632_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_197

@[reducible] noncomputable def ec57982_3632_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_196

@[reducible] noncomputable def ec57982_3632_1_211 :
    Nat :=
  Nat.add ec57982_3632_1_124 ec57982_3632_1_160

@[reducible] noncomputable def ec57982_3632_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_207

@[reducible] noncomputable def ec57982_3632_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_209

@[reducible] noncomputable def ec57982_3632_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec57982_3632_1_30 ec57982_3632_1_175

@[reducible] noncomputable def ec57982_3632_1_220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec57982_3632_1_199 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec57982_3632_1_221 :
    Nat :=
  Nat.add ec57982_3632_1_158 ec57982_3632_1_155

@[reducible] noncomputable def ec57982_3632_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_215

@[reducible] noncomputable def ec57982_3632_1_223 :
    Nat :=
  Nat.add ec57982_3632_1_101 ec57982_3632_1_172

@[reducible] noncomputable def ec57982_3632_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_214

@[reducible] noncomputable def ec57982_3632_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_224

@[reducible] noncomputable def ec57982_3632_1_226 :
    Nat :=
  Nat.add ec57982_3632_1_153 ec57982_3632_1_163

@[reducible] noncomputable def ec57982_3632_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_222

@[reducible] noncomputable def ec57982_3632_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec57982_3632_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec57982_3632_1_29 ec57982_3632_1_25 ec57982_3632_1_176

@[reducible] noncomputable def ec57982_3632_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_227

@[reducible] noncomputable def ec57982_3632_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_225

@[reducible] noncomputable def ec57982_3632_1_231 :
    Nat :=
  Nat.add ec57982_3632_1_144 ec57982_3632_1_180

@[reducible] noncomputable def ec57982_3632_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_230

@[reducible] noncomputable def ec57982_3632_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_229

@[reducible] noncomputable def ec57982_3632_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_233

@[reducible] noncomputable def ec57982_3632_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_234

@[reducible] noncomputable def ec57982_3632_1_237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec57982_3632_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec57982_3632_1_20 ec57982_3632_1_185 ec57982_3632_1_134

@[reducible] noncomputable def ec57982_3632_1_238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec57982_3632_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec57982_3632_1_6 ec57982_3632_1_28 ec57982_3632_1_220

@[reducible] noncomputable def ec57982_3632_1_239 :
    Nat :=
  Nat.add ec57982_3632_1_157 ec57982_3632_1_193

@[reducible] noncomputable def ec57982_3632_1_240 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_235

@[reducible] noncomputable def ec57982_3632_1_241 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_235

@[reducible] noncomputable def ec57982_3632_1_242 :
    Nat :=
  ec57982_3632_1_240 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32304) ec57982_3632_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32304) ec57982_3632_1_15 ec57982_3632_1_199 ec57982_3632_1_133

@[reducible] noncomputable def ec57982_3632_1_244 :
    Nat :=
  Nat.add ec57982_3632_1_164 ec57982_3632_1_203

@[reducible] noncomputable def ec57982_3632_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_236

@[reducible] noncomputable def ec57982_3632_1_246 :
    Nat :=
  Nat.add ec57982_3632_1_221 ec57982_3632_1_107

@[reducible] noncomputable def ec57982_3632_1_247 :
    Nat :=
  ec57982_3632_1_241 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_248 :
    Nat :=
  ec57982_3632_1_11 ec57982_3632_1_239

@[reducible] noncomputable def ec57982_3632_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec57982_3632_1_85 ec57982_3632_1_228

@[reducible] noncomputable def ec57982_3632_1_254 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3632_1_247

@[reducible] noncomputable def ec57982_3632_1_256 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_15

@[reducible] noncomputable def ec57982_3632_1_257 :
    Nat :=
  Nat.add ec57982_3632_1_186 ec57982_3632_1_181

@[reducible] noncomputable def ec57982_3632_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_245

@[reducible] noncomputable def ec57982_3632_1_260 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_15

@[reducible] noncomputable def ec57982_3632_1_261 :
    Nat :=
  Nat.mul (nat_lit 594) ec57982_3632_1_256

@[reducible] noncomputable def ec57982_3632_1_262 :
    Nat :=
  Nat.mul (nat_lit 1) ec57982_3632_1_260

@[reducible] noncomputable def ec57982_3632_1_263 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_35

@[reducible] noncomputable def ec57982_3632_1_264 :
    Nat :=
  Nat.add ec57982_3632_1_183 ec57982_3632_1_203

@[reducible] noncomputable def ec57982_3632_1_265 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_35

@[reducible] noncomputable def ec57982_3632_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231888) ec57982_3632_1_258

@[reducible] noncomputable def ec57982_3632_1_269 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3632_1_266

@[reducible] noncomputable def ec57982_3632_1_270 :
    Nat :=
  ec57982_3632_1_4 ec57982_3632_1_254

@[reducible] noncomputable def ec57982_3632_1_272 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3632_1_266

@[reducible] noncomputable def ec57982_3632_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec57982_3632_1_38 ec57982_3632_1_237

@[reducible] noncomputable def ec57982_3632_1_280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec57982_3632_1_45 ec57982_3632_1_238

@[reducible] noncomputable def ec57982_3632_1_281 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_66

@[reducible] noncomputable def ec57982_3632_1_282 :
    Nat :=
  ec57982_3632_1_269 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_284 :
    Nat :=
  ec57982_3632_1_272 (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_285 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_66

@[reducible] noncomputable def ec57982_3632_1_289 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_117

@[reducible] noncomputable def ec57982_3632_1_292 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_117

@[reducible] noncomputable def ec57982_3632_1_293 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3632_1_282

@[reducible] noncomputable def ec57982_3632_1_294 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_0

@[reducible] noncomputable def ec57982_3632_1_295 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_0

@[reducible] noncomputable def ec57982_3632_1_298 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_36

@[reducible] noncomputable def ec57982_3632_1_301 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_36

@[reducible] noncomputable def ec57982_3632_1_302 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_130

@[reducible] noncomputable def ec57982_3632_1_303 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_130

@[reducible] noncomputable def ec57982_3632_1_306 :
    Nat :=
  ec57982_3632_1_1 ec57982_3632_1_293

@[reducible] noncomputable def ec57982_3632_1_308 :
    Nat :=
  Nat.mul (nat_lit 1) ec57982_3632_1_298

@[reducible] noncomputable def ec57982_3632_1_309 :
    Nat :=
  Nat.mul (nat_lit 594) ec57982_3632_1_301

@[reducible] noncomputable def ec57982_3632_1_310 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_154

@[reducible] noncomputable def ec57982_3632_1_311 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_89

@[reducible] noncomputable def ec57982_3632_1_313 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_154

@[reducible] noncomputable def ec57982_3632_1_314 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_89

@[reducible] noncomputable def ec57982_3632_1_316 :
    Nat :=
  Nat.mul (nat_lit 3) ec57982_3632_1_310

@[reducible] noncomputable def ec57982_3632_1_317 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_166

@[reducible] noncomputable def ec57982_3632_1_318 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_120

@[reducible] noncomputable def ec57982_3632_1_320 :
    Nat :=
  Nat.add ec57982_3632_1_202 ec57982_3632_1_226

@[reducible] noncomputable def ec57982_3632_1_321 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_166

@[reducible] noncomputable def ec57982_3632_1_322 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_120

@[reducible] noncomputable def ec57982_3632_1_323 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_128

@[reducible] noncomputable def ec57982_3632_1_324 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_171

@[reducible] noncomputable def ec57982_3632_1_325 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_128

@[reducible] noncomputable def ec57982_3632_1_326 :
    Nat :=
  Nat.add ec57982_3632_1_165 ec57982_3632_1_246

@[reducible] noncomputable def ec57982_3632_1_328 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_171

@[reducible] noncomputable def ec57982_3632_1_329 :
    Nat :=
  ec57982_3632_1_11 ec57982_3632_1_320

@[reducible] noncomputable def ec57982_3632_1_330 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_188

@[reducible] noncomputable def ec57982_3632_1_332 :
    Nat :=
  Nat.mul (nat_lit 256) ec57982_3632_1_324

@[reducible] noncomputable def ec57982_3632_1_333 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_188

@[reducible] noncomputable def ec57982_3632_1_334 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_152

@[reducible] noncomputable def ec57982_3632_1_335 :
    Nat :=
  Nat.mul (nat_lit 3) ec57982_3632_1_328

@[reducible] noncomputable def ec57982_3632_1_336 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_152

@[reducible] noncomputable def ec57982_3632_1_337 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_162

@[reducible] noncomputable def ec57982_3632_1_338 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_162

@[reducible] noncomputable def ec57982_3632_1_339 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_197

@[reducible] noncomputable def ec57982_3632_1_341 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_197

@[reducible] noncomputable def ec57982_3632_1_342 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_207

@[reducible] noncomputable def ec57982_3632_1_343 :
    Nat :=
  Nat.mul (nat_lit 3) ec57982_3632_1_338

@[reducible] noncomputable def ec57982_3632_1_344 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_207

@[reducible] noncomputable def ec57982_3632_1_345 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_170

@[reducible] noncomputable def ec57982_3632_1_346 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_170

@[reducible] noncomputable def ec57982_3632_1_347 :
    Nat :=
  Nat.add ec57982_3632_1_206 ec57982_3632_1_244

@[reducible] noncomputable def ec57982_3632_1_348 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_214

@[reducible] noncomputable def ec57982_3632_1_349 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_214

@[reducible] noncomputable def ec57982_3632_1_350 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_177

@[reducible] noncomputable def ec57982_3632_1_351 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_177

@[reducible] noncomputable def ec57982_3632_1_353 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_196

@[reducible] noncomputable def ec57982_3632_1_354 :
    Nat :=
  Nat.mul (nat_lit 256) ec57982_3632_1_351

@[reducible] noncomputable def ec57982_3632_1_355 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_196

@[reducible] noncomputable def ec57982_3632_1_356 :
    Nat :=
  Nat.mul (nat_lit 3) ec57982_3632_1_350

@[reducible] noncomputable def ec57982_3632_1_357 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_224

@[reducible] noncomputable def ec57982_3632_1_358 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_224

@[reducible] noncomputable def ec57982_3632_1_361 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_209

@[reducible] noncomputable def ec57982_3632_1_362 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_225

@[reducible] noncomputable def ec57982_3632_1_363 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_209

@[reducible] noncomputable def ec57982_3632_1_364 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_225

@[reducible] noncomputable def ec57982_3632_1_366 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_230

@[reducible] noncomputable def ec57982_3632_1_367 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_215

@[reducible] noncomputable def ec57982_3632_1_368 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_215

@[reducible] noncomputable def ec57982_3632_1_369 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_230

@[reducible] noncomputable def ec57982_3632_1_374 :
    Nat :=
  ec57982_3632_1_241 ec57982_3632_1_233

@[reducible] noncomputable def ec57982_3632_1_375 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_222

@[reducible] noncomputable def ec57982_3632_1_378 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_222

@[reducible] noncomputable def ec57982_3632_1_380 :
    Nat :=
  ec57982_3632_1_240 ec57982_3632_1_233

@[reducible] noncomputable def ec57982_3632_1_382 :
    Nat :=
  Nat.mul (nat_lit 10) ec57982_3632_1_380

@[reducible] noncomputable def ec57982_3632_1_383 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_3632_1_374

@[reducible] noncomputable def ec57982_3632_1_384 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_227

@[reducible] noncomputable def ec57982_3632_1_385 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_227

@[reducible] noncomputable def ec57982_3632_1_387 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_229

@[reducible] noncomputable def ec57982_3632_1_388 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_229

@[reducible] noncomputable def ec57982_3632_1_391 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_234

@[reducible] noncomputable def ec57982_3632_1_392 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_234

@[reducible] noncomputable def ec57982_3632_1_394 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_236

@[reducible] noncomputable def ec57982_3632_1_395 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_236

@[reducible] noncomputable def ec57982_3632_1_396 :
    Nat :=
  Nat.add ec57982_3632_1_242 ec57982_3632_1_260

@[reducible] noncomputable def ec57982_3632_1_400 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_245

@[reducible] noncomputable def ec57982_3632_1_401 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_245

@[reducible] noncomputable def ec57982_3632_1_402 :
    Nat :=
  ec57982_3632_1_4 ec57982_3632_1_396

@[reducible] noncomputable def ec57982_3632_1_404 :
    Nat :=
  ec57982_3632_1_272 ec57982_3632_1_258

@[reducible] noncomputable def ec57982_3632_1_407 :
    Nat :=
  Nat.add ec57982_3632_1_264 ec57982_3632_1_257

@[reducible] noncomputable def ec57982_3632_1_408 :
    Nat :=
  ec57982_3632_1_269 ec57982_3632_1_258

@[reducible] noncomputable def ec57982_3632_1_409 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_3632_1_408

@[reducible] noncomputable def ec57982_3632_1_410 :
    Nat :=
  Nat.mul (nat_lit 10) ec57982_3632_1_404

@[reducible] noncomputable def ec57982_3632_1_411 :
    Nat :=
  Nat.add ec57982_3632_1_263 ec57982_3632_1_262

@[reducible] noncomputable def ec57982_3632_1_412 :
    Nat :=
  Nat.add ec57982_3632_1_256 ec57982_3632_1_313

@[reducible] noncomputable def ec57982_3632_1_414 :
    Nat :=
  Nat.add ec57982_3632_1_284 ec57982_3632_1_298

@[reducible] noncomputable def ec57982_3632_1_415 :
    Nat :=
  Nat.add ec57982_3632_1_303 ec57982_3632_1_285

@[reducible] noncomputable def ec57982_3632_1_416 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 799)) ec57982_3632_1_412

@[reducible] noncomputable def ec57982_3632_1_419 :
    Nat :=
  ec57982_3632_1_1 ec57982_3632_1_414

@[reducible] noncomputable def ec57982_3632_1_420 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_415

@[reducible] noncomputable def ec57982_3632_1_422 :
    Nat :=
  Nat.add ec57982_3632_1_261 ec57982_3632_1_332

@[reducible] noncomputable def ec57982_3632_1_426 :
    Nat :=
  Nat.add ec57982_3632_1_311 ec57982_3632_1_308

@[reducible] noncomputable def ec57982_3632_1_427 :
    Nat :=
  ec57982_3632_1_7 ec57982_3632_1_422

@[reducible] noncomputable def ec57982_3632_1_431 :
    Nat :=
  Nat.add ec57982_3632_1_316 ec57982_3632_1_321

@[reducible] noncomputable def ec57982_3632_1_433 :
    Nat :=
  Nat.add ec57982_3632_1_292 ec57982_3632_1_344

@[reducible] noncomputable def ec57982_3632_1_437 :
    Nat :=
  Nat.add ec57982_3632_1_301 ec57982_3632_1_337

@[reducible] noncomputable def ec57982_3632_1_444 :
    Nat :=
  Nat.add ec57982_3632_1_336 ec57982_3632_1_318

@[reducible] noncomputable def ec57982_3632_1_445 :
    Nat :=
  Nat.add ec57982_3632_1_335 ec57982_3632_1_317

@[reducible] noncomputable def ec57982_3632_1_446 :
    Nat :=
  ec57982_3632_1_21 ec57982_3632_1_433

@[reducible] noncomputable def ec57982_3632_1_447 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5631)) ec57982_3632_1_437

@[reducible] noncomputable def ec57982_3632_1_448 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_445

@[reducible] noncomputable def ec57982_3632_1_449 :
    Nat :=
  ec57982_3632_1_14 ec57982_3632_1_444

@[reducible] noncomputable def ec57982_3632_1_450 :
    Nat :=
  Nat.add ec57982_3632_1_281 ec57982_3632_1_374

@[reducible] noncomputable def ec57982_3632_1_451 :
    Nat :=
  Nat.add ec57982_3632_1_341 ec57982_3632_1_330

@[reducible] noncomputable def ec57982_3632_1_452 :
    Nat :=
  Nat.add ec57982_3632_1_309 ec57982_3632_1_354

@[reducible] noncomputable def ec57982_3632_1_453 :
    Nat :=
  Nat.add ec57982_3632_1_357 ec57982_3632_1_310

@[reducible] noncomputable def ec57982_3632_1_455 :
    Nat :=
  Nat.add ec57982_3632_1_329 ec57982_3632_1_347

@[reducible] noncomputable def ec57982_3632_1_456 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_450

@[reducible] noncomputable def ec57982_3632_1_457 :
    Nat :=
  ec57982_3632_1_21 ec57982_3632_1_451

@[reducible] noncomputable def ec57982_3632_1_458 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20)) ec57982_3632_1_452

@[reducible] noncomputable def ec57982_3632_1_461 :
    Nat :=
  Nat.add ec57982_3632_1_348 ec57982_3632_1_339

@[reducible] noncomputable def ec57982_3632_1_462 :
    Nat :=
  Nat.add ec57982_3632_1_388 ec57982_3632_1_294

@[reducible] noncomputable def ec57982_3632_1_463 :
    Nat :=
  Nat.add ec57982_3632_1_343 ec57982_3632_1_345

@[reducible] noncomputable def ec57982_3632_1_464 :
    Nat :=
  Nat.add ec57982_3632_1_356 ec57982_3632_1_346

@[reducible] noncomputable def ec57982_3632_1_465 :
    Nat :=
  Nat.add ec57982_3632_1_333 ec57982_3632_1_366

@[reducible] noncomputable def ec57982_3632_1_468 :
    Nat :=
  Nat.add ec57982_3632_1_325 ec57982_3632_1_384

@[reducible] noncomputable def ec57982_3632_1_469 :
    Nat :=
  ec57982_3632_1_21 ec57982_3632_1_465

@[reducible] noncomputable def ec57982_3632_1_470 :
    Nat :=
  ec57982_3632_1_14 ec57982_3632_1_464

@[reducible] noncomputable def ec57982_3632_1_473 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_468

@[reducible] noncomputable def ec57982_3632_1_474 :
    Nat :=
  Nat.add ec57982_3632_1_363 ec57982_3632_1_353

@[reducible] noncomputable def ec57982_3632_1_475 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_474

@[reducible] noncomputable def ec57982_3632_1_476 :
    Nat :=
  Nat.add ec57982_3632_1_322 ec57982_3632_1_408

@[reducible] noncomputable def ec57982_3632_1_477 :
    Nat :=
  Nat.add ec57982_3632_1_392 ec57982_3632_1_338

@[reducible] noncomputable def ec57982_3632_1_478 :
    Nat :=
  Nat.add ec57982_3632_1_349 ec57982_3632_1_383

@[reducible] noncomputable def ec57982_3632_1_479 :
    Nat :=
  Nat.add ec57982_3632_1_362 ec57982_3632_1_369

@[reducible] noncomputable def ec57982_3632_1_480 :
    Nat :=
  Nat.add ec57982_3632_1_361 ec57982_3632_1_378

@[reducible] noncomputable def ec57982_3632_1_481 :
    Nat :=
  ec57982_3632_1_21 ec57982_3632_1_478

@[reducible] noncomputable def ec57982_3632_1_482 :
    Nat :=
  ec57982_3632_1_14 ec57982_3632_1_476

@[reducible] noncomputable def ec57982_3632_1_483 :
    Nat :=
  Nat.add ec57982_3632_1_382 ec57982_3632_1_364

@[reducible] noncomputable def ec57982_3632_1_484 :
    Nat :=
  Nat.add ec57982_3632_1_375 ec57982_3632_1_367

@[reducible] noncomputable def ec57982_3632_1_485 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_484

@[reducible] noncomputable def ec57982_3632_1_486 :
    Nat :=
  ec57982_3632_1_21 ec57982_3632_1_483

@[reducible] noncomputable def ec57982_3632_1_487 :
    Nat :=
  Nat.add ec57982_3632_1_342 ec57982_3632_1_411

@[reducible] noncomputable def ec57982_3632_1_489 :
    Nat :=
  Nat.add ec57982_3632_1_355 ec57982_3632_1_408

@[reducible] noncomputable def ec57982_3632_1_491 :
    Nat :=
  ec57982_3632_1_21 ec57982_3632_1_487

@[reducible] noncomputable def ec57982_3632_1_492 :
    Nat :=
  Nat.add ec57982_3632_1_368 ec57982_3632_1_400

@[reducible] noncomputable def ec57982_3632_1_493 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_489

@[reducible] noncomputable def ec57982_3632_1_494 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_492

@[reducible] noncomputable def ec57982_3632_1_495 :
    Nat :=
  Nat.add ec57982_3632_1_431 ec57982_3632_1_302

@[reducible] noncomputable def ec57982_3632_1_496 :
    Nat :=
  Nat.add ec57982_3632_1_446 ec57982_3632_1_270

@[reducible] noncomputable def ec57982_3632_1_499 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_495

@[reducible] noncomputable def ec57982_3632_1_500 :
    Nat :=
  Nat.add ec57982_3632_1_394 ec57982_3632_1_401

@[reducible] noncomputable def ec57982_3632_1_502 :
    Nat :=
  Nat.add ec57982_3632_1_387 ec57982_3632_1_409

@[reducible] noncomputable def ec57982_3632_1_503 :
    Nat :=
  Nat.add ec57982_3632_1_453 ec57982_3632_1_289

@[reducible] noncomputable def ec57982_3632_1_504 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_502

@[reducible] noncomputable def ec57982_3632_1_505 :
    Nat :=
  Nat.add ec57982_3632_1_410 ec57982_3632_1_395

@[reducible] noncomputable def ec57982_3632_1_506 :
    Nat :=
  Nat.add ec57982_3632_1_265 ec57982_3632_1_461

@[reducible] noncomputable def ec57982_3632_1_507 :
    Nat :=
  ec57982_3632_1_21 ec57982_3632_1_503

@[reducible] noncomputable def ec57982_3632_1_508 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_505

@[reducible] noncomputable def ec57982_3632_1_509 :
    Nat :=
  ec57982_3632_1_21 ec57982_3632_1_506

@[reducible] noncomputable def ec57982_3632_1_510 :
    Nat :=
  Nat.add ec57982_3632_1_314 ec57982_3632_1_462

@[reducible] noncomputable def ec57982_3632_1_512 :
    Nat :=
  Nat.add ec57982_3632_1_385 ec57982_3632_1_426

@[reducible] noncomputable def ec57982_3632_1_513 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_510

@[reducible] noncomputable def ec57982_3632_1_514 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_512

@[reducible] noncomputable def ec57982_3632_1_515 :
    Nat :=
  Nat.add ec57982_3632_1_463 ec57982_3632_1_334

@[reducible] noncomputable def ec57982_3632_1_516 :
    Nat :=
  Nat.add ec57982_3632_1_473 ec57982_3632_1_306

@[reducible] noncomputable def ec57982_3632_1_523 :
    Nat :=
  ec57982_3632_1_14 ec57982_3632_1_515

@[reducible] noncomputable def ec57982_3632_1_524 :
    Nat :=
  Nat.add ec57982_3632_1_295 ec57982_3632_1_480

@[reducible] noncomputable def ec57982_3632_1_525 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_524

@[reducible] noncomputable def ec57982_3632_1_527 :
    Nat :=
  Nat.add ec57982_3632_1_477 ec57982_3632_1_323

@[reducible] noncomputable def ec57982_3632_1_530 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_527

@[reducible] noncomputable def ec57982_3632_1_531 :
    Nat :=
  Nat.add ec57982_3632_1_402 ec57982_3632_1_457

@[reducible] noncomputable def ec57982_3632_1_532 :
    Nat :=
  Nat.add ec57982_3632_1_479 ec57982_3632_1_358

@[reducible] noncomputable def ec57982_3632_1_533 :
    Nat :=
  ec57982_3632_1_21 ec57982_3632_1_532

@[reducible] noncomputable def ec57982_3632_1_534 :
    Nat :=
  Nat.add ec57982_3632_1_416 ec57982_3632_1_448

@[reducible] noncomputable def ec57982_3632_1_539 :
    Nat :=
  Nat.add ec57982_3632_1_427 ec57982_3632_1_456

@[reducible] noncomputable def ec57982_3632_1_547 :
    Nat :=
  Nat.add ec57982_3632_1_500 ec57982_3632_1_391

@[reducible] noncomputable def ec57982_3632_1_548 :
    Nat :=
  ec57982_3632_1_17 ec57982_3632_1_547

@[reducible] noncomputable def ec57982_3632_1_549 :
    Nat :=
  Nat.add ec57982_3632_1_470 ec57982_3632_1_458

@[reducible] noncomputable def ec57982_3632_1_550 :
    Nat :=
  Nat.add ec57982_3632_1_420 ec57982_3632_1_499

@[reducible] noncomputable def ec57982_3632_1_555 :
    Nat :=
  Nat.add ec57982_3632_1_475 ec57982_3632_1_485

@[reducible] noncomputable def ec57982_3632_1_556 :
    Nat :=
  Nat.add ec57982_3632_1_481 ec57982_3632_1_486

@[reducible] noncomputable def ec57982_3632_1_559 :
    Nat :=
  Nat.add ec57982_3632_1_523 ec57982_3632_1_447

@[reducible] noncomputable def ec57982_3632_1_569 :
    Nat :=
  Nat.add ec57982_3632_1_491 ec57982_3632_1_509

@[reducible] noncomputable def ec57982_3632_1_570 :
    Nat :=
  Nat.add ec57982_3632_1_493 ec57982_3632_1_513

@[reducible] noncomputable def ec57982_3632_1_572 :
    Nat :=
  Nat.add ec57982_3632_1_504 ec57982_3632_1_508

@[reducible] noncomputable def ec57982_3632_1_576 :
    Nat :=
  Nat.add ec57982_3632_1_496 ec57982_3632_1_531

@[reducible] noncomputable def ec57982_3632_1_577 :
    Nat :=
  Nat.add ec57982_3632_1_514 ec57982_3632_1_525

@[reducible] noncomputable def ec57982_3632_1_578 :
    Nat :=
  Nat.add ec57982_3632_1_533 ec57982_3632_1_507

@[reducible] noncomputable def ec57982_3632_1_580 :
    Nat :=
  Nat.add ec57982_3632_1_419 ec57982_3632_1_555

@[reducible] noncomputable def ec57982_3632_1_582 :
    Nat :=
  Nat.add ec57982_3632_1_449 ec57982_3632_1_559

@[reducible] noncomputable def ec57982_3632_1_585 :
    Nat :=
  Nat.add ec57982_3632_1_534 ec57982_3632_1_539

@[reducible] noncomputable def ec57982_3632_1_586 :
    Nat :=
  Nat.add ec57982_3632_1_548 ec57982_3632_1_530

@[reducible] noncomputable def ec57982_3632_1_588 :
    Nat :=
  Nat.add ec57982_3632_1_482 ec57982_3632_1_570

@[reducible] noncomputable def ec57982_3632_1_602 :
    Nat :=
  Nat.add ec57982_3632_1_469 ec57982_3632_1_578

@[reducible] noncomputable def ec57982_3632_1_605 :
    Nat :=
  Nat.add ec57982_3632_1_556 ec57982_3632_1_550

@[reducible] noncomputable def ec57982_3632_1_606 :
    Nat :=
  Nat.add ec57982_3632_1_516 ec57982_3632_1_580

@[reducible] noncomputable def ec57982_3632_1_608 :
    Nat :=
  Nat.add ec57982_3632_1_494 ec57982_3632_1_586

@[reducible] noncomputable def ec57982_3632_1_613 :
    Nat :=
  Nat.add ec57982_3632_1_549 ec57982_3632_1_588

@[reducible] noncomputable def ec57982_3632_1_614 :
    Nat :=
  Nat.add ec57982_3632_1_572 ec57982_3632_1_582

@[reducible] noncomputable def ec57982_3632_1_618 :
    Nat :=
  Nat.add ec57982_3632_1_569 ec57982_3632_1_602

@[reducible] noncomputable def ec57982_3632_1_623 :
    Nat :=
  Nat.add ec57982_3632_1_576 ec57982_3632_1_605

@[reducible] noncomputable def ec57982_3632_1_626 :
    Nat :=
  Nat.add ec57982_3632_1_577 ec57982_3632_1_608

@[reducible] noncomputable def ec57982_3632_1_665 :
    Nat :=
  Nat.add ec57982_3632_1_585 ec57982_3632_1_618

@[reducible] noncomputable def ec57982_3632_1_668 :
    Nat :=
  Nat.add ec57982_3632_1_606 ec57982_3632_1_614

@[reducible] noncomputable def ec57982_3632_1_678 :
    Nat :=
  Nat.add ec57982_3632_1_613 ec57982_3632_1_626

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

@[reducible] noncomputable def ec57982_10032_1_424 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec57982_10032_1_288 (nat_lit 3)

@[reducible] noncomputable def ec57982_10032_1_683 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec57982_10032_1_424 (ec57982_10032_1_57 i)

theorem ec57982_10032_1_808 :
    @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec57982_10032_1_288 (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec57982_10032_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false ec57982_10032_1_288 (nat_lit 3) Nat ec57982_10032_1_55 (fun (x : Nat) ↦ x) ec57982_10032_1_87

@[reducible] noncomputable def ec57982_10032_1_863 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_788 (nat_lit 3)

@[reducible] noncomputable def ec57982_10032_1_938 :
    Nat → Real → Prop :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec57982_10032_1_859 C) (nat_lit 3)

@[reducible] noncomputable def ec57982_10032_1_1001 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec57982_10032_1_863 (ec57982_10032_1_57 i)

@[reducible] noncomputable def ec57982_10032_1_1062 :
    Nat → Nat → Prop :=
  fun (C i : Nat) ↦ ec57982_10032_1_938 C (ec57982_10032_1_57 i)

@[reducible] noncomputable def ec57982_10032_1_1086 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec57982_10032_1_1012 (nat_lit 3)

@[reducible] noncomputable def ec57982_10032_1_1090 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 3)

theorem ec57982_10032_1_1134 :
    @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_788 (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec57982_10032_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true ec57982_10032_1_788 (nat_lit 3) Nat ec57982_10032_1_55 (fun (x : Nat) ↦ x) ec57982_10032_1_87

@[reducible] noncomputable def ec57982_10032_1_1174 :
    Real → Real → Prop :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec57982_10032_1_1109 threshold) (nat_lit 3)

@[reducible] noncomputable def ec57982_10032_1_1194 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec57982_10032_1_1086 (ec57982_10032_1_57 i)

@[reducible] noncomputable def ec57982_10032_1_1195 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec57982_10032_1_1090 (ec57982_10032_1_57 i)

theorem ec57982_10032_1_1196 :
    ∀ (C : Nat), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec57982_10032_1_859 C) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec57982_10032_1_55 :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec57982_10032_1_859 C) (nat_lit 3) Nat ec57982_10032_1_55 (fun (x : Nat) ↦ x) ec57982_10032_1_87

@[reducible] noncomputable def ec57982_10032_1_1247 :
    Real → Nat → Prop :=
  fun (threshold : Real) (i : Nat) ↦ ec57982_10032_1_1174 threshold (ec57982_10032_1_57 i)

theorem ec57982_10032_1_1264 :
    @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec57982_10032_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true ec57982_10032_1_1012 (nat_lit 3) Nat ec57982_10032_1_55 (fun (x : Nat) ↦ x) ec57982_10032_1_87

theorem ec57982_10032_1_1266 :
    @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec57982_10032_1_1012 (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec57982_10032_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false ec57982_10032_1_1012 (nat_lit 3) Nat ec57982_10032_1_55 (fun (x : Nat) ↦ x) ec57982_10032_1_87

theorem ec57982_10032_1_1308 :
    ∀ (threshold : Real), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec57982_10032_1_1109 threshold) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec57982_10032_1_55 :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec57982_10032_1_1109 threshold) (nat_lit 3) Nat ec57982_10032_1_55 (fun (x : Nat) ↦ x) ec57982_10032_1_87

@[reducible] noncomputable def ec57982_10032_1_1613 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  ec57982_10032_1_83 ec57982_10032_1_1195 ec57982_10032_1_1264

@[reducible] noncomputable def ec57982_10032_1_1635 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  ec57982_10032_1_84 ec57982_10032_1_1613

@[reducible] noncomputable def ec57982_10032_1_1761 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  ec57982_10032_1_84 ec57982_10032_1_1562 ec57982_10032_1_1562

@[reducible] noncomputable def ec57982_10032_1_1868 :
    Nat → Real → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  fun (C : Nat) (threshold : Real) ↦ ec57982_10032_1_412 (ec57982_10032_1_84 (ec57982_10032_1_84 (ec57982_10032_1_84 (ec57982_10032_1_84 (ec57982_10032_1_84 (ec57982_10032_1_84 (ec57982_10032_1_83 ec57982_10032_1_1001 ec57982_10032_1_1134) (ec57982_10032_1_83 ec57982_10032_1_683 ec57982_10032_1_808)) (ec57982_10032_1_1635 (ec57982_10032_1_83 (ec57982_10032_1_1247 threshold) (ec57982_10032_1_1308 threshold)))) (ec57982_10032_1_84 (ec57982_10032_1_1635 (ec57982_10032_1_83 ec57982_10032_1_1194 ec57982_10032_1_1266)) (ec57982_10032_1_84 (ec57982_10032_1_83 (ec57982_10032_1_1062 C) (ec57982_10032_1_1196 C)) ec57982_10032_1_1613))) ec57982_10032_1_1562) ec57982_10032_1_1761) (ec57982_10032_1_84 ec57982_10032_1_1761 ec57982_10032_1_1761))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

/-! ## Production of localized seeds -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

@[reducible] noncomputable def ec95076_2965_1_22 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_18

@[reducible] noncomputable def ec95076_2965_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_2965_1_11

@[reducible] noncomputable def ec95076_2965_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_17

@[reducible] noncomputable def ec95076_2965_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_17

@[reducible] noncomputable def ec95076_2965_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_18

@[reducible] noncomputable def ec95076_2965_1_29 :
    Nat :=
  ec95076_2965_1_25 (nat_lit 1)

@[reducible] noncomputable def ec95076_2965_1_30 :
    Nat :=
  ec95076_2965_1_26 (nat_lit 1)

@[reducible] noncomputable def ec95076_2965_1_31 :
    Nat :=
  ec95076_2965_1_22 (nat_lit 1)

@[reducible] noncomputable def ec95076_2965_1_32 :
    Nat :=
  ec95076_2965_1_22 ec95076_2965_1_2

@[reducible] noncomputable def ec95076_2965_1_34 :
    Nat :=
  Nat.mul (nat_lit 2) ec95076_2965_1_31

@[reducible] noncomputable def ec95076_2965_1_35 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_2965_1_29

@[reducible] noncomputable def ec95076_2965_1_36 :
    Nat :=
  Nat.mul (nat_lit 10000) ec95076_2965_1_30

@[reducible] noncomputable def ec95076_2965_1_37 :
    Nat :=
  ec95076_2965_1_25 ec95076_2965_1_6

@[reducible] noncomputable def ec95076_2965_1_38 :
    Nat :=
  ec95076_2965_1_27 ec95076_2965_1_2

@[reducible] noncomputable def ec95076_2965_1_42 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_2965_1_32

@[reducible] noncomputable def ec95076_2965_1_43 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec95076_2965_1_35

@[reducible] noncomputable def ec95076_2965_1_50 :
    Nat :=
  Nat.add ec95076_2965_1_38 ec95076_2965_1_34

@[reducible] noncomputable def ec95076_2965_1_53 :
    Nat :=
  Nat.add ec95076_2965_1_36 ec95076_2965_1_37

@[reducible] noncomputable def ec95076_2965_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70

@[reducible] noncomputable def ec95076_2965_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_70

@[reducible] noncomputable def ec95076_2965_1_74 :
    Nat :=
  ec95076_2965_1_72 (nat_lit 1)

@[reducible] noncomputable def ec95076_2965_1_75 :
    Nat :=
  ec95076_2965_1_73 (nat_lit 1)

@[reducible] noncomputable def ec95076_2965_1_76 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_1

@[reducible] noncomputable def ec95076_2965_1_77 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_1

@[reducible] noncomputable def ec95076_2965_1_78 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_2965_1_74

@[reducible] noncomputable def ec95076_2965_1_79 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_14

@[reducible] noncomputable def ec95076_2965_1_80 :
    Nat :=
  Nat.mul (nat_lit 594) ec95076_2965_1_77

@[reducible] noncomputable def ec95076_2965_1_81 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_14

@[reducible] noncomputable def ec95076_2965_1_83 :
    Nat :=
  ec95076_2965_1_5 ec95076_2965_1_78

@[reducible] noncomputable def ec95076_2965_1_84 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_28

@[reducible] noncomputable def ec95076_2965_1_85 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_28

@[reducible] noncomputable def ec95076_2965_1_88 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_33

@[reducible] noncomputable def ec95076_2965_1_89 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_33

@[reducible] noncomputable def ec95076_2965_1_90 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_41

@[reducible] noncomputable def ec95076_2965_1_91 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_41

@[reducible] noncomputable def ec95076_2965_1_92 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_45

@[reducible] noncomputable def ec95076_2965_1_93 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_45

@[reducible] noncomputable def ec95076_2965_1_94 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_48

@[reducible] noncomputable def ec95076_2965_1_95 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_48

@[reducible] noncomputable def ec95076_2965_1_96 :
    Nat :=
  Nat.mul (nat_lit 3) ec95076_2965_1_93

@[reducible] noncomputable def ec95076_2965_1_97 :
    Nat :=
  Nat.mul (nat_lit 15) ec95076_2965_1_92

@[reducible] noncomputable def ec95076_2965_1_98 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_49

@[reducible] noncomputable def ec95076_2965_1_99 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_49

@[reducible] noncomputable def ec95076_2965_1_100 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_51

@[reducible] noncomputable def ec95076_2965_1_101 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_51

@[reducible] noncomputable def ec95076_2965_1_103 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_57

@[reducible] noncomputable def ec95076_2965_1_104 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_57

@[reducible] noncomputable def ec95076_2965_1_107 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_64

@[reducible] noncomputable def ec95076_2965_1_108 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_64

@[reducible] noncomputable def ec95076_2965_1_110 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_67

@[reducible] noncomputable def ec95076_2965_1_111 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_2965_1_108

@[reducible] noncomputable def ec95076_2965_1_112 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_67

@[reducible] noncomputable def ec95076_2965_1_114 :
    Nat :=
  ec95076_2965_1_73 ec95076_2965_1_69

@[reducible] noncomputable def ec95076_2965_1_115 :
    Nat :=
  ec95076_2965_1_72 ec95076_2965_1_69

@[reducible] noncomputable def ec95076_2965_1_117 :
    Nat :=
  Nat.mul (nat_lit 256) ec95076_2965_1_115

@[reducible] noncomputable def ec95076_2965_1_120 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_2965_1_114

@[reducible] noncomputable def ec95076_2965_1_122 :
    Nat :=
  Nat.add ec95076_2965_1_75 ec95076_2965_1_76

@[reducible] noncomputable def ec95076_2965_1_123 :
    Nat :=
  ec95076_2965_1_5 ec95076_2965_1_122

@[reducible] noncomputable def ec95076_2965_1_125 :
    Nat :=
  Nat.add ec95076_2965_1_79 ec95076_2965_1_85

@[reducible] noncomputable def ec95076_2965_1_127 :
    Nat :=
  ec95076_2965_1_8 ec95076_2965_1_125

@[reducible] noncomputable def ec95076_2965_1_128 :
    Nat :=
  Nat.add ec95076_2965_1_91 ec95076_2965_1_88

@[reducible] noncomputable def ec95076_2965_1_129 :
    Nat :=
  Nat.add ec95076_2965_1_98 ec95076_2965_1_81

@[reducible] noncomputable def ec95076_2965_1_130 :
    Nat :=
  Nat.add ec95076_2965_1_97 ec95076_2965_1_84

@[reducible] noncomputable def ec95076_2965_1_131 :
    Nat :=
  ec95076_2965_1_8 ec95076_2965_1_128

@[reducible] noncomputable def ec95076_2965_1_133 :
    Nat :=
  ec95076_2965_1_8 ec95076_2965_1_130

@[reducible] noncomputable def ec95076_2965_1_134 :
    Nat :=
  ec95076_2965_1_8 ec95076_2965_1_129

@[reducible] noncomputable def ec95076_2965_1_135 :
    Nat :=
  Nat.add ec95076_2965_1_77 ec95076_2965_1_107

@[reducible] noncomputable def ec95076_2965_1_136 :
    Nat :=
  Nat.add ec95076_2965_1_90 ec95076_2965_1_96

@[reducible] noncomputable def ec95076_2965_1_137 :
    Nat :=
  Nat.add ec95076_2965_1_94 ec95076_2965_1_93

@[reducible] noncomputable def ec95076_2965_1_138 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 751)) ec95076_2965_1_135

@[reducible] noncomputable def ec95076_2965_1_139 :
    Nat :=
  ec95076_2965_1_8 ec95076_2965_1_136

@[reducible] noncomputable def ec95076_2965_1_140 :
    Nat :=
  Nat.add ec95076_2965_1_89 ec95076_2965_1_103

@[reducible] noncomputable def ec95076_2965_1_141 :
    Nat :=
  ec95076_2965_1_3 ec95076_2965_1_137

@[reducible] noncomputable def ec95076_2965_1_146 :
    Nat :=
  Nat.add ec95076_2965_1_80 ec95076_2965_1_117

@[reducible] noncomputable def ec95076_2965_1_147 :
    Nat :=
  Nat.add ec95076_2965_1_101 ec95076_2965_1_95

@[reducible] noncomputable def ec95076_2965_1_148 :
    Nat :=
  ec95076_2965_1_3 ec95076_2965_1_147

@[reducible] noncomputable def ec95076_2965_1_149 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec95076_2965_1_146

@[reducible] noncomputable def ec95076_2965_1_151 :
    Nat :=
  Nat.add ec95076_2965_1_107 ec95076_2965_1_104

@[reducible] noncomputable def ec95076_2965_1_152 :
    Nat :=
  Nat.add ec95076_2965_1_83 ec95076_2965_1_123

@[reducible] noncomputable def ec95076_2965_1_153 :
    Nat :=
  ec95076_2965_1_8 ec95076_2965_1_151

@[reducible] noncomputable def ec95076_2965_1_154 :
    Nat :=
  Nat.add ec95076_2965_1_111 ec95076_2965_1_110

@[reducible] noncomputable def ec95076_2965_1_155 :
    Nat :=
  Nat.add ec95076_2965_1_120 ec95076_2965_1_112

@[reducible] noncomputable def ec95076_2965_1_156 :
    Nat :=
  ec95076_2965_1_3 ec95076_2965_1_155

@[reducible] noncomputable def ec95076_2965_1_158 :
    Nat :=
  Nat.add ec95076_2965_1_140 ec95076_2965_1_99

@[reducible] noncomputable def ec95076_2965_1_159 :
    Nat :=
  ec95076_2965_1_8 ec95076_2965_1_158

@[reducible] noncomputable def ec95076_2965_1_160 :
    Nat :=
  Nat.add ec95076_2965_1_127 ec95076_2965_1_131

@[reducible] noncomputable def ec95076_2965_1_161 :
    Nat :=
  Nat.add ec95076_2965_1_154 ec95076_2965_1_100

@[reducible] noncomputable def ec95076_2965_1_162 :
    Nat :=
  ec95076_2965_1_3 ec95076_2965_1_161

@[reducible] noncomputable def ec95076_2965_1_165 :
    Nat :=
  Nat.add ec95076_2965_1_133 ec95076_2965_1_139

@[reducible] noncomputable def ec95076_2965_1_167 :
    Nat :=
  Nat.add ec95076_2965_1_134 ec95076_2965_1_152

@[reducible] noncomputable def ec95076_2965_1_168 :
    Nat :=
  Nat.add ec95076_2965_1_153 ec95076_2965_1_138

@[reducible] noncomputable def ec95076_2965_1_169 :
    Nat :=
  Nat.add ec95076_2965_1_156 ec95076_2965_1_149

@[reducible] noncomputable def ec95076_2965_1_170 :
    Nat :=
  Nat.add ec95076_2965_1_141 ec95076_2965_1_159

@[reducible] noncomputable def ec95076_2965_1_172 :
    Nat :=
  Nat.add ec95076_2965_1_148 ec95076_2965_1_162

@[reducible] noncomputable def ec95076_2965_1_175 :
    Nat :=
  Nat.add ec95076_2965_1_160 ec95076_2965_1_165

@[reducible] noncomputable def ec95076_2965_1_180 :
    Nat :=
  Nat.add ec95076_2965_1_169 ec95076_2965_1_170

@[reducible] noncomputable def ec95076_2965_1_181 :
    Nat :=
  Nat.add ec95076_2965_1_172 ec95076_2965_1_168

@[reducible] noncomputable def ec95076_2965_1_198 :
    Nat :=
  Nat.add ec95076_2965_1_167 ec95076_2965_1_175

@[reducible] noncomputable def ec95076_2965_1_199 :
    Nat :=
  Nat.add ec95076_2965_1_181 ec95076_2965_1_180

@[reducible] noncomputable def ec95076_3109_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_3109_1_10

@[reducible] noncomputable def ec95076_3109_1_22 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3109_1_14

@[reducible] noncomputable def ec95076_3109_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3109_1_16

@[reducible] noncomputable def ec95076_3109_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3109_1_16

@[reducible] noncomputable def ec95076_3109_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3109_1_14

@[reducible] noncomputable def ec95076_3109_1_27 :
    Nat :=
  ec95076_3109_1_25 (nat_lit 1)

@[reducible] noncomputable def ec95076_3109_1_29 :
    Nat :=
  ec95076_3109_1_23 (nat_lit 1)

@[reducible] noncomputable def ec95076_3109_1_30 :
    Nat :=
  ec95076_3109_1_22 (nat_lit 1)

@[reducible] noncomputable def ec95076_3109_1_31 :
    Nat :=
  Nat.mul (nat_lit 10000) ec95076_3109_1_29

@[reducible] noncomputable def ec95076_3109_1_32 :
    Nat :=
  ec95076_3109_1_22 ec95076_3109_1_2

@[reducible] noncomputable def ec95076_3109_1_33 :
    Nat :=
  ec95076_3109_1_25 ec95076_3109_1_5

@[reducible] noncomputable def ec95076_3109_1_35 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_3109_1_27

@[reducible] noncomputable def ec95076_3109_1_36 :
    Nat :=
  ec95076_3109_1_26 ec95076_3109_1_2

@[reducible] noncomputable def ec95076_3109_1_39 :
    Nat :=
  Nat.mul (nat_lit 2) ec95076_3109_1_36

@[reducible] noncomputable def ec95076_3109_1_41 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_3109_1_32

@[reducible] noncomputable def ec95076_3109_1_43 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec95076_3109_1_35

@[reducible] noncomputable def ec95076_3109_1_46 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec95076_3109_1_41

@[reducible] noncomputable def ec95076_3109_1_51 :
    Nat :=
  Nat.add ec95076_3109_1_39 ec95076_3109_1_30

@[reducible] noncomputable def ec95076_3109_1_53 :
    Nat :=
  Nat.add ec95076_3109_1_31 ec95076_3109_1_33

@[reducible] noncomputable def ec95076_3109_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3109_1_68

@[reducible] noncomputable def ec95076_3109_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3109_1_68

@[reducible] noncomputable def ec95076_3109_1_71 :
    Nat :=
  ec95076_3109_1_69 (nat_lit 1)

@[reducible] noncomputable def ec95076_3109_1_73 :
    Nat :=
  ec95076_3109_1_70 (nat_lit 1)

@[reducible] noncomputable def ec95076_3109_1_74 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_3

@[reducible] noncomputable def ec95076_3109_1_75 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_3

@[reducible] noncomputable def ec95076_3109_1_76 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_3109_1_71

@[reducible] noncomputable def ec95076_3109_1_77 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_15

@[reducible] noncomputable def ec95076_3109_1_78 :
    Nat :=
  Nat.mul (nat_lit 594) ec95076_3109_1_74

@[reducible] noncomputable def ec95076_3109_1_79 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_15

@[reducible] noncomputable def ec95076_3109_1_80 :
    Nat :=
  ec95076_3109_1_6 ec95076_3109_1_76

@[reducible] noncomputable def ec95076_3109_1_81 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_28

@[reducible] noncomputable def ec95076_3109_1_82 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_28

@[reducible] noncomputable def ec95076_3109_1_84 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_34

@[reducible] noncomputable def ec95076_3109_1_85 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_34

@[reducible] noncomputable def ec95076_3109_1_88 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_40

@[reducible] noncomputable def ec95076_3109_1_89 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_40

@[reducible] noncomputable def ec95076_3109_1_90 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_44

@[reducible] noncomputable def ec95076_3109_1_91 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_44

@[reducible] noncomputable def ec95076_3109_1_92 :
    Nat :=
  Nat.mul (nat_lit 3) ec95076_3109_1_91

@[reducible] noncomputable def ec95076_3109_1_93 :
    Nat :=
  Nat.mul (nat_lit 15) ec95076_3109_1_90

@[reducible] noncomputable def ec95076_3109_1_94 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_48

@[reducible] noncomputable def ec95076_3109_1_95 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_48

@[reducible] noncomputable def ec95076_3109_1_96 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_49

@[reducible] noncomputable def ec95076_3109_1_97 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_49

@[reducible] noncomputable def ec95076_3109_1_98 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_54

@[reducible] noncomputable def ec95076_3109_1_99 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_54

@[reducible] noncomputable def ec95076_3109_1_101 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_57

@[reducible] noncomputable def ec95076_3109_1_103 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_57

@[reducible] noncomputable def ec95076_3109_1_104 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_3109_1_103

@[reducible] noncomputable def ec95076_3109_1_106 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_63

@[reducible] noncomputable def ec95076_3109_1_107 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_63

@[reducible] noncomputable def ec95076_3109_1_109 :
    Nat :=
  ec95076_3109_1_70 ec95076_3109_1_67

@[reducible] noncomputable def ec95076_3109_1_110 :
    Nat :=
  ec95076_3109_1_69 ec95076_3109_1_67

@[reducible] noncomputable def ec95076_3109_1_112 :
    Nat :=
  Nat.mul (nat_lit 256) ec95076_3109_1_110

@[reducible] noncomputable def ec95076_3109_1_113 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_3109_1_109

@[reducible] noncomputable def ec95076_3109_1_118 :
    Nat :=
  Nat.add ec95076_3109_1_73 ec95076_3109_1_75

@[reducible] noncomputable def ec95076_3109_1_119 :
    Nat :=
  ec95076_3109_1_6 ec95076_3109_1_118

@[reducible] noncomputable def ec95076_3109_1_121 :
    Nat :=
  Nat.add ec95076_3109_1_77 ec95076_3109_1_82

@[reducible] noncomputable def ec95076_3109_1_122 :
    Nat :=
  ec95076_3109_1_8 ec95076_3109_1_121

@[reducible] noncomputable def ec95076_3109_1_123 :
    Nat :=
  Nat.add ec95076_3109_1_89 ec95076_3109_1_85

@[reducible] noncomputable def ec95076_3109_1_124 :
    Nat :=
  Nat.add ec95076_3109_1_96 ec95076_3109_1_79

@[reducible] noncomputable def ec95076_3109_1_125 :
    Nat :=
  Nat.add ec95076_3109_1_93 ec95076_3109_1_81

@[reducible] noncomputable def ec95076_3109_1_126 :
    Nat :=
  ec95076_3109_1_8 ec95076_3109_1_123

@[reducible] noncomputable def ec95076_3109_1_127 :
    Nat :=
  Nat.add ec95076_3109_1_74 ec95076_3109_1_101

@[reducible] noncomputable def ec95076_3109_1_129 :
    Nat :=
  ec95076_3109_1_8 ec95076_3109_1_124

@[reducible] noncomputable def ec95076_3109_1_130 :
    Nat :=
  ec95076_3109_1_8 ec95076_3109_1_125

@[reducible] noncomputable def ec95076_3109_1_131 :
    Nat :=
  Nat.add ec95076_3109_1_88 ec95076_3109_1_92

@[reducible] noncomputable def ec95076_3109_1_132 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 783)) ec95076_3109_1_127

@[reducible] noncomputable def ec95076_3109_1_133 :
    Nat :=
  Nat.add ec95076_3109_1_94 ec95076_3109_1_91

@[reducible] noncomputable def ec95076_3109_1_134 :
    Nat :=
  ec95076_3109_1_8 ec95076_3109_1_131

@[reducible] noncomputable def ec95076_3109_1_135 :
    Nat :=
  Nat.add ec95076_3109_1_84 ec95076_3109_1_103

@[reducible] noncomputable def ec95076_3109_1_136 :
    Nat :=
  ec95076_3109_1_0 ec95076_3109_1_133

@[reducible] noncomputable def ec95076_3109_1_139 :
    Nat :=
  Nat.add ec95076_3109_1_78 ec95076_3109_1_112

@[reducible] noncomputable def ec95076_3109_1_142 :
    Nat :=
  Nat.add ec95076_3109_1_98 ec95076_3109_1_95

@[reducible] noncomputable def ec95076_3109_1_143 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec95076_3109_1_139

@[reducible] noncomputable def ec95076_3109_1_144 :
    Nat :=
  ec95076_3109_1_0 ec95076_3109_1_142

@[reducible] noncomputable def ec95076_3109_1_145 :
    Nat :=
  Nat.add ec95076_3109_1_80 ec95076_3109_1_119

@[reducible] noncomputable def ec95076_3109_1_147 :
    Nat :=
  Nat.add ec95076_3109_1_104 ec95076_3109_1_107

@[reducible] noncomputable def ec95076_3109_1_148 :
    Nat :=
  Nat.add ec95076_3109_1_113 ec95076_3109_1_106

@[reducible] noncomputable def ec95076_3109_1_149 :
    Nat :=
  ec95076_3109_1_0 ec95076_3109_1_148

@[reducible] noncomputable def ec95076_3109_1_150 :
    Nat :=
  Nat.add ec95076_3109_1_135 ec95076_3109_1_97

@[reducible] noncomputable def ec95076_3109_1_151 :
    Nat :=
  ec95076_3109_1_8 ec95076_3109_1_150

@[reducible] noncomputable def ec95076_3109_1_153 :
    Nat :=
  Nat.add ec95076_3109_1_147 ec95076_3109_1_99

@[reducible] noncomputable def ec95076_3109_1_154 :
    Nat :=
  Nat.add ec95076_3109_1_122 ec95076_3109_1_126

@[reducible] noncomputable def ec95076_3109_1_155 :
    Nat :=
  ec95076_3109_1_0 ec95076_3109_1_153

@[reducible] noncomputable def ec95076_3109_1_157 :
    Nat :=
  Nat.add ec95076_3109_1_130 ec95076_3109_1_134

@[reducible] noncomputable def ec95076_3109_1_159 :
    Nat :=
  Nat.add ec95076_3109_1_129 ec95076_3109_1_145

@[reducible] noncomputable def ec95076_3109_1_161 :
    Nat :=
  Nat.add ec95076_3109_1_149 ec95076_3109_1_143

@[reducible] noncomputable def ec95076_3109_1_162 :
    Nat :=
  Nat.add ec95076_3109_1_136 ec95076_3109_1_151

@[reducible] noncomputable def ec95076_3109_1_163 :
    Nat :=
  Nat.add ec95076_3109_1_155 ec95076_3109_1_132

@[reducible] noncomputable def ec95076_3109_1_167 :
    Nat :=
  Nat.add ec95076_3109_1_154 ec95076_3109_1_157

@[reducible] noncomputable def ec95076_3109_1_168 :
    Nat :=
  Nat.add ec95076_3109_1_144 ec95076_3109_1_163

@[reducible] noncomputable def ec95076_3109_1_173 :
    Nat :=
  Nat.add ec95076_3109_1_161 ec95076_3109_1_162

@[reducible] noncomputable def ec95076_3109_1_188 :
    Nat :=
  Nat.add ec95076_3109_1_159 ec95076_3109_1_167

@[reducible] noncomputable def ec95076_3109_1_189 :
    Nat :=
  Nat.add ec95076_3109_1_168 ec95076_3109_1_173

@[reducible] noncomputable def ec95076_4471_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec95076_4471_1_14

/-! ### The degree-zero controller -/

@[reducible] noncomputable def ec95076_9675_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec95076_9675_1_17

@[reducible] noncomputable def ec95076_9675_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec95076_9675_1_19

@[reducible] noncomputable def ec95076_9675_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_9675_1_18

@[reducible] noncomputable def ec95076_9675_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec95076_9675_1_16

@[reducible] noncomputable def ec95076_9675_1_272 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec95076_9675_1_266

@[reducible] noncomputable def ec95076_10076_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_10076_1_27

@[reducible] noncomputable def ec95076_10076_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec95076_10076_1_26

@[reducible] noncomputable def ec95076_10076_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec95076_10076_1_28

@[reducible] noncomputable def ec95076_10076_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec95076_10076_1_29

@[reducible] noncomputable def ec95076_10076_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_10076_1_29

@[reducible] noncomputable def ec95076_10076_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_10076_1_29

@[reducible] noncomputable def ec95076_10076_1_205 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_10076_1_54 ec95076_10076_1_26

@[reducible] noncomputable def ec95076_10076_1_310 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_10076_1_301

@[reducible] noncomputable def ec95076_10076_1_311 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53) ec95076_10076_1_301

@[reducible] noncomputable def ec95076_10076_1_313 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec95076_10076_1_301

@[reducible] noncomputable def ec95076_10076_1_377 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_10076_1_108 ec95076_10076_1_311

@[reducible] noncomputable def ec95076_10076_1_404 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec95076_10076_1_397

@[reducible] noncomputable def ec95076_10212_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_10212_1_12

@[reducible] noncomputable def ec95076_10372_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_10372_1_10

@[reducible] noncomputable def ec95076_11837_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_11837_1_13

@[reducible] noncomputable def ec95076_11931_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_11931_1_9

@[reducible] noncomputable def ec95076_12065_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec95076_12065_1_33

@[reducible] noncomputable def ec95076_12065_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_12065_1_32

@[reducible] noncomputable def ec95076_12065_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec95076_12065_1_34

@[reducible] noncomputable def ec95076_12065_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_12065_1_34

@[reducible] noncomputable def ec95076_12065_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec95076_12065_1_30

@[reducible] noncomputable def ec95076_12065_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_12065_1_34

@[reducible] noncomputable def ec95076_12065_1_239 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_12065_1_63 ec95076_12065_1_30

@[reducible] noncomputable def ec95076_12065_1_363 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec95076_12065_1_358

@[reducible] noncomputable def ec95076_12065_1_367 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_12065_1_358

@[reducible] noncomputable def ec95076_12065_1_370 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53) ec95076_12065_1_358

@[reducible] noncomputable def ec95076_12065_1_446 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_12065_1_129 ec95076_12065_1_370

@[reducible] noncomputable def ec95076_12065_1_484 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec95076_12065_1_475

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

@[reducible] noncomputable def ec64359_1088_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec64359_1088_1_15

@[reducible] noncomputable def ec64359_1088_1_38 :
    Nat → Real → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_1088_1_33 q)

@[reducible] noncomputable def ec64359_1344_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_1344_1_11

@[reducible] noncomputable def ec64359_2062_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_2062_1_10

@[reducible] noncomputable def ec64359_2281_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec64359_2281_1_15

@[reducible] noncomputable def ec64359_2281_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_2281_1_15

@[reducible] noncomputable def ec64359_2281_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_2281_1_16

@[reducible] noncomputable def ec64359_2281_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_2281_1_35 ec64359_2281_1_19

@[reducible] noncomputable def ec64359_2281_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_2281_1_90

@[reducible] noncomputable def ec64359_3263_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_3263_1_9

@[reducible] noncomputable def ec64359_4088_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec64359_4088_1_57

@[reducible] noncomputable def ec64359_4088_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec64359_4088_1_57

@[reducible] noncomputable def ec64359_4088_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_4088_1_57

@[reducible] noncomputable def ec64359_4088_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec64359_4088_1_50

@[reducible] noncomputable def ec64359_4088_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_4088_1_55

@[reducible] noncomputable def ec64359_4088_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec64359_4088_1_55

@[reducible] noncomputable def ec64359_4088_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec64359_4088_1_56

@[reducible] noncomputable def ec64359_4088_1_265 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_4088_1_102 ec64359_4088_1_50

@[reducible] noncomputable def ec64359_4088_1_428 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec64359_4088_1_403

@[reducible] noncomputable def ec64359_4088_1_436 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_4088_1_403

@[reducible] noncomputable def ec64359_4088_1_521 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_4088_1_169 ec64359_4088_1_428

@[reducible] noncomputable def ec64359_4088_1_576 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec64359_4088_1_560

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Multiply
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the sum of representatives over retained packets (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

open Params (Bin)

variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}

@[reducible] noncomputable def ec2407_2229_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec2407_2229_1_8

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Adele_Ideal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instAlgebraPadicIntCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instIsScalarTowerPadicIntPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ideal and ideal class maps; compact representatives; discreteness

Ideals obtained from valuations. S-ideles generate mod the diagonal when
S kills the class group, thus for S sufficiently large. Also, away from
the class-group obstruction, we can use S-ideles for arbitrary S after
taking the classNumber-th power.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

open FractionalIdeal
open scoped nonZeroDivisors

/-! ### Compact representatives modulo the diagonal and arbitrary open subgroups -/

def radial (x : Idele K) (t : ℝ) (v : Place K) : v.Completionˣ :=
  match v with
  | .inf w =>
    let u := Place.inf w
    Units.map (algebraMap ℝ u.Completion).toMonoidHom
      (Units.mk0 _ (Real.exp_ne_zero (t * Real.log ‖(x u : u.Completion)‖)))
  | .fin _ => 1

end Idele

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Artin_BrauerGalois
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instAlgebraSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instIsGaloisSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNormalSubtypeGQMemSubgroupGKGKrelH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Char.instNumberFieldSubtypeComplexMemIntermediateFieldRatH _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Brauer induction for Galois representations

A two-of-three property propagates

* from induced characters to all representations,
* from induced totally odd characters to totally odd representations,
* similarly to totally odd irreps nontrivial on N, using only totally
  odd characters nontrivial on the preimage of N,

where N contains the commutator subgroup. In the odd cases put
a totally real hypothesis on both sides.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith
namespace Artin.TwoOfThree

variable {F : IntermediateField ℚ ℂ} [NumberField F]
  {P : Artin qbar (GK F) → Prop} (h : TwoOfThree P)
  (A : Artin qbar (GK F))

def preSpan {Q : Type} (P : Artin qbar (GK F) → Prop) (q : GK F → Q) :=
  (charSpan P).comap (show (Q → qbar) →+ (GK F → qbar) from
    ⟨⟨fun a g => a (q g), rfl⟩, fun _ _ => rfl⟩)

end Artin.TwoOfThree

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Continuation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Continuation of Hecke L-functions
-/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

variable {K : Type*} [Field K] [NumberField K]

open Thesis

variable (ψ : Hecke K)

variable (S : Finset (FinPlace K))

def cut : ℂ → ℂ :=
  fun s => ∏ v ∈ S, ψ.eulerDen v s

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Thesis_Nonvanishing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

variable {K : Type*} [Field K] [NumberField K]

open Thesis Landau
open scoped ComplexOrder

variable (ψ : Hecke K) (S : Finset (FinPlace K))

def cycleL : ℂ → ℂ :=
  ∏ i ∈ Finset.range (orderOf ψ), (ψ ^ i).L S

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/PascalInverse

/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

namespace Fermion

open Matrix Finset

noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type} {G : Map V}


namespace Route

variable {s : Finset V} {R : Endo V}

section Merge

variable [DecidableEq V]

def setEdge (d e : Dart V) (l : List (Dart V)) : Endo V where
  toFun x a :=
    if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a
  map_add' x y := by
    have h : (l.map (x+y)).sum = (l.map x).sum + (l.map y).sum := List.sum_map_add
    funext a
    simp only [Pi.add_apply, h]
    split
    · abel
    · split <;> rfl
  map_smul' c x := by
    have h : (l.map (c • x)).sum = c • (l.map x).sum := List.sum_map_mul_left ..
    funext a
    simp only [Pi.smul_apply, h, RingHom.id_apply]
    split
    · rw [smul_neg]
    · split <;> rfl


end Merge


end Route

namespace Route

def wipe (p : Dart V → Prop) [DecidablePred p] : Endo V where
  toFun x d := if p d then x d else 0
  map_add' x y := by funext d; by_cases h : p d <;> simp [h]
  map_smul' c x := by funext d; by_cases h : p d <;> simp [h]

end Route


end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {I : Type}

structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2


open Finset

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarExpand
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open CutDeck

/-! ## Gate extension -/

variable {D : Type}

namespace Params

variable (p : Params)

/-! ## Single-window bounds -/

variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs, ← d.tab_row, observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0

section

variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))

def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := by
    refine Eq.trans ((observations_eq_zero ..).mpr (fun _ _ => rfl)) ?_
    exact (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e

end

/-! ## Catalog assembly -/

/-! ## Updating local invariants -/

/-! ## Joint use of local bounds -/

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end


