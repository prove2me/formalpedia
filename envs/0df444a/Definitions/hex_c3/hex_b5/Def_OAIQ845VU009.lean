-- Prove2me | Definitions.hex_c3.hex_b5.Def_OAIQ845VU009
-- name    : OAIQ845VU009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T05:58:31.354372+00:00
-- url     : https://prove2.me/theorems/c3b54161-4d7c-57cf-a898-e3240efeded8
-- title:
--   Definitions bundle OAIQ845VU009 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 212 declarations of OpenAI's Lean: 212 definitions. The definitions and types are `OAI.MeasureTheory.WeakLimit.cone`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_234`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_26`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_269`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_47`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_48`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_91`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_92`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_11`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_12`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_127`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_14`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_146`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_16`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_160`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_182`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_187`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_225`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_228`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_254`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_32`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_33`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_36`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_37`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_41`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_57`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_62`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_63`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_67`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_69`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_86`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_105`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_12`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_124`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_134`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_14`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_142`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_144`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_15`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_151` and 172 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Vojta_Unbounded_LinearForms_Encoding_Denominators`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Encoding/Denominators.lean), [`Vojta_Unbounded_LinearForms_Encoding_Existence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Encoding/Existence.lean), [`Vojta_Unbounded_LinearForms_Encoding_SmallQuotient`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Encoding/SmallQuotient.lean), [`Vojta_Unbounded_LinearForms_PolynomialCertificate_Residual`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/PolynomialCertificate/Residual.lean), [`Vojta_Unbounded_LinearForms_ProbePlan_PolynomialCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/ProbePlan/PolynomialCertificate.lean), [`Vojta_Unbounded_LinearForms_ProbePlan_Recovery`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/ProbePlan/Recovery.lean), `WeakLimit`.
--
--   **Imports.** It imports the bundles `OAIQ845VU001`, `OAIQ845VU002` and `OAIQ845VU004` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ845VU014`; the statement `ec65329_3962_1_1097_s845`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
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
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_92.hex_03.Def_OAIQ845VU001
import Definitions.hex_37.hex_00.Def_OAIQ845VU002
import Definitions.hex_ff.hex_ce.Def_OAIQ845VU004

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_SmallQuotient
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A quotient with small coefficients

We want integer polynomials `P` and `Q` with `Q/P` having Taylor coefficients
matching a given integral constant up to the desired order. The packing argument
allows a bigger box for the coefficients of `Q` than for `P`.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : Type*} [Field L] [NumberField L]

/-! ## Collision lemma -/

variable {R S : ℝ}

@[reducible] noncomputable def _root_.ec43541_3918_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 440) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5600) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_3918_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec43541_3918_1_28

@[reducible] noncomputable def _root_.ec43541_3918_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec43541_3918_1_28

@[reducible] noncomputable def _root_.ec43541_3918_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec43541_3918_1_28

@[reducible] noncomputable def _root_.ec43541_3918_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec43541_3918_1_28

@[reducible] noncomputable def _root_.ec43541_3918_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 31) ec43541_3918_1_28

@[reducible] noncomputable def _root_.ec43541_3918_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec43541_3918_1_28

/-! ## Bounds -/

variable {ι κ : Type*} {m s M : ℕ} {U : ℝ} {b : ι → 𝓞 L}

/-! ## Boxes -/

@[reducible] noncomputable def _root_.ec43541_7572_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec43541_7572_1_13

@[reducible] noncomputable def _root_.ec43541_7669_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec43541_7669_1_28

@[reducible] noncomputable def _root_.ec43541_7669_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec43541_7669_1_28

@[reducible] noncomputable def _root_.ec43541_7669_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec43541_7669_1_28

@[reducible] noncomputable def _root_.ec43541_7669_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec43541_7669_1_28

@[reducible] noncomputable def _root_.ec43541_7669_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec43541_7669_1_54

/-! ## Quotient -/

variable [Finite ι]

@[reducible] noncomputable def _root_.ec43541_9219_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec43541_9219_1_13

@[reducible] noncomputable def _root_.ec43541_9919_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def _root_.ec43541_9919_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec43541_9919_1_42

@[reducible] noncomputable def _root_.ec43541_9919_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec43541_9919_1_42

@[reducible] noncomputable def _root_.ec43541_9919_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec43541_9919_1_42

@[reducible] noncomputable def _root_.ec43541_9919_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec43541_9919_1_80

@[reducible] noncomputable def _root_.ec43541_10035_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec43541_10035_1_12

@[reducible] noncomputable def _root_.ec43541_10035_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec43541_10035_1_12

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Denominators
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing the denominator

Given the quotient of integer polynomials, introduce a new variable to obtain a genuine
integer polynomial, still having the correct jet. Explicit cost bound.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s : ℕ}

/-! ## Functoriality (base change and adding variables) -/

/-! ## Finite geometric series -/

variable {κ : Type*}

variable {M : ℕ}

variable {R J : ℝ}

@[reducible] noncomputable def ec98938_5534_1_26 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec98938_5534_1_12 s)

@[reducible] noncomputable def ec98938_5534_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec98938_5534_1_28

@[reducible] noncomputable def ec98938_5534_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec98938_5534_1_28

@[reducible] noncomputable def ec98938_5534_1_91 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec98938_5534_1_81 s R)

@[reducible] noncomputable def ec98938_5534_1_92 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec98938_5534_1_81 s R)

@[reducible] noncomputable def ec98938_5534_1_234 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_231 s R)

@[reducible] noncomputable def ec98938_5534_1_269 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98938_5534_1_267 s R J)

@[reducible] noncomputable def ec98938_7219_1_11 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R

@[reducible] noncomputable def ec98938_7219_1_12 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) R

@[reducible] noncomputable def ec98938_7219_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec98938_7219_1_32 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7219_1_17 s)

@[reducible] noncomputable def ec98938_7219_1_33 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec98938_7219_1_17 s)

@[reducible] noncomputable def ec98938_7219_1_36 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec98938_7219_1_17 s)

@[reducible] noncomputable def ec98938_7219_1_37 :
    Nat → Real :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7219_1_15 M)

@[reducible] noncomputable def ec98938_7219_1_41 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec98938_7219_1_35

@[reducible] noncomputable def ec98938_7219_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_7219_1_35

@[reducible] noncomputable def ec98938_7219_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec98938_7219_1_35

@[reducible] noncomputable def ec98938_7219_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec98938_7219_1_35

@[reducible] noncomputable def ec98938_7219_1_67 :
    Real → Real :=
  fun (R : Real) ↦ ec98938_7219_1_41 R

@[reducible] noncomputable def ec98938_7219_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec98938_7219_1_35

@[reducible] noncomputable def ec98938_7219_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec98938_7219_1_65

@[reducible] noncomputable def ec98938_7219_1_127 :
    Nat → Real :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7219_1_15 M) ec98938_7219_1_65

@[reducible] noncomputable def ec98938_7219_1_146 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec98938_7219_1_121 s R)

@[reducible] noncomputable def ec98938_7219_1_160 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7219_1_17 s) (ec98938_7219_1_121 s R)

@[reducible] noncomputable def ec98938_7219_1_182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec98938_7219_1_29 (@Nat.instNeZeroSucc ec98938_7219_1_19))))

@[reducible] noncomputable def ec98938_7219_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_7219_1_182

@[reducible] noncomputable def ec98938_7219_1_225 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec98938_7219_1_69 ec98938_7219_1_187

@[reducible] noncomputable def ec98938_7219_1_228 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7219_1_216 s)

@[reducible] noncomputable def ec98938_7219_1_254 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7219_1_247 s R)

@[reducible] noncomputable def ec98938_7285_1_7 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R

@[reducible] noncomputable def ec98938_7285_1_12 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B

@[reducible] noncomputable def ec98938_7285_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1024) (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec98938_7285_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_7285_1_17

@[reducible] noncomputable def ec98938_7285_1_35 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_13 s)

@[reducible] noncomputable def ec98938_7285_1_36 :
    Nat → Real :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_16 M)

@[reducible] noncomputable def ec98938_7285_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec98938_7285_1_17

@[reducible] noncomputable def ec98938_7285_1_47 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_35 s)

@[reducible] noncomputable def ec98938_7285_1_59 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec98938_7285_1_35 s)

@[reducible] noncomputable def ec98938_7285_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec98938_7285_1_38

@[reducible] noncomputable def ec98938_7285_1_91 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7285_1_47 s ec98938_7285_1_14

@[reducible] noncomputable def ec98938_7285_1_105 :
    Nat → Real :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_16 M) ec98938_7285_1_55

@[reducible] noncomputable def ec98938_7285_1_124 :
    Nat → Real :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_119 M)

@[reducible] noncomputable def ec98938_7285_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec98938_7285_1_27 (@Nat.instNeZeroSucc ec98938_7285_1_19))))

@[reducible] noncomputable def ec98938_7285_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec98938_7285_1_134

@[reducible] noncomputable def ec98938_7285_1_144 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_131 s)

@[reducible] noncomputable def ec98938_7285_1_151 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_144 s) ec98938_7285_1_15

@[reducible] noncomputable def ec98938_7285_1_155 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec98938_7285_1_149 s M)

@[reducible] noncomputable def ec98938_7285_1_156 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_149 s M)

@[reducible] noncomputable def ec98938_7285_1_157 :
    Nat → Real :=
  fun (M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_36 M) ec98938_7285_1_142

@[reducible] noncomputable def ec98938_7285_1_161 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_158 s)

@[reducible] noncomputable def ec98938_7285_1_171 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) (ec98938_7285_1_163 s M)

@[reducible] noncomputable def ec98938_7285_1_177 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_161 s) (ec98938_7285_1_7 R)

@[reducible] noncomputable def ec98938_7285_1_185 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_182 s R)

@[reducible] noncomputable def ec98938_7285_1_188 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_119 M) (ec98938_7285_1_145 s M)

@[reducible] noncomputable def ec98938_7285_1_213 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_202 s M)

@[reducible] noncomputable def ec98938_7285_1_221 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_216 s)

@[reducible] noncomputable def ec98938_7285_1_242 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_156 s M) ec98938_7285_1_142

@[reducible] noncomputable def ec98938_7285_1_260 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_221 s) (ec98938_7285_1_36 M)

@[reducible] noncomputable def ec98938_7285_1_268 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_264 s M)

@[reducible] noncomputable def ec98938_7285_1_275 :
    Nat → Nat → Real → Real :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_268 s M) (ec98938_7285_1_7 R)

@[reducible] noncomputable def ec98938_7285_1_285 :
    Nat → Nat → Real → Real :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_279 s M R)

@[reducible] noncomputable def ec98938_7285_1_309 :
    Nat → Nat → Real → Real :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec98938_7285_1_213 s M) (ec98938_7285_1_185 s R)

@[reducible] noncomputable def ec98938_7285_1_313 :
    Nat → Nat → Real → Real :=
  fun (s M : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7285_1_310 s M R)

@[reducible] noncomputable def ec98938_7285_1_785 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7285_1_155 s M

@[reducible] noncomputable def ec98938_7413_1_1 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true R

@[reducible] noncomputable def ec98938_7413_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec98938_7413_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec98938_7413_1_11 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7413_1_6 s)

@[reducible] noncomputable def ec98938_7413_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec98938_7413_1_13

@[reducible] noncomputable def ec98938_7413_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec98938_7413_1_35

@[reducible] noncomputable def ec98938_7413_1_54 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7413_1_50 R)

@[reducible] noncomputable def ec98938_7413_1_59 :
    Nat → Real :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7413_1_56 s)

@[reducible] noncomputable def ec98938_7413_1_70 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec98938_7413_1_67 s R)

@[reducible] noncomputable def ec98938_7413_1_146 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_70 s R

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Existence
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of the encoding lemma

Choosing the degrees and estimating the costs.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open NumberField Real OAI.NumberTheory.Transcendence.PolyAction

variable {ℓ s : ℕ}

@[reducible] noncomputable def _root_.ec65329_1969_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_1969_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec65329_1969_1_8

@[reducible] noncomputable def _root_.ec65329_1969_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec65329_1969_1_15

@[reducible] noncomputable def _root_.ec65329_1969_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec65329_1969_1_24

@[reducible] noncomputable def _root_.ec65329_1969_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec65329_1969_1_11 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec65329_3529_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3529_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_3529_1_10

@[reducible] noncomputable def _root_.ec65329_3529_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec65329_3529_1_18 (@Nat.instNeZeroSucc ec65329_3529_1_12))))

@[reducible] noncomputable def _root_.ec65329_3529_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec65329_3529_1_65

@[reducible] noncomputable def _root_.ec65329_3529_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec65329_3529_1_66

@[reducible] noncomputable def _root_.ec65329_3861_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3861_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec65329_3861_1_13

@[reducible] noncomputable def _root_.ec65329_3861_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec65329_3861_1_16

@[reducible] noncomputable def _root_.ec65329_3861_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_3861_1_15

@[reducible] noncomputable def _root_.ec65329_3861_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec65329_3861_1_14

@[reducible] noncomputable def _root_.ec65329_3861_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec65329_3861_1_29

@[reducible] noncomputable def _root_.ec65329_3861_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec65329_3861_1_29

@[reducible] noncomputable def _root_.ec65329_3861_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec65329_3861_1_29

@[reducible] noncomputable def _root_.ec65329_3861_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec65329_3861_1_59

@[reducible] noncomputable def _root_.ec65329_3861_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec65329_3861_1_180

@[reducible] noncomputable def _root_.ec65329_3861_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec65329_3861_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec65329_3861_1_186

@[reducible] noncomputable def _root_.ec65329_3962_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_3962_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_3962_1_40

@[reducible] noncomputable def _root_.ec65329_3962_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec65329_3962_1_39

@[reducible] noncomputable def _root_.ec65329_3962_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec65329_3962_1_36

@[reducible] noncomputable def _root_.ec65329_3962_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec65329_3962_1_37

@[reducible] noncomputable def _root_.ec65329_3962_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec65329_3962_1_40

@[reducible] noncomputable def _root_.ec65329_3962_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec65329_3962_1_40

@[reducible] noncomputable def _root_.ec65329_3962_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec65329_3962_1_39

@[reducible] noncomputable def _root_.ec65329_3962_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_3962_1_39

@[reducible] noncomputable def _root_.ec65329_3962_1_114 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5193) ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 67108864) ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec65329_3962_1_73

@[reducible] noncomputable def _root_.ec65329_3962_1_237 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_3962_1_87 ec65329_3962_1_36

@[reducible] noncomputable def _root_.ec65329_3962_1_362 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec65329_3962_1_65 (@Nat.instNeZeroSucc ec65329_3962_1_45))))

@[reducible] noncomputable def _root_.ec65329_3962_1_365 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec65329_3962_1_350

@[reducible] noncomputable def _root_.ec65329_3962_1_370 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_3962_1_362

@[reducible] noncomputable def _root_.ec65329_3962_1_371 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec65329_3962_1_362

@[reducible] noncomputable def _root_.ec65329_3962_1_373 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 26) ec65329_3962_1_362

@[reducible] noncomputable def _root_.ec65329_3962_1_376 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec65329_3962_1_362

@[reducible] noncomputable def _root_.ec65329_3962_1_377 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec65329_3962_1_362

@[reducible] noncomputable def _root_.ec65329_3962_1_380 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec65329_3962_1_365

@[reducible] noncomputable def _root_.ec65329_3962_1_381 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec65329_3962_1_362

@[reducible] noncomputable def _root_.ec65329_3962_1_426 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_3962_1_129 ec65329_3962_1_373

@[reducible] noncomputable def _root_.ec65329_4070_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4070_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec65329_4070_1_28

@[reducible] noncomputable def _root_.ec65329_4070_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_4070_1_29

@[reducible] noncomputable def _root_.ec65329_4070_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec65329_4070_1_31

@[reducible] noncomputable def _root_.ec65329_4070_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec65329_4070_1_30

@[reducible] noncomputable def _root_.ec65329_4070_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec65329_4070_1_29

@[reducible] noncomputable def _root_.ec65329_4070_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec65329_4070_1_29

@[reducible] noncomputable def _root_.ec65329_4070_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_4070_1_30

@[reducible] noncomputable def _root_.ec65329_4070_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec65329_4070_1_63

@[reducible] noncomputable def _root_.ec65329_4070_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec65329_4070_1_63

@[reducible] noncomputable def _root_.ec65329_4070_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec65329_4070_1_63

@[reducible] noncomputable def _root_.ec65329_4070_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec65329_4070_1_63

@[reducible] noncomputable def _root_.ec65329_4070_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec65329_4070_1_63

@[reducible] noncomputable def _root_.ec65329_4070_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 67108864) ec65329_4070_1_63

@[reducible] noncomputable def _root_.ec65329_4070_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec65329_4070_1_63

@[reducible] noncomputable def _root_.ec65329_4070_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec65329_4070_1_63

@[reducible] noncomputable def _root_.ec65329_4070_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec65329_4070_1_63

@[reducible] noncomputable def _root_.ec65329_4070_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_4070_1_64 ec65329_4070_1_31

@[reducible] noncomputable def _root_.ec65329_4070_1_288 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec65329_4070_1_50 (@Nat.instNeZeroSucc ec65329_4070_1_46))))

@[reducible] noncomputable def _root_.ec65329_4070_1_294 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec65329_4070_1_283

@[reducible] noncomputable def _root_.ec65329_4070_1_296 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec65329_4070_1_288

@[reducible] noncomputable def _root_.ec65329_4070_1_297 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec65329_4070_1_294

@[reducible] noncomputable def _root_.ec65329_4070_1_302 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec65329_4070_1_288

@[reducible] noncomputable def _root_.ec65329_4070_1_303 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec65329_4070_1_288

@[reducible] noncomputable def _root_.ec65329_4070_1_304 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec65329_4070_1_288

@[reducible] noncomputable def _root_.ec65329_4070_1_305 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 26) ec65329_4070_1_288

@[reducible] noncomputable def _root_.ec65329_4070_1_353 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_4070_1_86 ec65329_4070_1_305

@[reducible] noncomputable def _root_.ec65329_4298_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1024) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 64) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec65329_4298_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_4298_1_15

@[reducible] noncomputable def _root_.ec65329_4298_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec65329_4298_1_116

@[reducible] noncomputable def _root_.ec65329_4298_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec65329_4298_1_32 (@Nat.instNeZeroSucc ec65329_4298_1_20))))

@[reducible] noncomputable def _root_.ec65329_4298_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec65329_4298_1_126

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_PolynomialCertificate_Residual
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Residuals after shared factors

See “A common jet for all bases” in the main paper. In one frame write
`f` for the auxiliary Witt polynomial in those coordinates. At Witt
arguments comprising products of powers of shared factors (with small
discrepancies), it admits representatives with large powers of their base
slots and controlled residual degrees/energies.

We divide *before* substituting digit polynomials, so need neither
coprimality nor lower degree bounds on them. This file does that step in
one frame, given hypotheses on the auxiliary polynomial.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable {α τ : Type} [Fintype τ]

/- `m e j` is the multiplicity for factor label `e` in coordinate `j`. -/
variable {m : τ → α → ℕ}

/-! ## Formal expansion -/

/-- The argument of `f` is products plus discrepancies.
Leave each factor (`τ`) and discrepancy (`α`) formal. -/
def expansion (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ) (f : WP α s R) :
    WP (τ ⊕ α) s R :=
  waeval (p := p) (fun j => (∏ e, wx (.inl e) ^ m e j) + wx (.inr j)) f

/-- Weight in discrepancies only. -/
def inc (p : ℕ) : (τ ⊕ α) × Fin s → ℝ :=
  scaledWt p (Sum.elim 0 1)

def trimmed (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ) (r : ℝ) (f : WP α s R) :=
  keep (fun I => Finsupp.weight (inc p) I ≤ r) (expansion p m f)

variable [NeZero s]

/-- After trimming, divide out prescribed powers of the factor base slots. -/
def divide (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ)
    (b : τ → ℕ) (r : ℝ) (f : WP α s R) :=
  divAxes (trimmed p m r f) baseSlot b

/-! ## Cost in degree and energy -/

/-! ## Prescribed powers -/

/-! ## Specialize -/

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_PolynomialCertificate
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial JetCount
open scoped Matrix

variable {α β γ τ σ ι : Type} [Fintype α]
variable {p s : ℕ} [Fact p.Prime]

local notation "Fp" => ZMod p
local notation "WW" => W p s Fp

/-! ## Coordinate changes -/

/-- Apply a matrix to a tuple of ring polynomials. -/
def act (L : Matrix α α WW) (Y : α → MvPolynomial σ WW) :
    α → MvPolynomial σ WW :=
  L.map C *ᵥ Y

/-! ## Attaining the budgets -/

/-! ## Certificate -/

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Recovery
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open NumberField Real MvPolynomial OAI.NumberTheory.Transcendence.Arith Gauge OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type}

variable {α β γ : Type} {idx : β → α → γ} {τ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)

variable {K : Type} [Field K] [NumberField K]

namespace Recovery

def lifted (x : σ → 𝓞 K) (e : τ) : MvPolynomial σ (𝓞 K) :=
  translate x (map (Int.castRingHom _) (F.g e))

end Recovery
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

section
-- module Solutions.OAIQ845VU.WeakLimit
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ultralimits of probability laws on varying spaces

A limit map assigns a point of a compact Hausdorff space to each family of samples.
Riesz extension and representation give a probability measure whose integral agrees
with the ultralimit of the expectations for every continuous observable that converges
along all families. Its support lies in the closure of the limits of allowed samples.
-/

noncomputable section

namespace OAI.MeasureTheory.WeakLimit

open _root_.MeasureTheory Filter Topology

variable {I Y : Type*} {X : I → Type*}
variable [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)]

variable (A : ∀ i, Stage (X i)) (U : Ultrafilter I) (L : (∀ i, X i) → Y)

/-- Cone of functions to require to have nonnegative expectation. -/
def cone : PointedCone ℝ C(Y, ℝ) where
  carrier := {f | ∃ g : ∀ i, C(X i, ℝ), (∀ᶠ i in U, 0 ≤ (A i).mean (g i)) ∧
    ∀ x, (∀ i, x i ∈ (A i).good) →
      ∃ r ≤ f (L x), Tendsto (fun i => g i (x i)) U (𝓝 r)}
  zero_mem' := ⟨fun _ => 0, by simp, fun _ _ => ⟨0, le_rfl, tendsto_const_nhds⟩⟩
  add_mem' := by
    rintro a b ⟨g, m, r⟩ ⟨h, n, s⟩
    refine ⟨fun i => g i + h i, ?_, fun x hx => ?_⟩
    · filter_upwards [m, n] with i p q
      rw [map_add]
      exact add_nonneg p q
    · obtain ⟨_, p, t⟩ := r x hx
      obtain ⟨_, q, u⟩ := s x hx
      exact ⟨_, add_le_add p q, t.add u⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ a ⟨g, m, r⟩
    refine ⟨fun i => c • g i, ?_, fun x hx => ?_⟩
    · filter_upwards [m] with i p
      rw [map_smul]
      exact mul_nonneg hc p
    · obtain ⟨_, p, t⟩ := r x hx
      exact ⟨_, mul_le_mul_of_nonneg_left p hc, t.const_mul c⟩

end OAI.MeasureTheory.WeakLimit
end
end


