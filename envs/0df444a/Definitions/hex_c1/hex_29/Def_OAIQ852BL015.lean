-- Prove2me | Definitions.hex_c1.hex_29.Def_OAIQ852BL015
-- name    : OAIQ852BL015
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T02:48:40.311335+00:00
-- url     : https://prove2.me/theorems/c129dbf6-288d-5690-a45c-59783126cd57
-- title:
--   Definitions bundle OAIQ852BL015 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 364 declarations of OpenAI's Lean: 343 definitions, 1 inductive type or structure and 20 theorems. The definitions and types are `OAI.NumberTheory.Beal.Gauss.Zoom.bench`, `OAI.NumberTheory.Beal.Gauss.flexPrice`, `OAI.NumberTheory.Beal.Jets.Build.assemble`, `OAI.NumberTheory.Beal.Jets.Build.evalHom`, `OAI.NumberTheory.Beal.Jets.Build.sectionHom`, `OAI.NumberTheory.Beal.Jets.Build.sectionRed`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_101`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_102`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_103`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_104`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_105`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_106`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_107`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_108`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_109`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_110`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_111`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_112`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_113`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_114`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_115`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_116`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_117`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_118`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_119`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_120`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_121`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_122`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_123`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_124`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_125`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_126`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_127`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_128`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_129`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_130`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_131`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_132`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_133`, `OAI.NumberTheory.Beal.Klein.Phys.ec5179_11427_1_134` and 304 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `Beal_Gauss_Limit`, `Beal_Jets_Lower`, `Beal_Jets_Place`, `Beal_Klein_PhysicalCovariance`, `Beal_NeutralSubstitution_Tile`, `Beal_Sensor_Lift`, `Beal_Sensor_Reduction`, `Beal_Width_Reduction`, `Beal_WindowPrice_Reduce`, `Beal_WindowProtocol_Balance`, `Beal_WindowProtocol_Main`, `Beal_WindowProtocol_RMS`, `ExtendedRiemannHypothesis_Price_Descent`, `ExtendedRiemannHypothesis_Price_Envelope_Close`, `ExtendedRiemannHypothesis_Price_Envelope_Wire`, `ExtendedRiemannHypothesis_Price_HeightProfile`, `ExtendedRiemannHypothesis_Price_Height_Obstruction`, `Transcendence_Tensor_Diagonal_HostVerify`.
--
--   **Imports.** It imports the bundles `OAIQ852BL009`, `OAIQ852BL010`, `OAIQ852BL011` and `OAIQ852BL012` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ852BL016`; the statements `OAI.NumberTheory.Beal.NeutralSubstitution.ec76338_5845_1_436_q852` and `OAI.NumberTheory.Beal.NeutralSubstitution.ec76338_5845_1_443_q852`; the proofs of `OAI.NumberTheory.Beal.Gauss.existence_q852`, `OAI_NumberTheory_Beal_Jets_jets_q852`, `OAI.NumberTheory.Beal.Klein.Phys.frameQ_q852`, `OAI.NumberTheory.Beal.NeutralSubstitution.ec76338_5845_1_436_q852`, `OAI.NumberTheory.Beal.NeutralSubstitution.ec76338_5845_1_443_q852`, `OAI.NumberTheory.Beal.NeutralSubstitution.rule_q852`, `OAI.NumberTheory.Beal.Width.of_saturated_q852`, `OAI.NumberTheory.Beal.WindowPrice.from_inputs_q852`, `OAI.NumberTheory.Beal.WindowPrice.sensorFormula_q852`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.archOnly_height_q852` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010
import Definitions.hex_dd.hex_4e.Def_OAIQ852BL011
import Definitions.hex_d7.hex_21.Def_OAIQ852BL012

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Limit
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Compactness of price sets

Code in this file **adapted** from `OAI.NumberTheory.ExtendedRiemannHypothesis/Price/Limit.lean` in this repository.
Modification: relax the "tracks" hypothesis to convergence (or just boundedness
for existence of limits), with a kernel inequality to handle the transition.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Price OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}
variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}

def flexPrice [l.NeBot] (m : Model l φ)
    (tr : ∀ x, Tendsto (fun i => w i (φ i x)) l (𝓝 (v x)))
    (P : ∀ i, FlexPrice S (w i))
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → A) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
      Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra x y := by
    apply le_of_tendsto_of_tendsto (tr (x+y)) ((tr x).max (tr y))
    filter_upwards [m.add x y] with i hi
    rw [hi]
    exact (P i).ultra _ _
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T := by
        apply le_of_tendsto_of_tendsto' ((continuous_logBot.tendsto _).comp (tr (T x))) (hp L T)
        intro i
        exact (P i).entry_le_val L (φ i ∘ T) x
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        (m.comp_zero.mono fun i hi => (P i).val_eq_bot.mpr hi)
  val_tmul := by
    intro X Y _ _ L M T U
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul (T z.1) (U z.2)] with i hi
    have he : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U) := funext hi
    rw [he, (P i).val_tmul]
  val_smul L c T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _)
      (((continuous_logBot.tendsto _).comp (tr c)).add (hp L T)) ?_
    filter_upwards [eventually_all.mpr fun x => m.mul c (T x)] with i h
    have he : φ i ∘ (c • T) = φ i c • (φ i ∘ T) := funext h
    rw [he, (P i).val_smul, Function.comp_apply]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    let := Fintype.ofFinite Y
    have h0 : soft 0 (fun z => logBot (v (f z))) ≤ 0 := by
      rw [soft_zero]
      apply Finset.sup_le
      intro z _
      exact (logBot_mono (v.nonneg _) (hv z)).trans logBot_one.le
    refine le_trans ?_ (add_le_of_nonpos_right h0)
    refine le_of_tendsto_of_tendsto (hp M U) ((hp L T).add
      (((continuous_soft le_rfl).tendsto _).comp (tendsto_pi_nhds.mpr
        (fun z => (continuous_logBot.tendsto _).comp (tr (f z)))))) ?_
    filter_upwards [m.pure hf, m.transfer h] with i hi h'
    exact kernel (P i) hi h'

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Place
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Beal.Jets.Strip.instLattice _root_.OAI.NumberTheory.Beal.Jets.Strip.instMax _root_.OAI.NumberTheory.Beal.Jets.Strip.instMin _root_.OAI.NumberTheory.Beal.Jets.Strip.instOrderBot _root_.OAI.NumberTheory.Beal.Jets.Strip.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith NumberField Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime) {P : Prism v.resPrime K}

local notation "p" => v.resPrime.val
local notation "u" => Z.U.toFilter
local notation "G" => GermRing u
local notation "mk" => GermRing.mk u

def sectionHom : OC v.resPrime →+* G Z.R where
  toFun x := mk (Z.sec x)
  map_one' := by
    rw [← map_one mk, GermRing.eq]
    exact Eventually.of_forall Z.sec_one
  map_zero' := by
    rw [GermRing.eq_zero]
    exact Eventually.of_forall Z.sec_zero
  map_add' x y := by
    rw [← map_add, GermRing.eq]
    exact Z.sec_add x.property y.property
  map_mul' x y := by
    rw [← map_mul, GermRing.eq]
    exact Z.sec_mul x.property y.property

def sectionRed (k : ℕ) :
    OC v.resPrime →+* G (fun j => Red k (Z.R j)) :=
  (GermRing.map (fun _ => Red.mk k)).comp (sectionHom Z)

def evalHom (i : Slot v.resPrime K) : P.R →+* G (Q Z b) :=
  (sectionRed Z (p^b.n)).comp ((P.ev i).codRestrict (OC v.resPrime) (P.norm_ev_le_one i))

end OAI.NumberTheory.Beal.Jets.Build
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Lower
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.Prism.contacts_empty _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Filter NumberField Build

namespace Build

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}

variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

variable {Z hκ b}
variable {s : Slot v.resPrime K}

local notation "F" => mainProbe Z hκ b
local notation "G" => ghost Z hκ b

variable {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}

variable (hκ)

def assemble (hC : Placed Z b C) : Frame Z.series P b where
  X := X Z b
  literal := lit Z b
  C := C
  compatible := hC.compatibility
  «F» := F
  cap_F _ _ := cap_main
  ceil_F _ _ := tracks_main.ceil
  sup_F _ := tracks_main.sup
  cool_F _ := tracks_main.cool
  interp_F _ := tracks_main.curved
  saturate _ _ _ _ hD hg _ := saturate_main hD hg
  stable _ _ := stable_main
  teich := teich_main hC
  gate a := gate_main a
  ghost := G
  ghost_le := ghost_le
  ghost_killed := ghost_killed hC
  sup_ghost hs I := (ghost_tracks hs I).sup
  interp_ghost hs I := (ghost_tracks hs I).curved
  cap_ghost_le hs I g := by
    rw [ghost, dite_eq_left hs]
    apply (BProbe.cap_pull_le ..).trans
    simp [Project.cap]
  le_cap_ghost hs I _ _ _ hD hg _ := by
    rw [ghost, dite_eq_left hs]
    exact le_cap_high Z hκ b hs I hD hg _

end Build

end OAI.NumberTheory.Beal.Jets
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalCovariance
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein

open Mat Pack

/-! ### Congruence and dual transformations -/

/-! ### Quartic tensor under basis change -/

/-! ### Specializing to the Klein tensor -/

namespace Phys

@[reducible] noncomputable def ec5179_11427_1_101 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_9 ec5179_11427_1_87) (ec5179_11427_1_8 ec5179_11427_1_93)) (ec5179_11427_1_4 ec5179_11427_1_85))

@[reducible] noncomputable def ec5179_11427_1_102 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_9 ec5179_11427_1_92) (ec5179_11427_1_8 ec5179_11427_1_87)) (ec5179_11427_1_4 ec5179_11427_1_86))

@[reducible] noncomputable def ec5179_11427_1_103 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_9 ec5179_11427_1_86) (ec5179_11427_1_8 ec5179_11427_1_85)) (ec5179_11427_1_4 ec5179_11427_1_91))

@[reducible] noncomputable def ec5179_11427_1_104 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec5179_11427_1_99 (ec5179_11427_1_95 ec5179_11427_1_87))

@[reducible] noncomputable def ec5179_11427_1_105 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec5179_11427_1_100 (ec5179_11427_1_89 ec5179_11427_1_93))

@[reducible] noncomputable def ec5179_11427_1_106 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec5179_11427_1_98 (ec5179_11427_1_90 ec5179_11427_1_92))

@[reducible] noncomputable def ec5179_11427_1_107 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec5179_11427_1_99 (ec5179_11427_1_88 ec5179_11427_1_91))

@[reducible] noncomputable def ec5179_11427_1_108 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec5179_11427_1_98 (ec5179_11427_1_94 ec5179_11427_1_85))

@[reducible] noncomputable def ec5179_11427_1_109 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (ec5179_11427_1_100 (ec5179_11427_1_96 ec5179_11427_1_86))

@[reducible] noncomputable def ec5179_11427_1_110 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_96 ec5179_11427_1_91) (ec5179_11427_1_90 ec5179_11427_1_85))

@[reducible] noncomputable def ec5179_11427_1_111 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_94 ec5179_11427_1_93) (ec5179_11427_1_88 ec5179_11427_1_87))

@[reducible] noncomputable def ec5179_11427_1_112 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul (OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_95 ec5179_11427_1_92) (ec5179_11427_1_89 ec5179_11427_1_86))

@[reducible] noncomputable def ec5179_11427_1_113 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_107 ec5179_11427_1_60

@[reducible] noncomputable def ec5179_11427_1_114 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_106 ec5179_11427_1_58

@[reducible] noncomputable def ec5179_11427_1_115 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_106 ec5179_11427_1_60

@[reducible] noncomputable def ec5179_11427_1_116 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_107 ec5179_11427_1_57

@[reducible] noncomputable def ec5179_11427_1_117 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_108 ec5179_11427_1_60

@[reducible] noncomputable def ec5179_11427_1_118 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_109 ec5179_11427_1_60

@[reducible] noncomputable def ec5179_11427_1_119 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_106 ec5179_11427_1_57

@[reducible] noncomputable def ec5179_11427_1_120 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_107 ec5179_11427_1_58

@[reducible] noncomputable def ec5179_11427_1_121 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_108 ec5179_11427_1_58

@[reducible] noncomputable def ec5179_11427_1_122 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_109 ec5179_11427_1_58

@[reducible] noncomputable def ec5179_11427_1_123 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_109 ec5179_11427_1_57

@[reducible] noncomputable def ec5179_11427_1_124 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_108 ec5179_11427_1_57

@[reducible] noncomputable def ec5179_11427_1_125 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_104 ec5179_11427_1_58)

@[reducible] noncomputable def ec5179_11427_1_126 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_104 ec5179_11427_1_60)

@[reducible] noncomputable def ec5179_11427_1_127 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_105 ec5179_11427_1_58)

@[reducible] noncomputable def ec5179_11427_1_128 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_104 ec5179_11427_1_57)

@[reducible] noncomputable def ec5179_11427_1_129 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_105 ec5179_11427_1_57)

@[reducible] noncomputable def ec5179_11427_1_130 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_105 ec5179_11427_1_60)

@[reducible] noncomputable def ec5179_11427_1_131 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_110 (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add ec5179_11427_1_39 ec5179_11427_1_40) ec5179_11427_1_20)) (ec5179_11427_1_107 ec5179_11427_1_62)) ec5179_11427_1_123) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_104 ec5179_11427_1_62) (ec5179_11427_1_112 ec5179_11427_1_57)) ec5179_11427_1_119)) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_129 ec5179_11427_1_124) (ec5179_11427_1_111 ec5179_11427_1_61)))

@[reducible] noncomputable def ec5179_11427_1_132 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_110 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_47 ec5179_11427_1_42) ec5179_11427_1_20)) (ec5179_11427_1_107 ec5179_11427_1_71)) ec5179_11427_1_118) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_104 ec5179_11427_1_71) (ec5179_11427_1_112 ec5179_11427_1_60)) ec5179_11427_1_115)) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_130 ec5179_11427_1_117) (ec5179_11427_1_111 ec5179_11427_1_69)))

@[reducible] noncomputable def ec5179_11427_1_133 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_110 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_47 ec5179_11427_1_40) ec5179_11427_1_25)) (ec5179_11427_1_107 ec5179_11427_1_74)) ec5179_11427_1_122) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_104 ec5179_11427_1_74) (ec5179_11427_1_112 ec5179_11427_1_58)) ec5179_11427_1_114)) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_127 ec5179_11427_1_121) (ec5179_11427_1_111 ec5179_11427_1_72)))

@[reducible] noncomputable def ec5179_11427_1_134 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_110 ec5179_11427_1_62) ec5179_11427_1_116) ec5179_11427_1_123) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_128 (ec5179_11427_1_112 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_29 ec5179_11427_1_43) ec5179_11427_1_40))) (ec5179_11427_1_106 ec5179_11427_1_66))) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_129 (ec5179_11427_1_108 ec5179_11427_1_66)) (ec5179_11427_1_111 ec5179_11427_1_57)))

@[reducible] noncomputable def ec5179_11427_1_135 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_110 ec5179_11427_1_71) ec5179_11427_1_113) ec5179_11427_1_118) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_126 (ec5179_11427_1_112 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_30 ec5179_11427_1_39) ec5179_11427_1_40))) (ec5179_11427_1_106 ec5179_11427_1_64))) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_130 (ec5179_11427_1_108 ec5179_11427_1_64)) (ec5179_11427_1_111 ec5179_11427_1_60)))

@[reducible] noncomputable def ec5179_11427_1_136 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_110 ec5179_11427_1_57) ec5179_11427_1_116) (ec5179_11427_1_109 ec5179_11427_1_61)) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_128 (ec5179_11427_1_112 ec5179_11427_1_66)) ec5179_11427_1_119)) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_105 ec5179_11427_1_61) ec5179_11427_1_124) (ec5179_11427_1_111 (ec5179_11427_1_55 ec5179_11427_1_43))))

@[reducible] noncomputable def ec5179_11427_1_137 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_110 ec5179_11427_1_58) ec5179_11427_1_120) (ec5179_11427_1_109 ec5179_11427_1_72)) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_125 (ec5179_11427_1_112 ec5179_11427_1_65)) ec5179_11427_1_114)) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_105 ec5179_11427_1_72) ec5179_11427_1_121) (ec5179_11427_1_111 (ec5179_11427_1_54 ec5179_11427_1_39))))

@[reducible] noncomputable def ec5179_11427_1_138 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_110 ec5179_11427_1_74) ec5179_11427_1_120) ec5179_11427_1_122) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_125 (ec5179_11427_1_112 (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_30 ec5179_11427_1_43) ec5179_11427_1_42))) (ec5179_11427_1_106 ec5179_11427_1_65))) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_127 (ec5179_11427_1_108 ec5179_11427_1_65)) (ec5179_11427_1_111 ec5179_11427_1_58)))

@[reducible] noncomputable def ec5179_11427_1_139 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.neg (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_110 ec5179_11427_1_60) ec5179_11427_1_113) (ec5179_11427_1_109 ec5179_11427_1_69)) (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_126 (ec5179_11427_1_112 ec5179_11427_1_64)) ec5179_11427_1_115)) (OAI.NumberTheory.Beal.Klein.Pack.E.add (OAI.NumberTheory.Beal.Klein.Pack.E.add (ec5179_11427_1_105 ec5179_11427_1_69) ec5179_11427_1_117) (ec5179_11427_1_111 (ec5179_11427_1_53 ec5179_11427_1_43))))

@[reducible] noncomputable def ec5179_11427_1_140 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_11427_1_134

@[reducible] noncomputable def ec5179_11427_1_141 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_11427_1_132

@[reducible] noncomputable def ec5179_11427_1_142 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_11427_1_139

@[reducible] noncomputable def ec5179_11427_1_143 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_11427_1_138

@[reducible] noncomputable def ec5179_11427_1_144 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_11427_1_131

@[reducible] noncomputable def ec5179_11427_1_145 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_11427_1_137

@[reducible] noncomputable def ec5179_11427_1_146 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_11427_1_133

@[reducible] noncomputable def ec5179_11427_1_147 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_11427_1_136

@[reducible] noncomputable def ec5179_11427_1_148 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.mul ec5179_11427_1_135

@[reducible] noncomputable def ec5179_11427_1_149 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_148 ec5179_11427_1_137) (ec5179_11427_1_142 ec5179_11427_1_138)

@[reducible] noncomputable def ec5179_11427_1_150 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_147 ec5179_11427_1_132) (ec5179_11427_1_144 ec5179_11427_1_139)

@[reducible] noncomputable def ec5179_11427_1_151 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_144 ec5179_11427_1_135) (ec5179_11427_1_140 ec5179_11427_1_132)

@[reducible] noncomputable def ec5179_11427_1_152 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_142 ec5179_11427_1_133) (ec5179_11427_1_141 ec5179_11427_1_137)

@[reducible] noncomputable def ec5179_11427_1_153 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_145 ec5179_11427_1_131) (ec5179_11427_1_146 ec5179_11427_1_136)

@[reducible] noncomputable def ec5179_11427_1_154 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_140 ec5179_11427_1_139) (ec5179_11427_1_147 ec5179_11427_1_135)

@[reducible] noncomputable def ec5179_11427_1_155 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_143 ec5179_11427_1_136) (ec5179_11427_1_145 ec5179_11427_1_134)

@[reducible] noncomputable def ec5179_11427_1_156 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_146 ec5179_11427_1_134) (ec5179_11427_1_143 ec5179_11427_1_131)

@[reducible] noncomputable def ec5179_11427_1_157 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.sub (ec5179_11427_1_141 ec5179_11427_1_138) (ec5179_11427_1_148 ec5179_11427_1_133)

@[reducible] noncomputable def ec5179_11427_1_158 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_102 ec5179_11427_1_154

@[reducible] noncomputable def ec5179_11427_1_159 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_101 ec5179_11427_1_153

@[reducible] noncomputable def ec5179_11427_1_160 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_102 ec5179_11427_1_155

@[reducible] noncomputable def ec5179_11427_1_161 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_103 ec5179_11427_1_151

@[reducible] noncomputable def ec5179_11427_1_162 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_102 ec5179_11427_1_149

@[reducible] noncomputable def ec5179_11427_1_163 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_103 ec5179_11427_1_156

@[reducible] noncomputable def ec5179_11427_1_164 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_103 ec5179_11427_1_157

@[reducible] noncomputable def ec5179_11427_1_165 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_101 ec5179_11427_1_150

@[reducible] noncomputable def ec5179_11427_1_166 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_101 ec5179_11427_1_152

@[reducible] noncomputable def ec5179_11427_1_167 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec5179_11427_1_158

@[reducible] noncomputable def ec5179_11427_1_168 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec5179_11427_1_162

@[reducible] noncomputable def ec5179_11427_1_169 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec5179_11427_1_160

@[reducible] noncomputable def ec5179_11427_1_170 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_168 ec5179_11427_1_166

@[reducible] noncomputable def ec5179_11427_1_171 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_167 ec5179_11427_1_165

@[reducible] noncomputable def ec5179_11427_1_172 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_169 ec5179_11427_1_159

@[reducible] noncomputable def ec5179_11427_1_173 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec5179_11427_1_171

@[reducible] noncomputable def ec5179_11427_1_174 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec5179_11427_1_170

@[reducible] noncomputable def ec5179_11427_1_175 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec5179_11427_1_172

@[reducible] noncomputable def ec5179_11427_1_176 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_174 ec5179_11427_1_164

@[reducible] noncomputable def ec5179_11427_1_177 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_175 ec5179_11427_1_163

@[reducible] noncomputable def ec5179_11427_1_178 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_173 ec5179_11427_1_161

@[reducible] noncomputable def ec5179_11427_1_179 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_35 ec5179_11427_1_178

@[reducible] noncomputable def ec5179_11427_1_180 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_35 ec5179_11427_1_176

@[reducible] noncomputable def ec5179_11427_1_181 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_35 ec5179_11427_1_177

@[reducible] noncomputable def ec5179_11427_1_182 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_15 ec5179_11427_1_180

@[reducible] noncomputable def ec5179_11427_1_183 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_15 ec5179_11427_1_179

@[reducible] noncomputable def ec5179_11427_1_184 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_15 ec5179_11427_1_181

@[reducible] noncomputable def ec5179_11427_1_185 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec5179_11427_1_184

@[reducible] noncomputable def ec5179_11427_1_186 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec5179_11427_1_183

@[reducible] noncomputable def ec5179_11427_1_187 :
    OAI.NumberTheory.Beal.Klein.Pack.E → OAI.NumberTheory.Beal.Klein.Pack.E :=
  OAI.NumberTheory.Beal.Klein.Pack.E.add ec5179_11427_1_182

@[reducible] noncomputable def ec5179_11427_1_188 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_185 (ec5179_11427_1_97 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 1)))

@[reducible] noncomputable def ec5179_11427_1_189 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_187 (ec5179_11427_1_97 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 0)))

@[reducible] noncomputable def ec5179_11427_1_190 :
    OAI.NumberTheory.Beal.Klein.Pack.E :=
  ec5179_11427_1_186 (ec5179_11427_1_97 (OAI.NumberTheory.Beal.Klein.Pack.E.var (nat_lit 2)))

end Phys
end OAI.NumberTheory.Beal.Klein
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Tile
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

variable {ι : Type} [Fintype ι]

variable {I : Sector} {t : ℝ} {D : ι → Band} {n : ℕ} [NeZero n]

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_160 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_42 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_163 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @Algebra.{0, 0} Rat K Rat.commSemiring (@Ring.toSemiring.{0} K (@DivisionRing.toRing.{0} K (@Field.toDivisionRing.{0} K ec_h0))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_44 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_179 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_42 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_181 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @Algebra.{0, 0} Rat K Rat.commSemiring (@Ring.toSemiring.{0} K (@DivisionRing.toRing.{0} K (@Field.toDivisionRing.{0} K ec_h0))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_44 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_190 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_42 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_191 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @Algebra.{0, 0} Rat K Rat.commSemiring (@Ring.toSemiring.{0} K (@DivisionRing.toRing.{0} K (@Field.toDivisionRing.{0} K ec_h0))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_44 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_210 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_190 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_214 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @Algebra.{0, 0} Rat K Rat.commSemiring (@Ring.toSemiring.{0} K (@DivisionRing.toRing.{0} K (@Field.toDivisionRing.{0} K ec_h0))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_191 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_230 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_210 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_232 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @Algebra.{0, 0} Rat K Rat.commSemiring (@Ring.toSemiring.{0} K (@DivisionRing.toRing.{0} K (@Field.toDivisionRing.{0} K ec_h0))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_214 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_265 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_2286_1_230 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_266 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @Algebra.{0, 0} Rat K Rat.commSemiring (@Ring.toSemiring.{0} K (@DivisionRing.toRing.{0} K (@Field.toDivisionRing.{0} K ec_h0))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_232 K ec_h0 ec_h1

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_0 :
    (K : Type) → (ec_h0 : Field.{0} K) → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_4 :
    (K : Type) → (ec_h0 : Field.{0} K) → (n : Nat) → CommRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.instCommRingModO.{0} K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_22 :
    (K : Type) → (ec_h0 : Field.{0} K) → {n : Nat} → {ι : Type} → Finite.{1} ι → @Module.Basis.{0, 0, 0} ι Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) → @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.ModO.rep.{0, 0} K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_24 :
    OAI.NumberTheory.Beal.Cut → Real :=
  fun (c : OAI.NumberTheory.Beal.Cut) ↦ OAI.NumberTheory.Beal.Cone.Sector.mass (OAI.NumberTheory.Beal.Cut.J c)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_25 :
    OAI.NumberTheory.Beal.Cut → (X : Type) → OAI.NumberTheory.Beal.Cone.Env X :=
  fun (c : OAI.NumberTheory.Beal.Cut) ↦ OAI.NumberTheory.Beal.Cone.Env.atom (OAI.NumberTheory.Beal.Cut.J c)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_28 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) {n : Nat}, @NumberField.{0} K ec_h0 → @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) n → Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @OAI.NumberTheory.Beal.ModO.instFiniteOfNumberFieldOfNeZeroNat.{0} K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_47 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat.Primes :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime.{0} K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_50 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → {ι : Type} → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ι → OAI.NumberTheory.Beal.Band) → (n : Nat) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n) (OAI.NumberTheory.Beal.Cone.Env.atom I (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.NeutralSubstitution.tile K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_54 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_63 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_77 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ @ec76338_5845_1_0 K ec_h0 (ec76338_5845_1_54 K ec_h0 ec_h1 P)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_86 :
    Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_73 (ec76338_5845_1_24 c) t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_95 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ @ec76338_5845_1_77 K ec_h0 ec_h1 P X ec_h2 ec_h3 A

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_107 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_108 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65 → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_117 :
    (K : Type) → (ec_h0 : Field.{0} K) → Real → (X : Type) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A :=
  fun (K : Type) (ec_h0 : Field.{0} K) (t : Real) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test.tap K ec_h0 X A (@OAI.NumberTheory.Beal.WindowPrice.Tap.mk K ec_h0 X A c f hf ec76338_5845_1_62) t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_130 :
    (K : Type) → (ec_h0 : Field.{0} K) → (X : Type) → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A :=
  fun (K : Type) (ec_h0 : Field.{0} K) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@instHAdd.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAdd.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_140 :
    OAI.NumberTheory.Beal.Cut → Real → Real :=
  fun (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_98 (ec76338_5845_1_110 (ec76338_5845_1_24 c) ec76338_5845_1_92)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_141 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_73 (ec76338_5845_1_86 t c) (ec76338_5845_1_134 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_144 :
    OAI.NumberTheory.Beal.Cut → Real :=
  fun (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_140 c ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_147 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_73 (ec76338_5845_1_141 K ec_h0 ec_h1 t c)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_152 :
    Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_140 c (ec76338_5845_1_143 t)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_155 :
    Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_99 (ec76338_5845_1_152 t c) ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_162 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_140 c (ec76338_5845_1_157 K ec_h0 ec_h1 t)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_163 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_99 (ec76338_5845_1_162 K ec_h0 ec_h1 t c) ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_165 :
    Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_152 t c

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_166 :
    (K : Type) → (ec_h0 : Field.{0} K) → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_5845_1_0 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_167 :
    Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_155 t c

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_168 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) {n : Nat}, @NumberField.{0} K ec_h0 → @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) n → Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec76338_5845_1_28 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_171 :
    (K : Type) → (ec_h0 : Field.{0} K) → (n : Nat) → CommRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_5845_1_4 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_174 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → {ι : Type} → Fintype.{0} ι → (I : OAI.NumberTheory.Beal.Cone.Sector) → Real → (ι → OAI.NumberTheory.Beal.Band) → (n : Nat) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n) (OAI.NumberTheory.Beal.Cone.Env.atom I (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @ec76338_5845_1_50 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_177 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat.Primes :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_47 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_179 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_107 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_180 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ @ec76338_5845_1_77 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_181 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_63 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_183 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65 → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_108 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_184 :
    (K : Type) → (ec_h0 : Field.{0} K) → (X : Type) → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A :=
  fun (K : Type) (ec_h0 : Field.{0} K) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) ↦ ec76338_5845_1_130 K ec_h0 X A

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_185 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_162 K ec_h0 ec_h1 t c

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_186 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_163 K ec_h0 ec_h1 t c

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_187 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_147 K ec_h0 ec_h1 t c

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_190 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_95 K ec_h0 ec_h1 X ec_h2 ec_h3 A P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_191 :
    (K : Type) → (ec_h0 : Field.{0} K) → Real → (X : Type) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A :=
  fun (K : Type) (ec_h0 : Field.{0} K) (t : Real) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) ↦ ec76338_5845_1_117 K ec_h0 t X A c f hf

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_193 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat.Primes :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_177 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_194 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_181 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_195 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_190 K ec_h0 ec_h1 X ec_h2 ec_h3 A P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_196 :
    (K : Type) → (ec_h0 : Field.{0} K) → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_5845_1_166 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_197 :
    Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_165 t c

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_198 :
    Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_167 t c

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_205 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat.Primes :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_177 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_207 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_179 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_208 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65 → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_183 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_209 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_181 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_210 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_186 K ec_h0 ec_h1 t c

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_211 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) ↦ ec76338_5845_1_185 K ec_h0 ec_h1 t c

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_212 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_61 (ec76338_5845_1_205 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_214 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_34 (ec76338_5845_1_212 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_216 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ Real.log (ec76338_5845_1_214 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_217 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_113 (ec76338_5845_1_216 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_218 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_190 K ec_h0 ec_h1 X ec_h2 ec_h3 A P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_219 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_218 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_220 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_84 ε (ec76338_5845_1_216 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_222 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_133 (ec76338_5845_1_220 K ec_h0 ec_h1 ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_223 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_74 (ec76338_5845_1_219 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_225 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_98 (ec76338_5845_1_110 (ec76338_5845_1_216 K ec_h0 ec_h1 v) ec76338_5845_1_92)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_226 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → OAI.NumberTheory.Beal.Cut → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_227 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_133 (ec76338_5845_1_219 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_228 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_225 K ec_h0 ec_h1 v ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_229 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_98 (ec76338_5845_1_110 (ec76338_5845_1_217 K ec_h0 ec_h1 v) ec76338_5845_1_92)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_230 :
    (K : Type) → (ec_h0 : Field.{0} K) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @ec76338_5845_1_196 K ec_h0 b X ec_h2 ec_h3 A T

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_231 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_225 K ec_h0 ec_h1 v ec76338_5845_1_82

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_232 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_111 (ec76338_5845_1_227 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_234 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_229 K ec_h0 ec_h1 v ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_237 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_98 (ec76338_5845_1_110 (ec76338_5845_1_219 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T) ec76338_5845_1_92)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_238 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_229 K ec_h0 ec_h1 v ec76338_5845_1_82

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_239 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_187 K ec_h0 ec_h1 t c (ec76338_5845_1_216 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_240 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_237 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_241 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_237 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T ec76338_5845_1_82

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_242 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_99 (ec76338_5845_1_228 K ec_h0 ec_h1 v) ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_243 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_138 ε (ec76338_5845_1_238 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_244 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_99 (ec76338_5845_1_240 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_245 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_99 (ec76338_5845_1_234 K ec_h0 ec_h1 v) ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_246 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_138 ε (ec76338_5845_1_234 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_247 :
    (K : Type) → (ec_h0 : Field.{0} K) → Real → (X : Type) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A :=
  fun (K : Type) (ec_h0 : Field.{0} K) (t : Real) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_184 K ec_h0 X A T (ec76338_5845_1_191 K ec_h0 t X A c f hf)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_248 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_133 (ec76338_5845_1_239 K ec_h0 ec_h1 t c v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_249 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_201 K ec_h0 ec_h1 (ec76338_5845_1_228 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_250 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_244 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_251 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_201 K ec_h0 ec_h1 (ec76338_5845_1_231 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_252 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (c : OAI.NumberTheory.Beal.Cut) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) (OAI.NumberTheory.Beal.Cone.Env.atom (OAI.NumberTheory.Beal.Cut.J c) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ @ec76338_5845_1_174 K ec_h0 ec_h1 ι x (OAI.NumberTheory.Beal.Cut.J c) t D (ec76338_5845_1_212 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_253 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_99 (ec76338_5845_1_243 K ec_h0 ec_h1 ε v) ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_255 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_99 (ec76338_5845_1_246 K ec_h0 ec_h1 ε v) ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_257 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_139 t (ec76338_5845_1_251 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_258 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_139 t (ec76338_5845_1_249 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_260 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), @NeZero.{0} Nat ec76338_5845_1_5 (ec76338_5845_1_212 K ec_h0 ec_h1 v) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @ec76338_5845_1_60 (ec76338_5845_1_212 K ec_h0 ec_h1 v) (@Nat.Prime.ne_zero (ec76338_5845_1_212 K ec_h0 ec_h1 v) (ec76338_5845_1_53 (ec76338_5845_1_205 K ec_h0 ec_h1 v)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_261 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_140 c (ec76338_5845_1_257 K ec_h0 ec_h1 t v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_262 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_140 c (ec76338_5845_1_258 K ec_h0 ec_h1 t v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_263 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_99 (ec76338_5845_1_262 K ec_h0 ec_h1 t c v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_264 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_223 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T (ec76338_5845_1_220 K ec_h0 ec_h1 ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_265 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_99 (ec76338_5845_1_261 K ec_h0 ec_h1 t c v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_266 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_263 K ec_h0 ec_h1 t c v ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_267 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → OAI.NumberTheory.Beal.Cone.Env X → OAI.NumberTheory.Beal.Cut → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Env (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) A (ec76338_5845_1_226 K ec_h0 ec_h1 c v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_268 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_232 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T (ec76338_5845_1_222 K ec_h0 ec_h1 ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_270 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_218 K ec_h0 ec_h1 X ec_h2 ec_h3 A P (ec76338_5845_1_247 K ec_h0 t X A c f hf T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_271 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_74 (ec76338_5845_1_239 K ec_h0 ec_h1 t c v) (ec76338_5845_1_220 K ec_h0 ec_h1 ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_272 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_133 (ec76338_5845_1_270 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_273 :
    (K : Type) → (ec_h0 : Field.{0} K) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @ec76338_5845_1_196 K ec_h0 b X ec_h2 ec_h3 A (ec76338_5845_1_247 K ec_h0 t X A c f hf T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_274 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_98 (ec76338_5845_1_110 (ec76338_5845_1_270 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T) ec76338_5845_1_92)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_275 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_111 (ec76338_5845_1_248 K ec_h0 ec_h1 t c v) (ec76338_5845_1_222 K ec_h0 ec_h1 ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_277 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_274 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_278 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ ec76338_5845_1_271 K ec_h0 ec_h1 t c ε v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_279 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_274 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T ec76338_5845_1_82

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_281 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_99 (ec76338_5845_1_277 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_282 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_99 (ec76338_5845_1_279 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_283 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_281 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_284 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @ec76338_5845_1_168 K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v) ec_h1 (ec76338_5845_1_260 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_286 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_99 (ec76338_5845_1_241 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T) (ec76338_5845_1_253 K ec_h0 ec_h1 ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_287 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_244 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T (ec76338_5845_1_255 K ec_h0 ec_h1 ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_289 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_223 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T (ec76338_5845_1_271 K ec_h0 ec_h1 t c ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_290 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_263 K ec_h0 ec_h1 t c v (ec76338_5845_1_255 K ec_h0 ec_h1 ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_291 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_232 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T (ec76338_5845_1_275 K ec_h0 ec_h1 t c ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_292 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → AddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) (ec76338_5845_1_171 K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_293 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type), Finite.{1} X → ∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Finite.{1} (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) ec_h2 (ec76338_5845_1_284 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_294 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_119 (ec76338_5845_1_264 K ec_h0 ec_h1 X ec_h2 ec_h3 A P ε v T) (ec76338_5845_1_270 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_295 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_119 (ec76338_5845_1_268 K ec_h0 ec_h1 X ec_h2 ec_h3 A P ε v T) (ec76338_5845_1_272 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_296 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_263 K ec_h0 ec_h1 t c v (ec76338_5845_1_287 K ec_h0 ec_h1 X ec_h2 ec_h3 A P ε v T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_297 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_281 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T (ec76338_5845_1_286 K ec_h0 ec_h1 X ec_h2 ec_h3 A P ε v T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_298 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_282 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T (ec76338_5845_1_287 K ec_h0 ec_h1 X ec_h2 ec_h3 A P ε v T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_300 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Nonempty.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @AddTorsor.nonempty.{0, 0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) (ec76338_5845_1_292 K ec_h0 ec_h1 v) (@AddGroup.instAddTorsor.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) (ec76338_5845_1_292 K ec_h0 ec_h1 v))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_301 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type), Nonempty.{1} X → ∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Nonempty.{1} (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h3 : Nonempty.{1} X) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) ec_h3 (ec76338_5845_1_300 K ec_h0 ec_h1 v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_303 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ @ec76338_5845_1_180 K ec_h0 ec_h1 P (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) (ec76338_5845_1_284 K ec_h0 ec_h1 v) (ec76338_5845_1_300 K ec_h0 ec_h1 v) (ec76338_5845_1_226 K ec_h0 ec_h1 c v) (ec76338_5845_1_252 K ec_h0 ec_h1 t c v ι x D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_304 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_5845_1_133 (ec76338_5845_1_303 K ec_h0 ec_h1 t c P v ι x D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_305 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @ec76338_5845_1_196 K ec_h0 b (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) (ec76338_5845_1_284 K ec_h0 ec_h1 v) (ec76338_5845_1_300 K ec_h0 ec_h1 v) (ec76338_5845_1_226 K ec_h0 ec_h1 c v) (ec76338_5845_1_252 K ec_h0 ec_h1 t c v ι x D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_306 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_5845_1_98 (ec76338_5845_1_110 (ec76338_5845_1_303 K ec_h0 ec_h1 t c P v ι x D) ec76338_5845_1_92)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_307 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_5845_1_306 K ec_h0 ec_h1 t c P v ι x D ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_308 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_5845_1_306 K ec_h0 ec_h1 t c P v ι x D ec76338_5845_1_82

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_309 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_5845_1_99 (ec76338_5845_1_307 K ec_h0 ec_h1 t c P v ι x D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_310 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_5845_1_309 K ec_h0 ec_h1 t c P v ι x D ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_311 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_5845_1_99 (ec76338_5845_1_308 K ec_h0 ec_h1 t c P v ι x D) ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_313 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_5845_1_51 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec76338_5845_1_38)))) (ec76338_5845_1_239 K ec_h0 ec_h1 t c v) (ec76338_5845_1_303 K ec_h0 ec_h1 t c P v ι x D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_314 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_74 (ec76338_5845_1_270 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T) (ec76338_5845_1_303 K ec_h0 ec_h1 t c P v ι x D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_315 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_111 (ec76338_5845_1_272 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T) (ec76338_5845_1_304 K ec_h0 ec_h1 t c P v ι x D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_316 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_5845_1_263 K ec_h0 ec_h1 t c v (ec76338_5845_1_311 K ec_h0 ec_h1 t c P v ι x D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_317 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_309 K ec_h0 ec_h1 t c P v ι x D (ec76338_5845_1_283 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_318 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_119 (ec76338_5845_1_314 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf v ι x D T) (ec76338_5845_1_289 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c P ε v T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_319 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_309 K ec_h0 ec_h1 t c P v ι x D (ec76338_5845_1_297 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf ε v T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_320 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_119 (ec76338_5845_1_315 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf v ι x D T) (ec76338_5845_1_291 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c P ε v T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_321 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_265 K ec_h0 ec_h1 t c v (ec76338_5845_1_319 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf ε v ι x D T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_323 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_88 (ec76338_5845_1_313 K ec_h0 ec_h1 t c P v ι x D) (ec76338_5845_1_320 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf ε v ι x D T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_324 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_88 (ec76338_5845_1_323 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf ε v ι x D T) (ec76338_5845_1_295 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf ε v T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_340 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_209 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_341 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_284 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_342 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_214 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_344 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Nonempty.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_300 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_345 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_212 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_346 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → OAI.NumberTheory.Beal.Cut → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_226 K ec_h0 ec_h1 c v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_347 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → Ultrafilter.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_63 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_207 K ec_h0 ec_h1 P L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_348 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type), Nonempty.{1} X → ∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Nonempty.{1} (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h3 : Nonempty.{1} X) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_301 K ec_h0 ec_h1 X ec_h3 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_349 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type), Finite.{1} X → ∀ (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0), Finite.{1} (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_293 K ec_h0 ec_h1 X ec_h2 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_350 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → OAI.NumberTheory.Beal.Cone.Env X → OAI.NumberTheory.Beal.Cut → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → OAI.NumberTheory.Beal.Cone.Env (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_267 K ec_h0 ec_h1 X A c v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_351 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → OAI.NumberTheory.Beal.Cut → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_271 K ec_h0 ec_h1 t c ε v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_352 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @ec76338_5845_1_196 K ec_h0 (ec76338_5845_1_208 K ec_h0 ec_h1 P L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_353 :
    (K : Type) → (ec_h0 : Field.{0} K) → Real → (X : Type) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A :=
  fun (K : Type) (ec_h0 : Field.{0} K) (t : Real) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_247 K ec_h0 t X A c f hf T

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_354 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (c : OAI.NumberTheory.Beal.Cut) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) (OAI.NumberTheory.Beal.Cone.Env.atom (OAI.NumberTheory.Beal.Cut.J c) (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) ↦ ec76338_5845_1_252 K ec_h0 ec_h1 t c v ι x D

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_355 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ProbeCalculus.Series (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_356 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → {X : Type} → {A : OAI.NumberTheory.Beal.Cone.Env X} → (inst : Finite.{1} X) → (inst_1 : Nonempty.{1} X) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ inst) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ inst_1 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_357 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type), Nonempty.{1} X → ∀ (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L), Nonempty.{1} X :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h3 : Nonempty.{1} X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec_h3

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_358 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → OAI.NumberTheory.Beal.Cone.Env X → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L → OAI.NumberTheory.Beal.Cone.Env X :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ A

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_360 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type), Finite.{1} X → ∀ (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L), Finite.{1} X :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec_h2

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_361 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @ec76338_5845_1_352 K ec_h0 ec_h1 P L X ec_h2 ec_h3 A

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_362 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_361 K ec_h0 ec_h1 X ec_h2 ec_h3 A P L T

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_363 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec_h3 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @ec76338_5845_1_356 K ec_h0 ec_h1 P L X A ec_h2 ec_h3

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_364 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec_h3 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_363 K ec_h0 ec_h1 X ec_h2 ec_h3 A P L T

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_365 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L), Finite.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_341 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_366 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L), Nonempty.{1} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_344 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_367 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_346 K ec_h0 ec_h1 c v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_368 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type), Nonempty.{1} X → ∀ (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L), Nonempty.{1} (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h3 : Nonempty.{1} X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_348 K ec_h0 ec_h1 X ec_h3 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_369 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type), Finite.{1} X → ∀ (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L), Finite.{1} (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_349 K ec_h0 ec_h1 X ec_h2 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_370 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @Module.{0, 0} Real (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) Real.semiring (@AddCommGroup.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @OAI.NumberTheory.Beal.Asymptotic.instModuleReal.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_371 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @LinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) Real (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) Real.instAddCommMonoid (@AddCommGroup.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L))) (@Semiring.toModule.{0} Real Real.semiring) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @OAI.NumberTheory.Beal.Asymptotic.const.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_372 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → OAI.NumberTheory.Beal.Cone.Env X → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L → OAI.NumberTheory.Beal.Cone.Env (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_212 K ec_h0 ec_h1 v))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_350 K ec_h0 ec_h1 X A c v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_376 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_74 (ec76338_5845_1_362 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T L) (ec76338_5845_1_351 K ec_h0 ec_h1 t c ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_377 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_361 K ec_h0 ec_h1 X ec_h2 ec_h3 A P L (ec76338_5845_1_353 K ec_h0 t X A c f hf T)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_380 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → {X : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L → Type} → {A : (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) → OAI.NumberTheory.Beal.Cone.Env (X i)} → (inst : ∀ (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L), Finite.{1} (X i)) → (inst_1 : ∀ (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L), Nonempty.{1} (X i)) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) X A inst inst_1 → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_382 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → AddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @AddCommGroup.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_383 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @ec76338_5845_1_352 K ec_h0 ec_h1 P L (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v)) (ec76338_5845_1_341 K ec_h0 ec_h1 v) (ec76338_5845_1_344 K ec_h0 ec_h1 v) (ec76338_5845_1_346 K ec_h0 ec_h1 c v) (ec76338_5845_1_354 K ec_h0 ec_h1 t c v ι x D)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_385 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_74 (ec76338_5845_1_377 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T L) (ec76338_5845_1_383 K ec_h0 ec_h1 t c P v ι x D L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_386 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v)) → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_350 K ec_h0 ec_h1 X A c v) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_349 K ec_h0 ec_h1 X ec_h2 v) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_348 K ec_h0 ec_h1 X ec_h3 v :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @OAI.NumberTheory.Beal.ProbeCalculus.Read.tapMod (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) K ec_h0 ec_h1 (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_349 K ec_h0 ec_h1 X ec_h2 v) (ec76338_5845_1_348 K ec_h0 ec_h1 X ec_h3 v) (ec76338_5845_1_350 K ec_h0 ec_h1 X A c v) c t ec76338_5845_1_62

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_387 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ X) (ec76338_5845_1_358 K ec_h0 ec_h1 X A P L) (ec76338_5845_1_360 K ec_h0 ec_h1 X ec_h2 P L) (ec76338_5845_1_357 K ec_h0 ec_h1 X ec_h3 P L) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @ec76338_5845_1_380 K ec_h0 ec_h1 P L (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ X) (ec76338_5845_1_358 K ec_h0 ec_h1 X A P L) (ec76338_5845_1_360 K ec_h0 ec_h1 X ec_h2 P L) (ec76338_5845_1_357 K ec_h0 ec_h1 X ec_h3 P L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_388 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → FunLike.{1, 1, 1} (@LinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring ec76338_5845_1_59 Real (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) Real.instAddCommMonoid (ec76338_5845_1_382 K ec_h0 ec_h1 P L) ec76338_5845_1_8 (ec76338_5845_1_370 K ec_h0 ec_h1 P L)) Real (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @ec76338_5845_1_44 (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) Real.semiring Real.semiring Real.instAddCommMonoid (ec76338_5845_1_382 K ec_h0 ec_h1 P L) ec76338_5845_1_8 (ec76338_5845_1_370 K ec_h0 ec_h1 P L) ec76338_5845_1_59

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_389 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_387 K ec_h0 ec_h1 X ec_h2 ec_h3 A P L (ec76338_5845_1_364 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_390 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → Add.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @AddCommMagma.toAdd.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@AddCommSemigroup.toAddCommMagma.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@AddCommMonoid.toAddCommSemigroup.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (ec76338_5845_1_382 K ec_h0 ec_h1 P L)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_391 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_387 K ec_h0 ec_h1 X ec_h2 ec_h3 A P L (ec76338_5845_1_363 K ec_h0 ec_h1 X ec_h2 ec_h3 A P L (ec76338_5845_1_353 K ec_h0 t X A c f hf T))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_392 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → SemilatticeSup.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_393 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @ec76338_5845_1_380 K ec_h0 ec_h1 P L (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_394 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OrderBot.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (@Preorder.toLE.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (@PartialOrder.toPreorder.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (@SemilatticeSup.toPartialOrder.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_395 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → Preorder.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @PartialOrder.toPreorder.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@SemilatticeInf.toPartialOrder.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@Lattice.toSemilatticeInf.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@OAI.NumberTheory.Beal.Asymptotic.instLinearOrder.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L))))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_396 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_350 K ec_h0 ec_h1 X A c v) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_349 K ec_h0 ec_h1 X ec_h2 v) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ ec76338_5845_1_348 K ec_h0 ec_h1 X ec_h3 v :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_386 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c P v L fun (x : Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) ↦ ec76338_5845_1_131 K ec_h0 (f (@Prod.fst.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v)) x)) (@ec76338_5845_1_22 K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v) (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) (ec76338_5845_1_154 K ec_h0 ec_h1) (ec76338_5845_1_45 K ec_h0 ec_h1) (@Prod.snd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v)) x))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_397 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @ec76338_5845_1_380 K ec_h0 ec_h1 P L (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v)) (ec76338_5845_1_367 K ec_h0 ec_h1 c P v L) (ec76338_5845_1_365 K ec_h0 ec_h1 P v L) (ec76338_5845_1_366 K ec_h0 ec_h1 P v L) (@ec76338_5845_1_356 K ec_h0 ec_h1 P L (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v)) (ec76338_5845_1_346 K ec_h0 ec_h1 c v) (ec76338_5845_1_341 K ec_h0 ec_h1 v) (ec76338_5845_1_344 K ec_h0 ec_h1 v) (ec76338_5845_1_354 K ec_h0 ec_h1 t c v ι x D))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_398 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v)) (ec76338_5845_1_358 K ec_h0 ec_h1 X A P L i) (ec76338_5845_1_367 K ec_h0 ec_h1 c P v L i)) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ @Finite.instProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v)) (ec76338_5845_1_360 K ec_h0 ec_h1 X ec_h2 P L i) (ec76338_5845_1_365 K ec_h0 ec_h1 P v L i)) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ @instNonemptyProd.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v)) (ec76338_5845_1_357 K ec_h0 ec_h1 X ec_h3 P L i) (ec76338_5845_1_366 K ec_h0 ec_h1 P v L i) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @OAI.NumberTheory.Beal.ProbeCalculus.Read.left (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ X) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ @OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v)) (ec76338_5845_1_358 K ec_h0 ec_h1 X A P L) (ec76338_5845_1_360 K ec_h0 ec_h1 X ec_h2 P L) (ec76338_5845_1_357 K ec_h0 ec_h1 X ec_h3 P L) (ec76338_5845_1_365 K ec_h0 ec_h1 P v L) (ec76338_5845_1_366 K ec_h0 ec_h1 P v L) (ec76338_5845_1_367 K ec_h0 ec_h1 c P v L) (ec76338_5845_1_364 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_399 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (@instHAdd.{0} (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (ec76338_5845_1_390 K ec_h0 ec_h1 P L))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_400 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → Real → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @DFunLike.coe.{1, 1, 1} (@LinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring ec76338_5845_1_59 Real (@OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) Real.instAddCommMonoid (ec76338_5845_1_382 K ec_h0 ec_h1 P L) ec76338_5845_1_8 (ec76338_5845_1_370 K ec_h0 ec_h1 P L)) Real (fun (x : Real) ↦ @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L)) (ec76338_5845_1_388 K ec_h0 ec_h1 P L) (ec76338_5845_1_371 K ec_h0 ec_h1 P L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_401 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_400 K ec_h0 ec_h1 P L (ec76338_5845_1_351 K ec_h0 ec_h1 t c ε v)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_402 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_400 K ec_h0 ec_h1 P L (ec76338_5845_1_362 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_403 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_400 K ec_h0 ec_h1 P L (ec76338_5845_1_377 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_404 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_400 K ec_h0 ec_h1 P L (ec76338_5845_1_376 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c P ε v T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_405 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_400 K ec_h0 ec_h1 P L (ec76338_5845_1_383 K ec_h0 ec_h1 t c P v ι x D L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_406 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_399 K ec_h0 ec_h1 P L (ec76338_5845_1_389 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_407 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_400 K ec_h0 ec_h1 P L (ec76338_5845_1_385 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf v ι x D T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_408 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_399 K ec_h0 ec_h1 P L (ec76338_5845_1_391 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_409 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_399 K ec_h0 ec_h1 P L (ec76338_5845_1_402 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_410 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_399 K ec_h0 ec_h1 P L (ec76338_5845_1_403 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_411 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_408 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T L (ec76338_5845_1_397 K ec_h0 ec_h1 t c P v ι x D L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_412 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_406 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T L (ec76338_5845_1_401 K ec_h0 ec_h1 t c P ε v L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_413 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @Max.max.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (@SemilatticeSup.toMax.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (ec76338_5845_1_392 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v L)) (ec76338_5845_1_398 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_414 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_409 K ec_h0 ec_h1 X ec_h2 ec_h3 A P T L (ec76338_5845_1_401 K ec_h0 ec_h1 t c P ε v L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_415 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_413 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v T L (ec76338_5845_1_396 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P v L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_417 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.Beal.Band) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (ι : Type) (x : Fintype.{0} ι) (D : ι → OAI.NumberTheory.Beal.Band) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_410 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T L (ec76338_5845_1_405 K ec_h0 ec_h1 t c P v ι x D L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_418 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ @Bot.bot.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (@OrderBot.toBot.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (@Preorder.toLE.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (@PartialOrder.toPreorder.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (@SemilatticeSup.toPartialOrder.{1} (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L)) (ec76338_5845_1_392 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v L)))) (ec76338_5845_1_394 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v L))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_419 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → (ec_h2 : Finite.{1} X) → (ec_h3 : Nonempty.{1} X) → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) (ec76338_5845_1_355 K ec_h0 ec_h1 P L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) ↦ Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 (ec76338_5845_1_345 K ec_h0 ec_h1 v))) (ec76338_5845_1_372 K ec_h0 ec_h1 X A c P v L) (ec76338_5845_1_369 K ec_h0 ec_h1 X ec_h2 P v L) (ec76338_5845_1_368 K ec_h0 ec_h1 X ec_h3 P v L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_413 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v T L (ec76338_5845_1_418 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_420 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_393 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v L (ec76338_5845_1_419 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_421 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_399 K ec_h0 ec_h1 P L (ec76338_5845_1_420 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v T L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_422 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → OAI.NumberTheory.Beal.Cut → (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) → @OAI.NumberTheory.Beal.Asymptotic.{0} (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (ec76338_5845_1_340 K ec_h0 ec_h1 P) ec76338_5845_1_65 L) (ec76338_5845_1_347 K ec_h0 ec_h1 P L) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (ec76338_5845_1_209 K ec_h0 ec_h1 P) ec76338_5845_1_65) ↦ ec76338_5845_1_421 K ec_h0 ec_h1 X ec_h2 ec_h3 A c P v T L (ec76338_5845_1_401 K ec_h0 ec_h1 t c P ε v L)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_427 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec76338_5845_1_345 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_433 :
    (K : Type) → (ec_h0 : Field.{0} K) → @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0 → {X : Type} → Finite.{1} X → Nonempty.{1} X → {A : OAI.NumberTheory.Beal.Cone.Env X} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @ec76338_5845_1_196 K ec_h0 oracle

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_439 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_264 K ec_h0 ec_h1 X ec_h2 ec_h3 A P ε v T

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_440 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_270 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf T

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_441 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_295 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf ε v T

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_442 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → Real → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → (c : OAI.NumberTheory.Beal.Cut) → (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f → Real → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (f : X → @NumberField.RingOfIntegers.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (hf : @OAI.NumberTheory.Beal.Cone.Env.Typed X (@NumberField.RingOfIntegers.{0} K ec_h0) A (OAI.NumberTheory.Beal.Cut.I c) f) (ε : Real) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (T : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ ec76338_5845_1_294 K ec_h0 ec_h1 t X ec_h2 ec_h3 A c f P hf ε v T

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_445 :
    (K : Type) → (ec_h0 : Field.{0} K) → (n : Nat) → CommRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 n) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_5845_1_4 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_448 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat.Primes :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_47 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_449 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_63 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_450 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_95 K ec_h0 ec_h1 X ec_h2 ec_h3 A P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_452 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat.Primes :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_448 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_453 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_449 K ec_h0 ec_h1 P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_454 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (X : Type) → Finite.{1} X → Nonempty.{1} X → (A : OAI.NumberTheory.Beal.Cone.Env X) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (X : Type) (ec_h2 : Finite.{1} X) (ec_h3 : Nonempty.{1} X) (A : OAI.NumberTheory.Beal.Cone.Env X) (P : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) ↦ ec76338_5845_1_450 K ec_h0 ec_h1 X ec_h2 ec_h3 A P

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_458 :
    (K : Type) → (ec_h0 : Field.{0} K) → (X : Type) → OAI.NumberTheory.Beal.Cone.Env X → OAI.NumberTheory.Beal.Cut → (x : Nat) → OAI.NumberTheory.Beal.Cone.Env (Prod.{0, 0} X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (X : Type) (A : OAI.NumberTheory.Beal.Cone.Env X) (c : OAI.NumberTheory.Beal.Cut) (x : Nat) ↦ @OAI.NumberTheory.Beal.Cone.Env.prod X (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) A (ec76338_5845_1_25 c (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_459 :
    (K : Type) → (ec_h0 : Field.{0} K) → (x : Nat) → AddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (x : Nat) ↦ @AddGroupWithOne.toAddGroup.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) (@CommRing.toRing.{0} (@OAI.NumberTheory.Beal.ModO.{0} K ec_h0 x) (ec76338_5845_1_4 K ec_h0 x)))

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Lift
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Lifting the sensor mix. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open NumberField

/-! ## Reductions at one stage -/

def Codes (L : ScaledModel v κ) (k : L.ι) (x : L.B) (y : L.R k) : Prop :=
  x ∈ (L.lab k.1).S k.2 ∧ L.red k x = y

/-! ## Sensor polynomials -/

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Sensor_Reduction
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Residual capacity correction

 The reduction in residual capacity has
limiting value governed by the truncated geometric law. Key for the
multiplexed sensor fee.

The integrals in this file are of a *difference* (no single residual
need be integrable for the limiting measure).
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor.Trajectory

open MeasureTheory Set Profile Filter Topology

variable {N : ℕ} (z : Trajectory N) (γ : Fin (N+1) → ℝ)

def limiting (r : ℝ) : ℝ :=
  ∑ j, (region z.B j).indicator (fun r => γ j * r⁻¹) r

end OAI.NumberTheory.Beal.Sensor.Trajectory
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Reduction
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open Real Filter NumberField Module

variable {g : Rate}

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {c : Cost K}

section
variable (hp : Pricing c) (P : Setup K D)
include hp

def solo (n : ℕ) (t : ℝ) :=
  (P.packet (fun _ : Unit => P.leaf n)).taps 1 (fun _ => t)

end

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Reduce
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reducing the tests needed to construct a system

In order to construct a pricing system (`WindowPrice.System`), given a
candidate (`WindowPrice.Frame`), we only have to check the properties on
tests with **literal** taps: ordinary (finite residue) taps, without
sector masking.

We grow the mask of a residue tap with `WindowPrice.Unmask` and pay an exact
surcharge, and approximate exact taps by residue ones via the shadow
results.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}

section Grow

variable {J' T : Sector} (a : Tap K A) (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)

/-- Add a new noise atom to the value. -/
def grow : Tap K (A.prod (Env.atom T (ModO K a.m))) :=
  ⟨⟨a.cut.I, J', hi⟩, fun z => (modO_surjective (modO a.m (a.x z.1) + z.2)).choose,
    by
      intro x y e
      dsimp only
      rw [a.typed e.1, e.2 (s.right_le.trans hi)],
    a.m⟩

end Grow

def weight : Cmd K A → ℕ
  | .win _ _ => 0
  | .tap a => gaps a.cut.I a.cut.J + (if a.m = 0 then 1 else 0)

def fuel : Test K A →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => weight ch.1)

end OAI.NumberTheory.Beal.WindowPrice
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowProtocol_RMS
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N) [Finite X]

attribute [local instance] OAI.NumberTheory.Beal.WindowPrice.Mux.instFintype
def moment (w : Win K A) (σ : K →+* ℂ) :=
  𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2

def mass (w : Win K A) (σ : K →+* ℂ) :=
  (partsBound w.cut + exp (2*w.tau) * moment w σ) / exp (2*w.rms)

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowProtocol_Balance
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

variable [Fintype D]

def duesInf (κ : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * (κ * log ‖σ (P.win i).d‖)

open Filter Topology

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowProtocol_Main
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith Asymptotic Filter

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : System e} (Z : Zoom S)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)
variable {v : FinPlace K} {κ h : ℝ}
variable (hf : SensorFormula)
include hf

variable (hs : S.Valid)
include hs

/-- Baseline in a particular cold laboratory. -/
def bench (v : FinPlace K) (T : ℝ) : Asymptotic Z.U :=
  P.baseline 1 T (Z.coldLab v) (fun k => Z.b k)

end OAI.NumberTheory.Beal.Gauss.Zoom
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Descent
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global price, conditionally on the AH input

This is the ultralimit step of r:input. Choose price data over
successively larger totally imaginary number fields. Instead of an
enumeration we index by a directed set of fields; Stage construction
adapted with modifications from `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`
(its private `Stage`).

At each sufficiently large stage, test a fixed tensor over a fixed
number field, and choose samples for places **above** that field by
the finite descent theorem. Their valuations on the algebraic
closure, pointwise, make sense eventually and even stabilize along
the ultrafilter (only finitely many possible values for each field
element). This lets us get samples in the limit valued on all of the
algebraic closure. We get the inequality by just passing to the
limit, all sums being finite.

`Price.LocalProductFormula.global` is the resulting existence theorem.
-/

noncomputable section

/-!
## Finite descent of the product formula property

If the product formula holds over a number field, then we can also test it on tensors
over any subfield at finite places *downstairs*: we get thermal samples
on the original field extending each base place and satisfying the
estimate with the weights for the subfield.

This is the descent step of r:input. Weight compatibility and
normalizations are from the Place library. The archimedean term is
exactly invariant (also for real places becoming complex). For finite
places we keep, on each fiber, the sample with largest price for the
test tensor.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith NumberField

variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]

namespace Price

def logArch (T : X → K) : Place K → ℝ
  | .inf v => Real.log (archEu v T)
  | .fin _ => 0

end Price

end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Global model -/
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Wire
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Envelope_Close
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

variable (v : Profile) {X I : Type} [Fintype I]

variable [Finite X]

lemma direct_fee {s : Finset Plane} {L : Layout Plane X} {T : I → X → ℂ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (h : Profile.Block s L T) :
    fee v L (∑ i, T i) = soft (v.overhead s) (fun i => fee v L (T i)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [fee_empty]
  rcases (v.overhead_nn s).lt_or_eq with hw | hw
  · apply scaleBot_injective (inv_ne_zero hw.ne')
    apply expBot_injective
    rw [expBot_soft hw.ne']
    simpa only [exp_scaleBot (inv_pos.mpr hw), exp_fee] using v.direct h hs hL hw
  rw [← hw, soft_zero]
  apply le_antisymm
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [fee_zero]
    obtain ⟨i, hi⟩ := v.sum hL T
    refine le_trans ?_ (Finset.le_sup (f := fun i => fee v L (T i)) (Finset.mem_univ i))
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    simpa [← hw] using hi
  · -- Restrict to a single summand.
    refine Finset.sup_le fun i _ => ?_
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    have hm := v.mono (h.extract hs hL hL (fun _ : Unit => i)
      (Function.injective_of_subsingleton _) (fun _ => L.res_refl _))
    simpa only [v.mul, v.sh_eq_exp, ← hw, zero_mul, Real.rpow_zero, mul_one] using hm

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Height_Obstruction
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

variable {s}

/-! ## Complexity of the local check -/

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

/-! ## Global cable compatibility -/

def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end


