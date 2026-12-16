-- Prove2me | Definitions.hex_18.hex_b9.Def_OAIQ844VE058
-- name    : OAIQ844VE058
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:05:15.065534+00:00
-- url     : https://prove2.me/theorems/18b9ca82-8aec-510b-8706-425052777109
-- title:
--   Definitions bundle OAIQ844VE058 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 414 declarations of OpenAI's Lean: 356 definitions, 1 inductive type or structure and 57 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_653`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_189`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_19`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_195`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_210`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_212`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_218`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_22`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_24`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_242`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_256`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_263`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_266`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_274`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_282`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_290`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_293`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_294`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_298`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_30`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_300`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_308`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_31`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_314`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_319`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_322`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_324`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_33`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_332`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_335`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_34`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_340`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1669_1_349` and 317 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Jacobian_AmbientJets`, `EffectiveVojta_Jacobian_ArchimedeanGain`, `EffectiveVojta_Jacobian_ChartCertificate`, `EffectiveVojta_Jacobian_ChartComplexity`, `EffectiveVojta_Jacobian_GluingSeed`, `EffectiveVojta_Jacobian_LabelBounds`, `EffectiveVojta_Jacobian_LabelLifts`, `EffectiveVojta_Jacobian_SingleTargetGluing`, `EffectiveVojta_Jacobian_TargetLabel`, `EffectiveVojta_Jacobian_WittJets`, `EffectiveVojta_Jacobian_WittLengthThreshold`, `Transcendence_Arith_Scl_Rules`, `Vojta_Geometry_Jacobian_WittRetraction`, `Vojta_Geometry_WittTransition_ChartModels`, `Vojta_Geometry_WittTransition_JacobianPolynomial`.
--
--   **Imports.** It imports the bundles `OAIQ844VE023`, `OAIQ844VE027`, `OAIQ844VE028`, `OAIQ844VE029`, `OAIQ844VE030` and `OAIQ844VE031` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE085`, `OAIQ844VE086`, `OAIQ844VE087`, `OAIQ844VE088`, `OAIQ844VE089`, `OAIQ844VE090`, `OAIQ844VE091`, `OAIQ844VE092`, `OAIQ844VE093`, `OAIQ844VE094`, `OAIQ844VE095`, `OAIQ844VE097` and `OAIQ844VE098`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6f.hex_3b.Def_OAIQ844VE023
import Definitions.hex_a4.hex_37.Def_OAIQ844VE027
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_70.hex_1f.Def_OAIQ844VE029
import Definitions.hex_7e.hex_c1.Def_OAIQ844VE030
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_WittRetraction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} {p s : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "P" => WP σ s k

def jetIdeal (z : σ → W p s k) (b : ℝ) : Ideal P where
  carrier := {g | Jet z b g 0}
  zero_mem' := Jet.refl _
  add_mem' {g h} hg hh := by
    change Jet _ _ _ _
    simpa only [add_zero] using Jet.add hg hh
  smul_mem' r _ hg := by
    change Jet _ _ _ _
    simpa only [smul_eq_mul, mul_zero] using Jet.mul_left hg r

/-- Test identities on the jet neighborhood. -/
lemma jet_test {z : σ → W p s k} {b : ℝ} {F G : P}
    (h : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra k T] (x : σ → W p s T),
      (∀ g₁ g₂ : P, Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂) →
      waeval x F = waeval x G) : Jet z b F G := by
  let T := P ⧸ jetIdeal z b
  let π : P →ₐ[k] T := Ideal.Quotient.mkₐ k _
  have hπ {f g} : π f = π g ↔ Jet z b f g :=
    Ideal.Quotient.eq.trans Jet.sub_zero_iff
  apply hπ.mp
  cases subsingleton_or_nontrivial T
  · exact Subsingleton.elim ..
  have := CharP.of_ringHom_of_ne_zero (algebraMap k T) p (Fact.out : p.Prime).ne_zero
  rw [algHom_eq_waeval p π, algHom_eq_waeval p π G]
  exact h T _ fun g₁ g₂ hg => by rw [← algHom_eq_waeval, ← algHom_eq_waeval]; exact hπ.mpr hg

/-! ## Taylor through weight b with cleared scalar denominator -/

lemma scale {T : Type} [CommRing T] [Algebra k T]
    (m : σ × Fin s →₀ ℕ) (a : T) (y : σ → W p s T) :
    waeval (fun i => W.teich a * y i) (monomial m (1 : k)) =
      a ^ wtNat p m * waeval y (monomial m (1 : k)) := by
  rw [waeval_monomial, waeval_monomial, map_one, one_mul, one_mul]
  simp only [W.slot_teich_mul, mul_pow, Finset.prod_mul_distrib, Finsupp.prod, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  simp [wtNat, Finsupp.weight_apply, Finsupp.sum, mul_comm]

/-- Through weight b in e/Teich(d), clearing d to the floor b. -/
def cut (f : P) (d : P) (e : σ → W p s P) (b : ℝ) : P :=
  ∑ m ∈ invSupport p f, if wtNat p m ≤ ⌊b⌋₊ then
    invDeriv p m f * (d ^ (⌊b⌋₊ - wtNat p m) * waeval e (monomial m (1 : k)))
    else 0

lemma eval_cut (f d : P) (e : σ → W p s P) (b : ℝ) {z : σ → W p s k}
    (he : ∀ i, WLow (wt p) 1 (W.map (shift z) (e i)))
    {T : Type} [CommRing T] [Algebra k T] (x : σ → W p s T)
    (hx : ∀ g₁ g₂ : P, Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂)
    {a : T} (ha : waeval x d * a = 1) :
    waeval x (cut f d e b) =
      waeval x d ^ ⌊b⌋₊ *
        waeval (x + fun i => W.teich a * W.map (waeval x) (e i)) f := by
  rw [cut, map_sum, waeval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [scale, ← algHom_waeval]
  split
  · rename_i hm
    have h : waeval x d ^ ⌊b⌋₊ * a ^ wtNat p m = waeval x d ^ (⌊b⌋₊ - wtNat p m) := by
      nth_rw 1 [← Nat.sub_add_cancel hm]; rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
    rw [map_mul, map_mul, map_pow, ← h]; ac_rfl
  · rename_i hm
    have hw : b < Finsupp.weight (wt p) m := by
      rw [← cast_wtNat]
      exact lt_of_not_ge fun h => hm (Nat.le_floor h)
    have hj : Jet z b (waeval e (monomial m (1 : k))) 0 := by
      rw [Jet, sub_zero, algHom_waeval]
      exact ((Low.monomial le_rfl).waeval_wt he).high hw
    rw [hx _ 0 hj, map_zero, mul_zero, mul_zero, mul_zero]

/-! ## Integer correction polynomials -/

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittJets
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Additional Witt jet calculus

Reindex Witt rows and pull jets back; and record a convenient Frobenius
jet identity at a label.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ τ R : Type*} [CommRing R] {p s : ℕ}

-- Reindexing also commutes with evaluation over arbitrary coefficient rings.
lemma waeval_reindex {S : Type*} [CommRing S] [Algebra R S]
    (j : σ → τ) (z : τ → W p s S) (f : WP σ s R) :
    waeval z (rename (Prod.map j id) f) = waeval (z ∘ j) f :=
  aeval_rename ..

variable [Fact p.Prime]

lemma shift_rename (j : σ → τ) (z : τ → W p s R) (f : WP σ s R) :
    shift z (rename (Prod.map j id) f) = rename (Prod.map j id) (shift (z ∘ j) f) := by
  rw [shift, waeval_reindex, shift, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, Function.comp_apply]
  congr 1 <;> ext <;> simp

lemma jet_rename (j : σ → τ) {z : τ → W p s R} {d : ℝ} {f g : WP σ s R}
    (h : Jet (z ∘ j) d f g) :
    Jet z d (rename (Prod.map j id) f) (rename (Prod.map j id) g) := by
  rw [Jet, ← map_sub, shift_rename]
  exact h.high.rename (fun _ => le_rfl)

variable (p) in
lemma invDeriv_rename {j : σ → τ} (hj : Function.Injective j)
    (α : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p (α.mapDomain (Prod.map j id)) (rename (Prod.map j id) f) =
    rename (Prod.map j id) (invDeriv p α f) := by
  let S := WP τ s R
  let z : τ → W p s S := wx
  have test {f g : WP τ s R}
      (h : waeval z (map (algebraMap R S) f) = waeval z (map (algebraMap R S) g)) : f = g := by
    rw [waeval, aeval_map_algebraMap, aeval_map_algebraMap] at h
    rw [← waeval_wx (p := p) f, ← waeval_wx (p := p) g]
    exact h
  apply test
  rw [map_invDeriv, map_rename, map_rename, map_invDeriv, waeval_reindex,
    waeval_invDeriv_self, shift_rename, waeval_invDeriv_self]
  exact coeff_rename_mapDomain _ (hj.prodMap Function.injective_id) _ α

lemma jet_value {z : σ → W p s (ZMod p)} {f : WP σ s (ZMod p)} {n : ℤ}
    (hn : waeval z f = n) {b : ℝ} {m : ℕ} (hb : b < (p ^ m : ℕ)) :
    Jet z b (f ^ (p ^ m)) n := by
  have eq : (n : WP σ s (ZMod p)) ^ (p ^ m) = n := by
    rw [← iterateFrobenius_def, map_intCast]
  rw [← eq, ← Jet.sub_zero_iff, ← sub_pow_char_pow]
  exact jet_pow_zero (by rw [map_sub, hn, map_intCast, sub_self]) hb

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_JacobianPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.ABC.Witt

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Existence of the chart representative. `Z` is a denominator, `N` the numerator tuple. -/
def ChartRep (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)
    (δ : ℝ) (D : ℕ) {m p : ℕ} [Fact p.Prime]
    (F : WP I (m + 1) (ZMod p)) : Prop :=
  ∃ f : WP (I ⊕ I) (m + 1) (ZMod p),
    (∀ i j, (Sum.inl i, j) ∈ f.vars → j = 0) ∧
    Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * D) f ∧
    (∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * D) f) ∧
    ∀ (R : Type) [CommRing R] [CharP R p] [Algebra (ZMod p) R]
      (x y : I → W p (m + 1) R),
      IsUnit (W.base (MvPolynomial.aeval x Z)) →
      (∀ i, MvPolynomial.aeval x (N i) = MvPolynomial.aeval x Z * y i) →
      (W.base (MvPolynomial.aeval x Z)) ^ (2 * Fintype.card I * D) *
        waeval (Sum.elim x y) f =
      (W.base (MvPolynomial.aeval x (clearedJacobian Z N))) ^ D *
        waeval x F

/-- Existence with all the requested chart representatives, in length m+1 at scale D. -/
def HasChartPoly {A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)
    (δ : ℝ) (m D p : ℕ) [Fact p.Prime] : Prop :=
  ∃ F : WP I (m + 1) (ZMod p), F ≠ 0 ∧ Deg (wt p) (((Fintype.card I : ℝ) + 1) * D) F ∧
    ∀ a, ChartRep Z (N a) δ D F

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_AmbientJets
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ambient jet representatives on each chart

Write `P = p ^ m` for Witt length `m + 1`. Homogenization handles
nonintegral chart coordinates. Taylor truncation retracts the ambient
Witt space onto the chart through weight `P`.

On the jet through weight `3P/4`, the Jacobian factors behave as
scalars because they occur to the power `P`. This gives scaled
representatives with controlled degree for invariant derivatives
of low weight through weight `P/2`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {p m T : ℕ} [Fact p.Prime]

lemma sum_weight {σ ι R : Type} [CommSemiring R] {f : MvPolynomial σ R}
    {v : ι → σ → ℝ} {b : ι → ℝ} (h : ∀ i, Deg (v i) (b i) f) (t : Finset ι) :
    Deg (∑ i ∈ t, v i) (∑ i ∈ t, b i) f := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro μ _
    exact (weight_zero μ).le
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add_weight ih

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

namespace Scale

theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

end Scale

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

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size bounds for the labels

Uniform polynomial bounds in the Witt length control the log sizes of
the auxiliary coordinates. The same estimate applies to the target
and to lifts at a smaller scale.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open Real (exp log)

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

variable {C}

namespace Bounds

variable (h : C.Bounds n r) {x : I → ℤ}
include h

variable [DecidableEq I]

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_110 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_165 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec70991_6921_1_110 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_166 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 2) y) :=
  ec70991_6921_1_110 (nat_lit 2)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_213 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec70991_6921_1_140) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_6921_1_140 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_6921_1_140 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3400) ec70991_6921_1_140 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_6921_1_140 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec70991_6921_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_235 :
    ∀ (y : Real), @LE.le.{0} Real Real.instLE ec70991_6921_1_155 y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ec70991_6921_1_155 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_6921_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_308 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70991_6921_1_219) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_219 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_219 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec70991_6921_1_219 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_219 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec70991_6921_1_219

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_488 :
    @LE.le.{0} Real Real.instLE ec70991_6921_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70991_6921_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_490 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_715 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec70991_6921_1_150 (ec70991_6921_1_584 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast ec70991_6921_1_150) (@Nat.cast.{0} Real Real.instNatCast (ec70991_6921_1_584 I ec_h0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add ec70991_6921_1_150 (ec70991_6921_1_584 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_776 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec70991_6921_1_259 (ec70991_6921_1_156 I ec_h0)) (ec70991_6921_1_156 I ec_h0) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec70991_6921_1_259 (ec70991_6921_1_156 I ec_h0) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec70991_6921_1_130)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1019 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70991_6921_1_899 I ec_h0)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70991_6921_1_899 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec70991_6921_1_899 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_165 (ec70991_6921_1_899 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1253 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_648 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_723 I ec_h0)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec70991_6921_1_648 I ec_h0) (ec70991_6921_1_723 I ec_h0) (ec70991_6921_1_294 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1335 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec70991_6921_1_723 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec70991_6921_1_156 I ec_h0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec70991_6921_1_723 I ec_h0) (ec70991_6921_1_156 I ec_h0) Bool.false (nat_lit 2) (nat_lit 0) (ec70991_6921_1_776 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1433 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_156 I ec_h0) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_723 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_156 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec70991_6921_1_723 I ec_h0) (ec70991_6921_1_156 I ec_h0) Bool.false (nat_lit 2) (nat_lit 1) (ec70991_6921_1_776 I ec_h0) (@Eq.refl.{1} Bool Bool.true)).1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3755 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec70991_6921_1_150 (ec70991_6921_1_584 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast ec70991_6921_1_150) (@Nat.cast.{0} Real Real.instNatCast (ec70991_6921_1_584 I ec_h0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_715 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3773 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70991_6921_1_899 I ec_h0)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70991_6921_1_899 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec70991_6921_1_899 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1019 I ec_h0

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetLabel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The target label

Choose the auxiliary t tuple so that the linear combination of the
Jacobian powers divides them all.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open Finset

-- Reduce Bézout coefficients mod any nonzero entry and use the entry
-- itself to take care of the error.
lemma bezout {I : Type} [Fintype I] {f : I → ℤ} {r : ℝ}
    {a : I} (ha : f a ≠ 0) (hr : 0 ≤ r) (hf : ∀ i, Short r (f i)) :
    ∃ t : I → ℤ, (∀ i, Short (Fintype.card I + (r + r) + 1 + 1) (t i)) ∧
      ∀ i, (∑ j, t j * f j) ∣ f i := by
  classical
  obtain ⟨g, hg⟩ := gcd_eq_sum_mul univ f
  have bs : Short r (univ.gcd f) := by
    obtain ⟨z, hz⟩ := gcd_dvd (f := f) (mem_univ a)
    apply cancel_short (right_ne_zero_of_mul (hz ▸ ha))
    rw [mul_comm, ← hz]
    exact hf _
  let u i := g i % f a
  have bu i : Short r (u i) := by
    refine le_trans ?_ (hf a)
    rw [Int.norm_eq_abs, Int.norm_eq_abs]
    have h : |u i| ≤ |f a| := by
      rw [abs_of_nonneg (Int.emod_nonneg _ ha), ← Int.natCast_natAbs]
      exact (Int.emod_lt _ ha).le
    exact_mod_cast h
  obtain ⟨c, hc⟩ : f a ∣ (∑ i, u i * f i) - univ.gcd f := by
    rw [hg, ← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [mul_comm (f i), ← sub_mul]
    exact dvd_mul_of_dvd_left Int.dvd_emod_sub_self _
  have hb : r ≤ Fintype.card I + (r + r) := by linarith only [hr]
  have bc : Short (Fintype.card I + (r + r) + 1) c := by
    apply cancel_short ha
    rw [← hc]
    exact (Short.sum (fun i => (bu i).mul (hf i))).sub (bs.mono hb)
  refine ⟨fun i => u i - if i = a then c else 0, fun i => ?_, fun i => ?_⟩
  · refine ((bu i).mono (hb.trans (le_add_of_nonneg_right zero_le_one))).sub ?_
    split
    · exact bc
    · rw [Short, norm_zero]
      positivity
  · simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [mul_comm c, ← hc, sub_sub_cancel]
    exact gcd_dvd (mem_univ _)

open MvPolynomial

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_88 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_360 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain at infinity

The product formula for the common divisor of the Jacobian powers
gives a strict weighted degree inequality if the volume estimate fails.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Transcendence.Arith Gauge
open Real (log)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_169 :
    ∀ (m n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_218 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  ec1702_3440_1_169 (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_296 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 3) y) :=
  ec1702_3440_1_218 (nat_lit 3)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_300 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec1702_3440_1_218 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_301 :
    ∀ (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) y) :=
  ec1702_3440_1_218 (nat_lit 64)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_355 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec1702_3440_1_306 (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec1702_3440_1_306 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_384 :
    ∀ (y : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) ec1702_3440_1_306 y) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_306 y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_459 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec1702_3440_1_306) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule n ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_870 :
    @LE.le.{0} Real Real.instLE ec1702_3440_1_493 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec1702_3440_1_493 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_894 :
    @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_493 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec1702_3440_1_493 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_899 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1019 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1338 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec1702_3440_1_221 (ec1702_3440_1_1135 I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast ec1702_3440_1_221) (@Nat.cast.{0} Real Real.instNatCast (ec1702_3440_1_1135 I ec_h0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add ec1702_3440_1_221 (ec1702_3440_1_1135 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1424 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1315 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1315 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1315 n) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1315 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1315 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1315 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1315 n) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1315 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1315 n) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1315 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1315 n)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec1702_3440_1_1315 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1315 n)))))))))))))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true n (ec1702_3440_1_1315 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1776 :
    ∀ (n y : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec1702_3440_1_1722 n) y) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1722 n) y) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec1702_3440_1_1722 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1968 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) ec1702_3440_1_306 (ec1702_3440_1_1722 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_306 (ec1702_3440_1_1722 n)) :=
  fun (n : Real) ↦ ec1702_3440_1_384 (ec1702_3440_1_1722 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2913 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec1702_3440_1_1722 n) (ec1702_3440_1_2008 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1722 n) (ec1702_3440_1_2008 n)) :=
  fun (n : Real) ↦ ec1702_3440_1_1776 n (ec1702_3440_1_2008 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3080 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec1702_3440_1_1771 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec1702_3440_1_1315 n))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec1702_3440_1_1771 n) (ec1702_3440_1_1315 n) Bool.false (nat_lit 1) (nat_lit 0) (ec1702_3440_1_355 (ec1702_3440_1_1315 n) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3116 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec1702_3440_1_1722 n) (ec1702_3440_1_2562 I ec_h0 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1722 n) (ec1702_3440_1_2562 I ec_h0 n)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_1776 n (ec1702_3440_1_2562 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3564 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_1315 n) (ec1702_3440_1_1771 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec1702_3440_1_1771 n) (ec1702_3440_1_1315 n) (ec1702_3440_1_3080 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3860 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1771 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1315 n) (ec1702_3440_1_1771 n) (ec1702_3440_1_1705 n) (ec1702_3440_1_3564 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4477 :
    ∀ (n : Real), @Eq.{1} Real (ec1702_3440_1_2008 n) (ec1702_3440_1_1598 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist n (ec1702_3440_1_1771 n) (ec1702_3440_1_1315 n) (ec1702_3440_1_2008 n) (ec1702_3440_1_1598 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_451 n (ec1702_3440_1_1771 n)) (ec1702_3440_1_2008 n) (ec1702_3440_1_2389 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge n (ec1702_3440_1_1771 n) (ec1702_3440_1_1043 n) (ec1702_3440_1_2153 n) (ec1702_3440_1_2389 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single n) (ec1702_3440_1_1805 n) (ec1702_3440_1_436 n (ec1702_3440_1_2153 n) (ec1702_3440_1_2153 n) (ec1702_3440_1_2227 n))) (ec1702_3440_1_4035 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_1598 n)) (ec1702_3440_1_3080 n)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ChartModels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading the coefficient list

We plan to apply `ImplicitWittTransition` to rational coordinate changes, using the coefficient
field `Frac ((ZMod p)[x])`, with an appropriate finite set of cost generators. Here we
prepare those generators (including the entries for a Gaussian reduction). We need
uniformity of constants as p grows, so work first with fractions over the integers,
specializing all data at large p.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

section clearing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

omit [Fintype I] [DecidableEq I] in
open scoped Pointwise in
lemma clears_of_gens [NoZeroDivisors R] (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) (q : R) (hq : q ≠ 0)
    (h : ∀ a ∈ insert 1 (G : Set R), ∃ P, u P = q * a ∧ P.totalDegree ≤ d) :
    Clears u G d := by
  have prod (n : ℕ) (a) (ha : a ∈ (insert 1 (G : Set R)) ^ n) :
      ∃ P, u P = q ^ n * a ∧ P.totalDegree ≤ d * n := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero, Set.mem_one] at ha
      exact ⟨1, by simp [ha], by simp⟩
    | succ n ih =>
      rw [pow_succ] at ha
      obtain ⟨x, hx, y, hy, rfl⟩ := ha
      obtain ⟨P, hu, hd⟩ := ih x hx
      obtain ⟨P', hu', hd'⟩ := h y hy
      refine ⟨P * P', ?_, ?_⟩
      · rw [map_mul, hu, hu', mul_mul_mul_comm, pow_succ]
      · rw [Nat.mul_succ]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  intro t ht
  refine ⟨q ^ ⌊t⌋₊, pow_ne_zero _ hq, ?_⟩
  have le : cost k G t ≤
      ((restrictTotalDegree I k (d * ⌊t⌋₊)).map u.toLinearMap).comap
        (LinearMap.mulLeft k (q ^ ⌊t⌋₊)) := by
    rw [cost_eq_pow ht, Submodule.span_pow, Submodule.span_le]
    rintro a ha
    obtain ⟨P, hu, hd⟩ := prod _ a ha
    exact ⟨P, (mem_restrictTotalDegree ..).mpr hd, hu⟩
  intro a ha
  obtain ⟨P, hd, hu⟩ := le ha
  replace hd := (mem_restrictTotalDegree I (d * ⌊t⌋₊) P).mp hd
  exact ⟨P, hu, (Nat.cast_le.mpr hd).trans
    (by rw [Nat.cast_mul]; gcongr; exact Nat.floor_le ht)⟩

end clearing

open Filter

open scoped nonZeroDivisors

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartComplexity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chart generators of bounded degree

Gaussian elimination gives short factorizations into elementary matrices.
Each step contributes at most two fractional generators and increases
the bound on numerator and denominator degrees by a factor of three.
The product of the denominators clears the whole family of generators.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
  {u : MvPolynomial I k →ₐ[k] K} {d e : ℕ}

/-! ## Low-degree fractions -/

/-! ## Bounded generators -/

variable {c c' : ℕ} {b : ℝ}

namespace HasBoundedGenerators

variable {P P' : Finset K → Prop}

lemma exists_clearing (h : HasBoundedGenerators u d c P) : ∃ G, G.card ≤ c ∧ Clears u G (c * d) ∧ P G := by
  obtain ⟨s, hl, hs, hP⟩ := h
  obtain ⟨q, hne, hd, hp⟩ := BoundedFraction.common hs
  have hle := Nat.mul_le_mul_right d hl
  refine ⟨s, hl, clears_of_gens _ _ _ _ hne ?_, hP _ (by rfl)⟩
  rintro x (rfl | hx)
  · exact ⟨q, (mul_one _).symm, hd.trans hle⟩
  · obtain ⟨p, he, hd⟩ := hp x hx
    exact ⟨p, he, hd.trans hle⟩

end HasBoundedGenerators

/-! ## Degree growth under elementary row operations -/

/-! ## Putting the charts together -/

open Filter

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec76064_1669_1_6

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec76064_1669_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_2

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76064_1669_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec76064_1669_1_11

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) ec76064_1669_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76064_1669_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec76064_1669_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1669_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec76064_1669_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_1669_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec76064_1669_1_31

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec76064_1669_1_36

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76064_1669_1_35

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) ec76064_1669_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec76064_1669_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1669_1_41

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_1669_1_45

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec76064_1669_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1669_1_83

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_86

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76064_1669_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_139

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1759199644876800))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec76064_1669_1_21 ec76064_1669_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_159

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_183

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_218

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_242

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_256

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_263

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_266

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_290 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1669_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec76064_1669_1_13 ec76064_1669_1_29 ec76064_1669_1_167

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_293 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec76064_1669_1_258 L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_274

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_282

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_300 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (L : Nat) ↦ ec76064_1669_1_21 (ec76064_1669_1_258 L) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_308 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_298

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_294

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec76064_1669_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) ec76064_1669_1_6 ec76064_1669_1_108 ec76064_1669_1_173

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_308

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)) :=
  ec76064_1669_1_17 ec76064_1669_1_291 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) (nat_lit 1) ec76064_1669_1_291 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15528748))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_322

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_340

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_358 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1669_1_20) :=
  fun (L : Nat) ↦ ec76064_1669_1_42 (ec76064_1669_1_28 L) (ec76064_1669_1_300 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_360 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_1669_1_8) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec76064_1669_1_8 (ec76064_1669_1_28 L) (ec76064_1669_1_293 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_366 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1669_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec76064_1669_1_41 ec76064_1669_1_26 ec76064_1669_1_290

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_377 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76064_1669_1_19) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec76064_1669_1_19 (ec76064_1669_1_258 L) ec76064_1669_1_178

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_367

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76064_1669_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec76064_1669_1_22 ec76064_1669_1_276 ec76064_1669_1_158

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_404 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) ec76064_1669_1_16) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) ec76064_1669_1_16 (ec76064_1669_1_289 B) ec76064_1669_1_164

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_406 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_2 ec76064_1669_1_52 ec76064_1669_1_335

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec76064_1669_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec76064_1669_1_24 ec76064_1669_1_296 ec76064_1669_1_162

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_409 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec76064_1669_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec76064_1669_1_4 ec76064_1669_1_296 ec76064_1669_1_171

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_410 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec76064_1669_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec76064_1669_1_14 ec76064_1669_1_296 ec76064_1669_1_189

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec76064_1669_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec76064_1669_1_11 ec76064_1669_1_296 ec76064_1669_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_414 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1669_1_23) :=
  ec76064_1669_1_48 ec76064_1669_1_291 ec76064_1669_1_169

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1669_1_23) :=
  ec76064_1669_1_48 ec76064_1669_1_52 ec76064_1669_1_332

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_395

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1669_1_20) :=
  ec76064_1669_1_42 ec76064_1669_1_296 ec76064_1669_1_210

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_416

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_1669_1_39 ec76064_1669_1_400

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_441 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76064_1669_1_35) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec76064_1669_1_35 (ec76064_1669_1_28 L) (ec76064_1669_1_377 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_452 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1669_1_83) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec76064_1669_1_83 ec76064_1669_1_25 ec76064_1669_1_366

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_453 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec76064_1669_1_44 ec76064_1669_1_407

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_454 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec76064_1669_1_33 ec76064_1669_1_409

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_456 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1669_1_43) :=
  fun (L : Nat) ↦ ec76064_1669_1_89 ec76064_1669_1_109 (ec76064_1669_1_358 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_464 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_1669_1_45) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec76064_1669_1_45 ec76064_1669_1_109 (ec76064_1669_1_360 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_465 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) ec76064_1669_1_37) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) ec76064_1669_1_37 (ec76064_1669_1_15 B) (ec76064_1669_1_404 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_473 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1669_1_47) :=
  fun (B : Real) ↦ ec76064_1669_1_80 (ec76064_1669_1_15 B) ec76064_1669_1_414

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_475 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec76064_1669_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec76064_1669_1_36 ec76064_1669_1_25 ec76064_1669_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_476 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1669_1_47) :=
  ec76064_1669_1_80 ec76064_1669_1_29 ec76064_1669_1_415

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_477 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec76064_1669_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec76064_1669_1_40 ec76064_1669_1_26 ec76064_1669_1_410

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_491 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec76064_1669_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) ec76064_1669_1_31 ec76064_1669_1_296 ec76064_1669_1_319

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_501 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Nat) ↦ ec76064_1669_1_121 (ec76064_1669_1_456 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_503 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_1669_1_85 (ec76064_1669_1_464 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_516 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55968) ec76064_1669_1_81 (ec76064_1669_1_465 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_523 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec76064_1669_1_133 ec76064_1669_1_452

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_531 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec76064_1669_1_119 (ec76064_1669_1_473 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_544 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec76064_1669_1_82 ec76064_1669_1_477

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_546 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec76064_1669_1_74 ec76064_1669_1_475

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_554 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_9) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_9 (ec76064_1669_1_430 L) ec76064_1669_1_195

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_556 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec76064_1669_1_119 ec76064_1669_1_476

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_571 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec76064_1669_1_79) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec76064_1669_1_79 ec76064_1669_1_109 (ec76064_1669_1_441 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_580 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1669_1_43) :=
  fun (L : Nat) ↦ ec76064_1669_1_89 (ec76064_1669_1_272 L) ec76064_1669_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_34 ec76064_1669_1_296 ec76064_1669_1_406

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_605 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec76064_1669_1_141 (ec76064_1669_1_571 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_608 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Nat) ↦ ec76064_1669_1_121 (ec76064_1669_1_580 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_627 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_86) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_86 ec76064_1669_1_29 ec76064_1669_1_583

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_634 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) ec76064_1669_1_67) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) ec76064_1669_1_67 (ec76064_1669_1_289 B) ec76064_1669_1_491

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_641 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_30) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_30 ec76064_1669_1_296 (ec76064_1669_1_554 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_651 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118600) ec76064_1669_1_122 (ec76064_1669_1_634 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_659 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_139) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_139 ec76064_1669_1_26 ec76064_1669_1_627

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_673 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_183) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_183 (ec76064_1669_1_58 L) ec76064_1669_1_659

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_692 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_68) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_68 (ec76064_1669_1_380 L) (ec76064_1669_1_641 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_707 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_218) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_218 (ec76064_1669_1_272 L) (ec76064_1669_1_673 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_724 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_113) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_113 (ec76064_1669_1_448 L) (ec76064_1669_1_692 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_725 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_242) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_242 (ec76064_1669_1_289 B) (ec76064_1669_1_707 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_732 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_263) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_263 (ec76064_1669_1_15 B) (ec76064_1669_1_725 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_734 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_159) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_159 (ec76064_1669_1_355 L) (ec76064_1669_1_724 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_749 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_274) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_274 (ec76064_1669_1_364 L) (ec76064_1669_1_732 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_750 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_212) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_212 (ec76064_1669_1_297 B) (ec76064_1669_1_734 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_755 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_256) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_256 (ec76064_1669_1_271 B) (ec76064_1669_1_750 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_757 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_294) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_294 (ec76064_1669_1_288 L) (ec76064_1669_1_749 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_762 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15528748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15528748) ec76064_1669_1_314) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15528748) ec76064_1669_1_314 ec76064_1669_1_25 (ec76064_1669_1_757 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_763 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_266) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_266 (ec76064_1669_1_289 B) (ec76064_1669_1_755 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_767 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15528748) ec76064_1669_1_324 (ec76064_1669_1_762 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_778 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_282) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_282 (ec76064_1669_1_15 B) (ec76064_1669_1_763 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_788 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_298) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_298 (ec76064_1669_1_638 L) (ec76064_1669_1_778 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_792 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_308) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_308 (ec76064_1669_1_631 L) (ec76064_1669_1_788 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_795 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_322) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_322 (ec76064_1669_1_517 L) (ec76064_1669_1_792 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_796 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_340) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_340 (ec76064_1669_1_309 L) (ec76064_1669_1_795 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_799 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_349) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_349 (ec76064_1669_1_525 L) (ec76064_1669_1_796 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_801 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_367) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_367 (ec76064_1669_1_499 L) (ec76064_1669_1_799 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_802 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_386) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_386 (ec76064_1669_1_305 L) (ec76064_1669_1_801 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_803 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_395) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_395 (ec76064_1669_1_58 L) (ec76064_1669_1_802 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_804 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1759199644876800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1759199644876800) ec76064_1669_1_416) :=
  fun (L : Nat) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1759199644876800) ec76064_1669_1_416 (ec76064_1669_1_272 L) (ec76064_1669_1_803 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_810 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (L : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 199962525716) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064652) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324272384) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34416) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) ec76064_1803_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1803_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) ec76064_1803_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) ec76064_1803_1_3

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) ec76064_1803_1_41

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) ec76064_1803_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec76064_1803_1_15

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec76064_1803_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) ec76064_1803_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) ec76064_1803_1_0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324272384) ec76064_1803_1_26

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) ec76064_1803_1_40

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1803_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) ec76064_1803_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) ec76064_1803_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34416) ec76064_1803_1_37

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_2

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_68 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) ec76064_1803_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) ec76064_1803_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) ec76064_1803_1_41

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec76064_1803_1_27

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) ec76064_1803_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) ec76064_1803_1_11

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_80 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_1803_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1803_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76064_1803_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) ec76064_1803_1_10

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1803_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) ec76064_1803_1_77

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) ec76064_1803_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_74

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1803_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1803_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) ec76064_1803_1_60

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) ec76064_1803_1_62

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) ec76064_1803_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) ec76064_1803_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) ec76064_1803_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_152 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) ec76064_1803_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_154 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1803_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1803_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) ec76064_1803_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_123

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1803_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1803_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_272 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_122

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103160) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103160))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_272

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324272384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324272384) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324272384) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 324272384))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_309 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4652) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4652))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34416) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34416) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34416))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 360))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064652) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064652) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064652))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 284))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_327 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12292) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12292) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12292))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_328 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 399969615912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 399969615912) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 399969615912))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55968))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_338 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58920) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 58920))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_344 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_345 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_211

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 143040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 143040) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 143040))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_348 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103052))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 199962525716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 199962525716) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 199962525716) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 199962525716))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_360 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76604))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_370 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064760) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064760))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_345

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_302

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec76064_1803_1_25 ec76064_1803_1_227 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_485 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_407

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_402

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_485

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1803_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec76064_1803_1_28 ec76064_1803_1_45 ec76064_1803_1_338

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_589 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) ec76064_1803_1_10) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4652) ec76064_1803_1_10 (ec76064_1803_1_161 I ec_h0) ec76064_1803_1_311

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_590 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) ec76064_1803_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284) ec76064_1803_1_38 ec76064_1803_1_188 ec76064_1803_1_326

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_592 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec76064_1803_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec76064_1803_1_9 ec76064_1803_1_203 ec76064_1803_1_309

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_593 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12292) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) ec76064_1803_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12292) ec76064_1803_1_20 ec76064_1803_1_188 ec76064_1803_1_327

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_594 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 143040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) ec76064_1803_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 143040) ec76064_1803_1_40 ec76064_1803_1_188 ec76064_1803_1_347

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_596 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) ec76064_1803_1_2 ec76064_1803_1_188 ec76064_1803_1_360

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_668 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1803_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec76064_1803_1_61 ec76064_1803_1_43 ec76064_1803_1_552

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_670 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec76064_1803_1_25 ec76064_1803_1_617 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_705 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) ec76064_1803_1_81) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4652) ec76064_1803_1_81 (ec76064_1803_1_13 B) (ec76064_1803_1_589 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_708 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324272384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324272384) ec76064_1803_1_26) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324272384) ec76064_1803_1_26 (ec76064_1803_1_525 B) ec76064_1803_1_307

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_713 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec76064_1803_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec76064_1803_1_29 ec76064_1803_1_533 ec76064_1803_1_317

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_716 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) ec76064_1803_1_19) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) ec76064_1803_1_19 (ec76064_1803_1_550 B) ec76064_1803_1_332

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_717 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34416) ec76064_1803_1_37) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34416) ec76064_1803_1_37 (ec76064_1803_1_550 B) ec76064_1803_1_318

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_722 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec76064_1803_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec76064_1803_1_24 ec76064_1803_1_562 ec76064_1803_1_348

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_723 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec76064_1803_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec76064_1803_1_15 ec76064_1803_1_562 ec76064_1803_1_340

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_724 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec76064_1803_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec76064_1803_1_27 ec76064_1803_1_562 ec76064_1803_1_322

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_727 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec76064_1803_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec76064_1803_1_39 ec76064_1803_1_562 ec76064_1803_1_344

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_728 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1803_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) ec76064_1803_1_18 ec76064_1803_1_558 ec76064_1803_1_339

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_729 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec76064_1803_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec76064_1803_1_34 ec76064_1803_1_562 ec76064_1803_1_377

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_739 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) ec76064_1803_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348) ec76064_1803_1_0 ec76064_1803_1_617 ec76064_1803_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_744 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 360) ec76064_1803_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 360) ec76064_1803_1_31 ec76064_1803_1_617 ec76064_1803_1_319

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_749 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1803_1_16) :=
  ec76064_1803_1_80 ec76064_1803_1_595 ec76064_1803_1_463

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_754 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103092) (nat_lit 1) (ec76064_1803_1_730 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103092))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_760 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064692) (nat_lit 1) (ec76064_1803_1_730 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064692))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_765 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) (nat_lit 1) (ec76064_1803_1_730 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38000292791841676369600))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_767 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec76064_1803_1_131) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec76064_1803_1_131 ec76064_1803_1_42 ec76064_1803_1_668

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_770 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) ec76064_1803_1_54) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) ec76064_1803_1_54 (ec76064_1803_1_13 B) (ec76064_1803_1_716 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_771 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34416) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34416) ec76064_1803_1_64) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34416) ec76064_1803_1_64 (ec76064_1803_1_13 B) (ec76064_1803_1_717 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_775 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1803_1_16) :=
  ec76064_1803_1_80 ec76064_1803_1_363 ec76064_1803_1_670

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_776 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1803_1_82) :=
  fun (B : Real) ↦ ec76064_1803_1_154 (ec76064_1803_1_13 B) ec76064_1803_1_728

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_779 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec76064_1803_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec76064_1803_1_56 ec76064_1803_1_42 ec76064_1803_1_729

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_780 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec76064_1803_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec76064_1803_1_72 ec76064_1803_1_42 ec76064_1803_1_724

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_781 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1803_1_82) :=
  ec76064_1803_1_154 ec76064_1803_1_45 ec76064_1803_1_728

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_782 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec76064_1803_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec76064_1803_1_55 ec76064_1803_1_43 ec76064_1803_1_723

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_805 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 143040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) ec76064_1803_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 143040) ec76064_1803_1_60 ec76064_1803_1_562 ec76064_1803_1_594

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_809 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) ec76064_1803_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284) ec76064_1803_1_47 ec76064_1803_1_562 ec76064_1803_1_590

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_820 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) ec76064_1803_1_30) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064692) ec76064_1803_1_30 ec76064_1803_1_95 (ec76064_1803_1_760 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_824 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) ec76064_1803_1_41) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_68 (ec76064_1803_1_730 I ec_h0) ec76064_1803_1_353

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_825 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 199962525716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 199962525716) ec76064_1803_1_4) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 199962525716) ec76064_1803_1_4 (ec76064_1803_1_732 I ec_h0) ec76064_1803_1_356

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_827 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) ec76064_1803_1_21) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103092) ec76064_1803_1_21 ec76064_1803_1_95 (ec76064_1803_1_754 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_833 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 399969615912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) ec76064_1803_1_23) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 399969615912) ec76064_1803_1_23 (ec76064_1803_1_732 I ec_h0) ec76064_1803_1_328

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_834 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_33) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) ec76064_1803_1_33 ec76064_1803_1_95 (ec76064_1803_1_765 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_836 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064652) ec76064_1803_1_17) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064652) ec76064_1803_1_17 (ec76064_1803_1_730 I ec_h0) ec76064_1803_1_323

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_860 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) ec76064_1803_1_41) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_68 (ec76064_1803_1_735 I ec_h0) ec76064_1803_1_353

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_868 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) ec76064_1803_1_14) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58920) ec76064_1803_1_14 (ec76064_1803_1_736 I ec_h0) ec76064_1803_1_342

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_887 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1803_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76064_1803_1_49 ec76064_1803_1_42 ec76064_1803_1_775

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_895 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) ec76064_1803_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348) ec76064_1803_1_58 ec76064_1803_1_363 ec76064_1803_1_739

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_900 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324272384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324272384) ec76064_1803_1_59) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324272384) ec76064_1803_1_59 (ec76064_1803_1_550 B) (ec76064_1803_1_708 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_947 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_67) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) ec76064_1803_1_67 (ec76064_1803_1_736 I ec_h0) ec76064_1803_1_596

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_948 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) ec76064_1803_1_11) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064760) ec76064_1803_1_11 (ec76064_1803_1_852 I ec_h0) ec76064_1803_1_370

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_949 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) ec76064_1803_1_3) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103160) ec76064_1803_1_3 (ec76064_1803_1_852 I ec_h0) ec76064_1803_1_299

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_950 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12292) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) ec76064_1803_1_62) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12292) ec76064_1803_1_62 (ec76064_1803_1_736 I ec_h0) ec76064_1803_1_593

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_951 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) ec76064_1803_1_50) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58920) ec76064_1803_1_50 (ec76064_1803_1_161 I ec_h0) (ec76064_1803_1_868 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_953 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348) ec76064_1803_1_142) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348) ec76064_1803_1_142 ec76064_1803_1_42 ec76064_1803_1_895

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_962 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 143040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 143040) ec76064_1803_1_138) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 143040) ec76064_1803_1_138 (ec76064_1803_1_550 B) ec76064_1803_1_805

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_965 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_74) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) ec76064_1803_1_74 ec76064_1803_1_562 (ec76064_1803_1_834 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_966 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) ec76064_1803_1_51) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103160) ec76064_1803_1_51 ec76064_1803_1_42 (ec76064_1803_1_949 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_967 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) ec76064_1803_1_77) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064760) ec76064_1803_1_77 ec76064_1803_1_42 (ec76064_1803_1_948 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_987 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 284) ec76064_1803_1_120) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 284) ec76064_1803_1_120 ec76064_1803_1_636 ec76064_1803_1_809

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1011 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12292) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) ec76064_1803_1_140) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12292) ec76064_1803_1_140 ec76064_1803_1_562 (ec76064_1803_1_950 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1012 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_123) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) ec76064_1803_1_123 ec76064_1803_1_562 (ec76064_1803_1_947 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1014 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) ec76064_1803_1_75) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064692) ec76064_1803_1_75 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_820 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1015 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) ec76064_1803_1_63) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103092) ec76064_1803_1_63 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_827 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1016 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 399969615912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) ec76064_1803_1_57) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 399969615912) ec76064_1803_1_57 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_833 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1017 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) ec76064_1803_1_143) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 58920) ec76064_1803_1_143 ec76064_1803_1_636 (ec76064_1803_1_951 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1058 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_211) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) ec76064_1803_1_211 (ec76064_1803_1_161 I ec_h0) (ec76064_1803_1_1012 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1069 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) ec76064_1803_1_144) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103160) ec76064_1803_1_144 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_966 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1070 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) ec76064_1803_1_111) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064760) ec76064_1803_1_111 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_967 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1094 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_122) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) ec76064_1803_1_122 (ec76064_1803_1_852 I ec_h0) (ec76064_1803_1_965 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1104 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_345) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) ec76064_1803_1_345 ec76064_1803_1_636 (ec76064_1803_1_1058 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1107 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_272) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) ec76064_1803_1_272 (ec76064_1803_1_108 I ec_h0) (ec76064_1803_1_1094 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1112 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_302) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) ec76064_1803_1_302 ec76064_1803_1_42 (ec76064_1803_1_1107 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1117 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_402) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) ec76064_1803_1_402 (ec76064_1803_1_550 B) (ec76064_1803_1_1104 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1119 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_493) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76604) ec76064_1803_1_493 (ec76064_1803_1_13 B) (ec76064_1803_1_1117 I ec_h0 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1120 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_407) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) ec76064_1803_1_407 (ec76064_1803_1_567 B) (ec76064_1803_1_1112 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1148 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_485) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) ec76064_1803_1_485 (ec76064_1803_1_525 B) (ec76064_1803_1_1120 I ec_h0 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1155 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_502) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38000292791841676369600) ec76064_1803_1_502 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_1148 I ec_h0 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1279 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_345) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1104 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1286 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_760 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1297 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 399969615912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) ec76064_1803_1_23) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_833 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1305 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12292) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12292) ec76064_1803_1_62) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_950 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1313 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) ec76064_1803_1_11) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_948 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1321 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 58920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 58920) ec76064_1803_1_14) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_868 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1333 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4652) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4652) ec76064_1803_1_10) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_589 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1334 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064692) ec76064_1803_1_30) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_820 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1346 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_754 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1353 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38000292791841676369600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38000292791841676369600) ec76064_1803_1_122) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1094 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1365 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) ec76064_1803_1_77) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_967 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1378 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103092) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103092) ec76064_1803_1_21) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_827 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1383 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) ec76064_1803_1_51) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_966 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1389 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) ec76064_1803_1_3) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_949 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1405 :
    (I : Type) → Fintype.{0} I → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76604) ec76064_1803_1_402) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1117 I ec_h0 B

-- Control the gap after inflating dimensions by exp(b τ).
omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_0 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_20 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_22 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_73 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_82 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_100 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_2162_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_2162_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec76064_2162_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_101 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec76064_2162_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec76064_2162_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec76064_2162_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_106 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec76064_2162_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec76064_2162_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec76064_2162_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_116 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) ec76064_2162_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) ec76064_2162_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) ec76064_2162_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec76064_2162_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_130 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec76064_2162_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec76064_2162_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec76064_2162_1_58

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
theorem ec70422_1120_1_228 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec70422_1120_1_55 (ec70422_1120_1_182 n)) (ec70422_1120_1_182 n) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec70422_1120_1_55 (ec70422_1120_1_182 n) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec70422_1120_1_21)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_653 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_627 n ec70422_1298_1_33

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingSeed
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Input to the single-target gluing construction

A large counterexample gives an integer label `z₀` at height scale `H`, with a
subtuple avoiding small equations and small labels lifting the target. For each
finite set of such labels and arbitrarily large primes, a nonzero polynomial
of low degree in the Witt coordinates of that subtuple satisfies a jet condition.

After multiplication by a base-slot factor, each invariant derivative of low weight
has two representatives on the given jets. One has small degree relative to the size
of a label entry at the target. The other contains the corresponding large factor.

`SingleTargetGluing` reduces `NoSeed` to the impossibility of jet agreement
with positive degree gain and nonzero value at the target.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

/-- A seed polynomial, with its jet requirements at a finite set of labels.
Weights `h i` measure normalized logarithmic size at the target. -/
def SeedPolynomial {σ τ : Type} {s p : ℕ} [NeZero s] [Fact p.Prime] (A : ℝ)
    (project : τ → σ) (h : σ → ℝ) (b d : σ) (Z : Finset (σ → ℤ))
    (f : WP τ s (ZMod p)) : Prop :=
  let P := p ^ (s - 1)
  f ≠ 0 ∧ Deg (wt p) (A * P) f ∧
    ∀ α : τ × Fin s →₀ ℕ, Finsupp.weight (wt p) α ≤ (P : ℝ) / 4 →
      ∃ L R : WP σ s (ZMod p),
        Deg (wt p) (A * P) L ∧ Deg (wt p) (A * P) R ∧
        Deg (scaledWt p h) ((h d - 1 / A) * P) L ∧
        ∀ z ∈ Z,
          let a := fun i => (z i : W p s (ZMod p))
          Jet a ((P : ℝ) / 2)
            (X (b, 0) ^ P * rename (Prod.map project id) (invDeriv p α f)) L ∧
          Jet a ((P : ℝ) / 2) L (X (d, 0) ^ P * R)

/-- The bounds on the label data and on lifts are `A` and `κ` respectively.
The parameters `D` and `c` control equation avoidance. -/
structure SeedData (A D κ H c : ℝ) where
  s : ℕ
  [nz : NeZero s]
  hs : 10 ^ 6 ≤ s
  hs' : s ≤ A
  σ : Type
  τ : Type
  [finσ : Fintype σ]
  [finτ : Fintype τ]
  cardσ : Fintype.card σ ≤ A
  cardτ : Fintype.card τ ≤ A
  label : (σ → ℤ) → Prop
  z₀ : σ → ℤ
  good : label z₀
  small : ∀ i, |(z₀ i : ℝ)| ≤ exp (A * H)
  b : σ
  hb : z₀ b ≠ 0
  d : σ
  hd : z₀ d ≠ 0
  project : τ → σ
  avoid : ∀ g : MvPolynomial τ ℤ, g ≠ 0 → g.totalDegree ≤ D →
    (∀ i, |(↑(g.coeff i) : ℝ)| ≤ exp (H / c)) → eval (z₀ ∘ project) g ≠ 0
  e : ℤ
  e_ne : e ≠ 0
  e_le : |(e : ℝ)| ≤ exp (A * H)
  lift : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ : ℤ) ∣ e →
    ∃ z, label z ∧ (∀ i, (ℓ : ℤ) ^ s ∣ z i - z₀ i) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (A * (log ℓ + κ * H))
  jets : ∀ Z : Finset (σ → ℤ), (∀ z ∈ Z, label z) →
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (f : WP τ s (ZMod p)),
      SeedPolynomial A project (fun i => log (z₀ i) / H) b d Z f

attribute [instance] SeedData.nz SeedData.finσ SeedData.finτ

end OAI.NumberTheory.EffectiveVojta.Jacobian
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small lifts of labels

Given a valid point u and a prime ℓ not dividing Z(x), reduce the x
(and the t) entries mod ℓ^(m+1) and lift to representatives of small
size. At this new x', the values N(x')/Z(x') needn't be integers.
This is the reason for the homogenizing entry w: we can lift it to a
multiple of Z(x'), so that w'·N(x')/Z(x') is integral.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open MvPolynomial
open Real (exp log)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n r : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_61 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_75 :
    ∀ (n : Nat) (x y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_188 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_SingleTargetGluing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Single-target gluing

We choose the scales explicitly so the short-row construction and subsequent
correction turn any seed into a witness of `Obstruction.JetAgreement`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian
open Gluing
open Real (exp)

@[reducible] noncomputable def ec30303_784_1_220 :
    Real → Real → Real :=
  fun (A c : Real) ↦ ec30303_784_1_45 (ec30303_784_1_217 A c)

end OAI.NumberTheory.EffectiveVojta.Jacobian
end


