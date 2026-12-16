-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Geometry.DenseOpen.denseOpen_s843
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T00:07:14.079634+00:00
-- url     : https://prove2.me/submissions/18105bcd-8567-4b33-b5a1-d5cb45976b67

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_df.hex_9e.Def_OAIQ843VT019
import Theorems.hex_e2.hex_e4.Thm_OAI_NumberTheory_Vojta_Geometry_Arc_HeightFiltration_cheapDeterminant_s843
import Theorems.hex_39.hex_81.Thm_OAI_NumberTheory_Vojta_Geometry_DenseOpen_WittTransfer_transfer_s843
import Theorems.hex_90.hex_d2.Thm_OAI_NumberTheory_Vojta_Geometry_DenseOpen_arc_s843
import Theorems.hex_d6.hex_e8.Thm_OAI_NumberTheory_Vojta_Geometry_DenseOpen_denseOpen_step_s843

section
-- module Solutions.OAIQ843VT.ABC_Witt_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero' _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic identities of Witt vectors

This file covers the pure-slot formulas and basic ring consequences
in §2 of the paper, for the truncated wrapper `W`. We record:
* Disjoint addition and decomposition as sum of single slots.
* Teichmüller multiplication (arbitrary ring).
* Pure-slot multiplication in characteristic `p`.
* API for the filtration by vanishing initial slots.
* Unit criterion and description of multiplication by `p`.

We use Mathlib's full Witt vectors and in particular the projection
and Verschiebung formulas from
`Mathlib.RingTheory.WittVector.Identities`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt.W

variable {p s : ℕ} {R : Type*} [CommRing R]

variable [Fact p.Prime]

/-! ## Full Witt vector auxiliary formulas -/

/-! ## Disjoint addition -/

/-! ## Pure-slot formulas -/

/-! ## Vanishing initial slots -/

variable {m n : ℕ} {x y : W p s R}

namespace Starts

theorem zero : Starts n (0 : W p s R) :=
  mem_ideal.mp (Ideal.zero_mem _)

omit [Fact p.Prime] in
theorem mono (hx : Starts n x) (h : m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)

theorem mul_right (hx : Starts n x) (y : W p s R) : Starts n (x * y) :=
  mem_ideal.mp (Ideal.mul_mem_right y _ (mem_ideal.mpr hx))

theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

open WittVector in
private theorem slot_add (i : Fin s) (hx : Starts i.val x) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z : WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add, slot_ofFull, slot_ofFull, slot_ofFull, h, h, h,
    add_coeff_zero]

end Starts

/-- If one summand vanishes in earlier slots, addition is ordinary on
the given slot. -/
theorem slot_add_of_starts (x : W p s R) (i : Fin s) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  let a : W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b : W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb : Starts i.val b := by intro j hj; simp [b,hj]
  have he {c : W p s R} (hc : Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h : j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx : a + b = x := by
    ext j
    rw [he hb]
    by_cases h : j.val < i.val <;> simp [a,b,h]
  rw [← hx, add_assoc, he (hb.add hy), he hb, hb.slot_add i hy, add_assoc]

section
variable [CharP R p]

theorem pow_s_eq_zero [NeZero s] (h : base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)

end

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_Eval
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Evaluation and composition on Witt variables

The basic method of proving polynomial identities is mapping to
another coefficient ring, in particular a polynomial ring. For example,
to simplify `g (waeval (...) f)`:
* apply `algHom_waeval` (or `ringHom_waeval`),
* push the resulting `W.map g` through Witt operations with `map_mul`
  etc.,
* simplify on `wx` and on `W.map C`.

We use `[simp]` for elementary formulas such as `map_waeval_wx`,
but not for composition formulas like `algHom_waeval`.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R A B : Type*}
variable [CommRing R] [CommRing A] [CommRing B]

/-! ## Basic evaluation -/

variable [Fact p.Prime]

/-! ## Mapping Witt vectors -/

/-! ## Composing with evaluation -/

/-! ## Translations -/

theorem waeval_shift_self (x z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) = waeval (z + x) f :=
  waeval_shift x z f

@[simp] theorem constantCoeff_shift (z : σ → W p s R) (f : WP σ s R) :
    constantCoeff (shift z f) = waeval z f := by
  simpa using waeval_shift_self 0 z f

/-! ## Evaluating a Witt ring polynomial -/

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_WeightsSupport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tools for weights and support

* Linearity, bounds and finite boxes for `Finsupp.weight` (we always
  use source `σ →₀ ℕ`).
* Rules for support predicates on multivariate polynomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

section

open Finsupp

variable {σ τ M : Type*}

theorem weight_sub [AddCommGroup M] (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w - v) m = weight w m - weight v m := by
  rw [sub_eq_add_neg, weight_add, weight_neg, sub_eq_add_neg]

end

open MvPolynomial
variable {σ R S K ι : Type*}

variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}

theorem OnSupp.sub {f g : MvPolynomial σ K} (hf : OnSupp P f) (hg : OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_WeightsBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w v : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}

/-! ## Deg -/

theorem Deg.sub {f g : MvPolynomial σ K} (hf : Deg w d f) (hg : Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg

theorem Deg.smul {M : Type*} [SMulZeroClass M R] (hf : Deg w d f) (c : M) :
    Deg w d (c • f) := OnSupp.smul hf c

/-! ## Low -/

theorem Low.smul {M : Type*} [SMulZeroClass M R] (hf : Low w d f) (c : M) :
    Low w d (c • f) := OnSupp.smul hf c

theorem Low.coeff_eq_zero (hf : Low w d f) (h : Finsupp.weight w m < d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)

theorem Low.constantCoeff_eq_zero (hf : Low w d f) (h : 0 < d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)

theorem Low.mono (hf : Low w d f) (h : e ≤ d) : Low w e f :=
  fun m hm => h.trans (hf m hm)

/-! ## High -/

/-! ## Homog -/

/-! ## Comparisons -/

/-! ## Ordinary total degrees -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_WeightsSubst
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Real-weighted bounds under substitution

If each indeterminate of weight `w i` is sent to a polynomial of weighted
degree at most `w i`, then substitution preserves degree bounds. Likewise for
homogeneity and lower bounds. The increment formulations for Witt variables
will use this for substitutions of the individual slots.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
variable {v : τ → ℝ}
variable {c : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S} {j : σ → τ}

section
variable {F : Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ : F}

-- First a flexible version allowing the images of coefficients to have
-- nonzero weight, with bounds depending on the corresponding monomial.

theorem Low.subst (hf : Low w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  refine Low.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonpos.mpr (hf m hm))

end

-- Convenient forms.

theorem Low.aeval [Algebra R S] (hf : Low w d f) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_Energy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The energy bound

`WEnergy w x` says slot `j` of `x` has `w`-degree ≤ `j p^j`.
In characteristic `p` this condition is preserved by the ring operations,
notably by multiplication. As in §2, we use pure-slot multiplication.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}

namespace WEnergy
variable [Fact p.Prime]

theorem map_C {x : W p s R} : WEnergy w (W.map C x) :=
  of_deg_zero WDeg.map_C

end WEnergy
end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_Bounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution bounds

Here we combine the `WDeg`, `WLow`, `WHomog` and `WEnergy` calculus
with substitution via `waeval`. In particular `Deg.shift` for
translation by a fixed tuple.

See also `ABC.Witt.Expand` for substitution by Witt ring polynomials.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R S : Type*} [CommRing R] [CommRing S]
variable {v : σ → ℝ} {w : τ → ℝ} {d : ℝ}

/-! ## The weights -/

/-! ## Variable and substitution rules -/

section
variable [Algebra R S]
variable {i : σ} {f : WP σ s R} {v' : σ × Fin s → ℝ}
variable {x : σ → W p s (MvPolynomial τ S)}

protected theorem Low.waeval (hf : Low v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

theorem Low.waeval_scaled (hf : Low (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval hx

theorem Deg.waeval_energy (hf : Deg (energy p) d f)
    (hx : ∀ i, WEnergy w (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx

end

/-! ## Translations -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_Determinant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Further weight bounds

Weighted bounds for determinants, extracting p-th roots, and
restricting to base slots when degree is small. For §3.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ ι R : Type*} [CommRing R] {p s : ℕ}
variable {w : σ → ℝ} {f : MvPolynomial σ R} {d : ℝ}

section
variable [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ R)} {c : ι → ℝ}

theorem Deg.det (h : ∀ i j, Deg w (c j) (M i j)) : Deg w (∑ j, c j) M.det := by
  rw [Matrix.det_apply]
  exact Deg.sum fun _ _ => (Deg.prod (fun _ _ => h _ _)).smul _

theorem Low.det (h : ∀ i j, Low w (c j) (M i j)) : Low w (∑ j, c j) M.det := by
  rw [Matrix.det_apply]
  exact Low.sum fun _ _ => (Low.prod (fun _ _ => h _ _)).smul _

theorem Low.det_col (hw : ∀ i, 0 ≤ w i) (j : ι) (h : ∀ i, Low w d (M i j)) :
    Low w d M.det := by
  rw [show d = ∑ k : ι, if k = j then d else 0 by simp]
  apply Low.det
  intro i k
  split
  · subst k; exact h i
  · exact Low.any hw

end

section
variable [Fact p.Prime] [CharP R p] [IsDomain R]

theorem smul_mem_support_frobenius {m : σ →₀ ℕ} :
    p • m ∈ (f ^ p).support ↔ m ∈ f.support := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  rw [← map_frobenius_expand, mem_support_iff, coeff_map,
    coeff_expand_smul _ hp, frobenius_def, pow_ne_zero_iff hp, mem_support_iff]

theorem Deg.of_frobenius (hf : Deg w (p * d) (f ^ p)) : Deg w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)

theorem Low.of_frobenius (hf : Low w (p * d) (f ^ p)) : Low w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)

end

theorem Deg.le_of_mem_vars (hw : ∀ i, 0 ≤ w i) (hf : Deg w d f)
    {i : σ} (hi : i ∈ f.vars) : w i ≤ d := by
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support _).mp hi
  rw [← one_smul ℕ (w i)]
  exact le_trans (nsmul_le_nsmul_left (hw i)
    (show 1 ≤ m i from Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)))
    ((Witt.nsmul_le_weight hw m i).trans (hf m hm))

/-- Degree below `p` implies dependence only on base slots. -/
theorem Deg.exists_base [NeZero s] [Fact p.Prime] {f : WP σ s R}
    (hf : Deg (wt p) d f) (hd : d < p) :
    ∃ g : MvPolynomial σ R, MvPolynomial.rename (fun i => (i, 0)) g = f ∧ Deg 1 d g := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have he (i : σ × Fin s) : 1 ≤ wt p i := one_le_pow₀ hp
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i, 0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i, k⟩ hik
      by_cases hk : k = 0
      · exact ⟨i, by rw [hk]⟩
      · have h : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have le := hf.le_of_mem_vars (fun j => zero_le_one.trans (he j)) hik
        exact ((le.trans_lt hd).not_ge
          ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h))).elim)
  refine ⟨g, rfl, ?_⟩
  have h := hf.rename (v := 1) (j := Prod.fst) he
  rw [rename_rename, show Prod.fst ∘ (fun i => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  exact h

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_MvPolynomial_Support
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)

lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h

lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)

lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)

lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize MvPolynomial.coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    change e ∈ (eval₂Hom φ x (C a)).support → _
    rw [eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)

/-- Lift an output monomial to a related input monomial. -/
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h

lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff

lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h

lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))

end MvPolynomial
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_WeightsCoeffL
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taking coefficients in one block

Here `coeffL m` extracts a coefficient in the *left* variable block in `σ ⊕ τ`.
It lowers the weighted degree by the weight of the extracted monomial.

For sums reconstructing the polynomial we take as index set
`(sumAlgEquiv R σ τ f).support`. Equivalently, the set of
`m` such that `coeffL m f ≠ 0`.

The last section collects substitution and naturality formulas.
-/

section
noncomputable section

variable {σ τ υ R S : Type*}

namespace OAI.NumberTheory.ABC.Witt

open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f g : MvPolynomial (σ ⊕ τ) R)

variable {m n f g}

/-! ## Degree bounds -/

variable {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}

theorem Low.coeffL (hf : Low (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

/-! ## Naturality -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Witt_TranslateBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translation bounds

Translation by a formal increment respects the grading, so its
coefficients, the invariant derivatives, adjust weight bounds
accordingly. In particular, on jets the index loss is at most
the weight of the derivative. See §2 of the paper.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f g : WP σ s R} {d : ℝ}

section
variable {v : σ → ℝ}

local notation "w" => scaledWt p v

theorem Low.coadd_scaled (hf : Low w d f) :
    Low (Sum.elim w w) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low

theorem Low.invDeriv_scaled (hf : Low w d f) (m : σ × Fin s →₀ ℕ) :
    Low w (d - Finsupp.weight w m) (_root_.OAI.NumberTheory.ABC.Witt.invDeriv p m f) :=
  hf.coadd_scaled.coeffL m

end

protected theorem Low.invDeriv (hf : Low (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Low (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_p1] at hf ⊢
  exact hf.invDeriv_scaled m

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ843VT.ABC_Zero_Difference
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating an infinitesimal translation

Finite-difference trick for computing a p-th iterate from a p-fold
translation in characteristic p.
-/

section

namespace OAI.NumberTheory.ABC.Zero
open Polynomial fwdDiff

variable {A M R : Type*} [AddCommMonoid M] [CommRing R]

/-- Over a ring of characteristic p, p forward differences give
one forward difference in p times the original direction. -/
theorem iterate_diff_p (p : ℕ) [Fact p.Prime] [CharP R p] (h : M)
    (f : M → R) (x : M) :
    (Δ_[h])^[p] f x = f (x + p • h) - f x := by
  have hp : p.Prime := Fact.out
  rw [shift_eq_sum_fwdDiff_iter h f, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk'
    rw [nsmul_eq_mul,
      (CharP.cast_eq_zero_iff R p _).mpr
        (hp.dvd_choose_self hk' (Finset.mem_range.mp hk)),
      zero_mul]
  · intro bad; exact (bad (Finset.mem_range.mpr hp.pos)).elim

/-- Suppose a family of functions on `M` with values in `R[X]` admits
finite expansion in the shift `h`: translation by `h` changes each
function by `X` times its derivative (also in the family), plus higher
terms `X^j` times higher derivatives. Then n-fold forward difference
starts with `X^n` times the n-fold iterated derivative at `X = 0`. -/
theorem iterate_diff_coeff (F : A → M → R[X]) (h : M) (D : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (x : M) (n : ℕ) (f : A) (m : ℕ) (hm : m ≤ n) :
    ((Δ_[h])^[n] (F f) x).coeff m =
      if m = n then (F ((D 1)^[n] f) x).coeff 0 else 0 := by
  induction n generalizing f m with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [this]
  | succ n ih =>
    obtain ⟨S, h0, h1, hS⟩ := step f
    have e : Δ_[h] (F f) = ∑ j ∈ S, (X ^ j : R[X]) • F (D j f) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hS y
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_finsetSum, Finset.sum_apply,
      finsetSum_coeff]
    simp only [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul']
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · split_ifs with a b
      · subst m
        rw [ih _ _ (by omega), ite_eq_left (by omega), Function.iterate_succ_apply]
      · rw [ih _ _ (by omega), ite_eq_right (by omega)]
      · omega
      · rfl
    · intro j hj jne
      have : j ≠ 0 := by rintro rfl; exact h0 hj
      split
      · rw [ih _ _ (by omega), ite_eq_right (by omega)]
      · rfl

/-- If translation by `p • h` has an expansion in `X ^ p` with first coefficient
`E 1`, this forces the p-fold iterate of `D 1` on evaluation at zero in `X`. -/
theorem iterate_infinitesimal (p : ℕ) [Fact p.Prime] [CharP R p]
    (F : A → M → R[X]) (h : M) (D E : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (step' : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + p • h) - F f x = ∑ j ∈ S, (X ^ p) ^ j * F (E j f) x)
    (x : M) (f : A) :
    (F ((D 1)^[p] f) x).coeff 0 = (F (E 1 f) x).coeff 0 := by
  obtain ⟨S, h0, h1, hS⟩ := step' f
  have aux := iterate_diff_coeff F h D step x p f p le_rfl
  rw [ite_eq_left rfl, iterate_diff_p, hS, finsetSum_coeff] at aux
  rw [← aux, Finset.sum_eq_single_of_mem 1 h1]
  · rw [pow_one, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  · intro j hj jne
    have : j ≠ 0 := by rintro rfl; exact h0 hj
    have hp := (Fact.out (p := p.Prime)).pos
    have : p < p * j := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) hp
    rw [← pow_mul, coeff_X_pow_mul', ite_eq_right this.not_ge]

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ843VT.ABC_Zero_Root
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# p-th powers from a frame of derivations

Purely algebraic input for the Frobenius root step (§3 high-index projection).
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.ABC.Zero

open MvPolynomial

variable {σ K : Type*} [Fintype σ] [Field K]
local notation "R" => MvPolynomial σ K

/-- Criterion for a polynomial to be a p-th power. -/
theorem root_of_pderiv (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f : R) (h : ∀ i : σ, pderiv i f = 0) :
    ∃ g : R, g ^ p = f := by
  apply RingHom.mem_range (f := frobenius R p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i : σ) : p ∣ m i := by
    by_cases rz : m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (fun q => MvPolynomial.coeff (m - Finsupp.single i 1) q) (h i)
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel rz,
      MvPolynomial.coeff_zero, ← Nat.cast_add_one]
      at t
    have val : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  choose u hu using dvd
  let n := Finsupp.equivFunOnFinite.symm u
  have he : p • n = m := by
    ext i
    simpa [n] using (hu i).symm
  obtain ⟨c, hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c ^ p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c, by rw [frobenius_def, monomial_pow, he, hc]⟩

/-- Over a perfect field of positive characteristic, a polynomial killed
by derivations framing the tangent space at zero is a p-th power. -/
theorem root_of_frame [DecidableEq σ]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D : σ → Derivation K R R)
    (hD : ∀ i j, constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f : R) (h : ∀ i : σ, D i f = 0) :
    ∃ g : R, g ^ p = f := by
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn : M.det ≠ 0 := by
    have e : constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero, RingHom.map_det, e, Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j, M.adjugate i j • D j
  have hap (g : R) : L g = ∑ j, M.adjugate i j * D j g := by
    dsimp [L]
    induction Finset.univ (α := σ) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
        Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
  have he : L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate * M) i j = _
    rw [M.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Derivation.smul_apply,
      pderiv_X, Pi.single_apply]
    simp [eq_comm]
  have hz : L f = 0 := by simp [hap, h]
  rw [he, Derivation.smul_apply, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ843VT.ABC_Zero_Tangent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Invariant tangent derivations

For the §3 projection lemma. The key identity is that iterating a
tangent vector field `p` times gives the tangent vector field in the
next slot. We derive this from the formula for multiplication by `p`,
using forward differences.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]

variable (p) in
lemma D_apply (i : σ) (k : Fin s) (f : WP σ s R) :
    D p i k f = invDeriv p (Finsupp.single (i, k) 1) f := rfl

variable (p) in
lemma commute_D (i j : σ) (k l : Fin s) :
    Function.Commute (D (R := R) p i k) (D p j l) :=
  fun f => invDeriv_comm p _ _ f

section
variable [DecidableEq σ]

omit [Fact p.Prime] in
private lemma slot_pulse (i j : σ × Fin s) (a : A) :
    (pulse (p := p) i a j.1).slot j.2 = if j = i then a else 0 := rfl

private lemma pulse_p [CharP A p] (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) (a : A) :
    p • pulse (p := p) (i, k) a = pulse (i, l) (a ^ p) := by
  ext j m
  rw [Pi.smul_apply, nsmul_eq_mul, W.slot_p_mul]
  simp only [pulse, Prod.mk.injEq, ite_pow, zero_pow (Fact.out (p := p.Prime)).ne_zero]
  by_cases e : j = i
  · subst j
    simp only [Fin.ext_iff, true_and]
    split_ifs <;> first | rfl | omega
  · simp [e]

/-- Expansion of a translation in a single slot.
We preimage a suitable superset of the increment support under `Finsupp.single`. -/
private lemma pulse_step [Algebra R A] (i : σ × Fin s) (a : A) (f : WP σ s R) :
    ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧ ∀ x : σ → W p s A,
      waeval (x + pulse i a) f - waeval x f =
        ∑ j ∈ S, a ^ j * waeval x (invDeriv p (Finsupp.single i j) f) := by
  let t := insert 0 (insert (Finsupp.single i 1) (invSupport p f))
  let u := t.preimage (Finsupp.single i) (Finsupp.single_injective i).injOn
  refine ⟨u.erase 0, by simp, by simp [u, t], fun x => ?_⟩
  rw [Finset.sum_erase_eq_sub (h := by simp [u, t]), pow_zero, one_mul,
    Finsupp.single_zero, invDeriv_zero]
  have h : invSupport p f ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  rw [waeval_add_of_subset _ _ _ h]
  congr 1
  symm
  refine Finset.sum_of_injOn _ (Finsupp.single_injective i).injOn
    (fun _ hj => Finset.mem_preimage.mp hj) ?_ ?_
  · intro m hm hn
    have ne : Finsupp.single i (m i) ≠ m := by
      intro e
      exact hn ⟨_, Finset.mem_preimage.mpr (by rwa [e]), e⟩
    simp only [Ne, Finsupp.ext_iff, not_forall] at ne
    obtain ⟨j, hj⟩ := ne
    have ji : j ≠ i := by rintro rfl; simp at hj
    simp [ji.symm] at hj
    simp only [waeval_monomial, map_one, one_mul, slot_pulse]
    rw [Finsupp.prod, Finset.prod_eq_zero (i := j), mul_zero]
    · simpa using Ne.symm hj
    · simp [ji, Ne.symm hj]
  · intro j _
    simp [waeval_monomial, slot_pulse, mul_comm]

end

variable (p) [CharP R p]

/-- Iterating `p` times advances by one slot. -/
theorem iterate_D (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) :
    (D (R := R) p i k)^[p] = D p i l := by
  classical
  -- Evaluate at generic point, allowing a formal indeterminate for the increment.
  let A := WP σ s R
  let x (j : σ) : W p s (Polynomial A) := W.map Polynomial.C (wx j)
  have hx (f : A) : waeval x f = Polynomial.C f :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom R A (Polynomial A)) f).symm
  let op (n : Fin s) (j : ℕ) : A → A := invDeriv p (Finsupp.single (i, n) j)
  funext f
  have h := iterate_infinitesimal p (fun (g : A) (z : σ → W p s (Polynomial A)) => waeval z g)
    (pulse (i, k) Polynomial.X) (op k) (op l)
    (pulse_step _ _) (by rw [pulse_p i k l hl]; exact pulse_step _ _) x f
  rw [hx, hx, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero] at h
  exact h

variable [NeZero s]

theorem iterate_D_base (i : σ) (k : Fin s) :
    (D (R := R) p i 0)^[p ^ k.val] = D p i k := by
  obtain (_ | s) := s
  · exact Fin.elim0 k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, Function.iterate_mul, ih]
    exact iterate_D _ _ _ _ rfl

/-- The base tangent derivations suffice to detect p-th powers. -/
theorem root_of_D [Fintype σ] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (h : ∀ i, D p i 0 f = 0) :
    ∃ g : WP σ s K, g ^ p = f := by
  classical
  refine root_of_frame p (fun i => D p i.1 i.2) ?_ f ?_
  · intro i j
    simp [D_apply, coeff_X, eq_comm, Finsupp.single_eq_single_iff]
  · rintro ⟨i, k⟩
    rw [← iterate_D_base p i k]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero k.val (Fact.out (p := p.Prime)).ne_zero)
    rw [hn, Function.iterate_succ_apply, h]
    exact Function.iterate_fixed (map_zero _) _

end OAI.NumberTheory.ABC.Zero
end
end
end

section
-- module Solutions.OAIQ843VT.Determinant_Jacobi
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jacobi's formula for a derivation
-/

namespace OAI.LinearAlgebra.Determinant

variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
variable [Algebra S R] (D : Derivation S R R)

private lemma derive_prod {J : Type*} [DecidableEq J] (s : Finset J) (x : J → R) :
    D (∏ i ∈ s, x i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (x i) else x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert hi, Finset.prod_insert hi, ite_eq_left rfl, add_comm, Finset.mul_sum]
    congr 1
    · rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (ite_eq_right (by rintro rfl; contradiction)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hi, ite_eq_right (by rintro rfl; contradiction)]

/-- A derivation applied to the determinant is the trace of the adjugate times
the entrywise derivative. -/
lemma jacobi (A : Matrix I I R) :
    D A.det = (A.adjugate * A.map D).trace := by
  change _ = ∑ i, A.adjugate.mulVec (fun j => D (A j i)) i
  simp_rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply,
    Matrix.updateCol_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derive_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  split <;> simp_all

end OAI.LinearAlgebra.Determinant
end

section
-- module Solutions.OAIQ843VT.ABC_Zero_Wronskian
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A Wronskian over a domain

General algebra input for the elimination step in the high-index
projection estimate (§3). In particular no characteristic-zero hypothesis.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.ABC.Zero

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If a square determinant of consecutive derivative rows vanishes,
all the (even higher) derivative rows admit a common annihilator. -/
theorem wronskian_kernel [IsDomain S] (D : Derivation R S S) {n : ℕ}
    (v : ℕ → Fin n → S) (hv : ∀ i j, D (v i j) = v (i + 1) j)
    (hzero : (Matrix.of (fun i : Fin n => v i.val)).det = 0) :
    ∃ x : Fin n → S, x ≠ 0 ∧ ∀ i : ℕ, v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i : Fin n => v i.val)
  obtain ⟨y, hy, hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff, Finset.Nonempty] using hy)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  -- Row k depends (over the fraction field) on rows i<k.
  let ann (x : Fin n → S) := ∀ i : ℕ, i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x : Fin n → S) (h : ∀ i : ℕ, i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t : y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec, hyM, zero_dotProduct]
    change ∑ i : Fin n, y i * (v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k] at t
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp t).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases hz : y i = 0
      · rw [hz, zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)), mul_zero]
    · simp
  have leib (i : ℕ) (x : Fin n → S) :
      D (v i ⬝ᵥ x) = v i ⬝ᵥ (D ∘ x) + v (i + 1) ⬝ᵥ x := by
    simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, hv, Finset.sum_add_distrib,
      Function.comp_apply]
    simp [mul_comm]
  -- Thus the joint annihilator is stable under D.
  have stable (x : Fin n → S) (h : ann x) : ann (D ∘ x) := by
    apply dep
    intro i hi
    have e := leib i x
    rwa [h i hi.le, map_zero, h (i + 1) hi, add_zero, eq_comm] at e
  have all (i : ℕ) (x : Fin n → S) (h : ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih =>
      have e := leib i x
      rwa [ih x h, map_zero, ih _ (stable x h), zero_add, eq_comm] at e
  obtain ⟨x, hx, hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x, hx, fun i => all i x (fun j hj => congrFun hxM ⟨j, lt_of_le_of_lt hj k.isLt⟩)⟩

/-- A derivation killing all entries kills the determinant. -/
theorem killed_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation R S S) (M : Matrix ι ι S) (h : ∀ i j, D (M i j) = 0) :
    D M.det = 0 := by
  have : M.map D = 0 := by ext i j; exact h i j
  rw [OAI.LinearAlgebra.Determinant.jacobi, this, mul_zero, trace_zero]

/-- Using low iterates of the derivation `D` to eliminate a high (derivation)
iterate `Q` on an input `f` of bounded nilpotence order for `Q`.
This determinant instead of a determinant of polynomial coefficients lets
everything stay in the original ring. -/
theorem wronskian_kill [IsDomain S] (D Q : Derivation R S S) (p : ℕ)
    (hD : D^[p] = (Q : S → S)) (f : S) (d : ℕ)
    (hd : Q^[d] f ≠ 0) (hkill : ∀ j : ℕ, d < j → Q^[j] f = 0) :
    let w := (Matrix.of (fun i j : Fin (d + 1) => D^[i.val] (Q^[j.val] f))).det
    w ≠ 0 ∧ Q w = 0 := by
  let v (i : ℕ) (j : Fin (d + 1)) := D^[i] (Q^[j.val] f)
  let M := Matrix.of (fun i : Fin (d + 1) => v i.val)
  change M.det ≠ 0 ∧ Q M.det = 0
  constructor
  · intro h
    obtain ⟨x, hx, hann⟩ := wronskian_kernel D v
      (fun i j => (Function.iterate_succ_apply' _ i _).symm) h
    -- Rows in orders divisible by p are triangular.
    apply hx
    ext i
    change x i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      specialize hann (p * (d - i.val))
      simp only [dotProduct, v, Function.iterate_mul, hD, ← Function.iterate_add_apply] at hann
      rw [Finset.sum_eq_single i] at hann
      · rw [show d - i.val + i.val = d by omega] at hann
        exact (mul_eq_zero.mp hann).resolve_left hd
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with lt | lt
        · rw [ih j lt, mul_zero]
        · rw [hkill _ (by omega), zero_mul]
      · simp
  · rw [OAI.LinearAlgebra.Determinant.jacobi]
    change ∑ j, (M.adjugate *ᵥ fun i => Q (M i j)) j = 0
    have step (i j) : Q (M i j) = D^[i.val] (Q^[j.val + 1] f) := by
      rw [Function.iterate_succ_apply']
      have : Function.Commute Q (D^[i.val]) := by
        rw [← hD]
        exact (Function.Commute.refl _).iterate_iterate _ _
      exact this _
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← cramer_eq_adjugate_mulVec, cramer_apply]
    by_cases h : j.val < d
    · let k : Fin (d + 1) := ⟨j.val + 1, by omega⟩
      have ne : j ≠ k := by simp [k, Fin.ext_iff]
      refine Matrix.det_zero_of_column_eq ne (fun i => ?_)
      rw [updateCol_self, step, updateCol_apply, ite_eq_right ne.symm]
      rfl
    · refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      rw [updateCol_self, step, hkill _ (by omega)]
      exact Function.iterate_fixed (map_zero D) _

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ843VT.ABC_Zero_Eliminate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elimination

One step of §3's projection lemma: start at level `k`, with a nonzero
polynomial of degree `a * p^k` or less and index ≥ `p^k` at the points
of interest. End at level `k - 1`, with `a` changed to
`rise (Fintype.card σ) a`. We **keep the full Witt length**.

First obtain a polynomial killed by the derivations in slot `k`,
at controlled cost in index, and raise it to a power (`eliminate_all`).
Second, cheaply obtain a polynomial killed by the base
derivations (`kill_base`). This lets us take a p-th root and
conclude (`descend`).
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {S : Set (σ → W p s K)} {f : WP σ s K} {d r : ℝ}

theorem Good.mono (hf : Good S d r f) {d' r' : ℝ} (hd : d ≤ d') (hr : r' ≤ r) :
    Good S d' r' f :=
  ⟨hf.ne, hf.deg.mono hd, fun z hz => (hf.low z hz).mono hr⟩

theorem Good.pow (hf : Good S d r f) (n : ℕ) : Good S (n * d) (n * r) (f ^ n) :=
  ⟨pow_ne_zero _ hf.ne, hf.deg.pow n, by
    intro z hz; rw [map_pow]; exact (hf.low z hz).pow n⟩

theorem Good.root [CharP K p] (hf : Good S (p * d) (p * r) (f ^ p)) :
    Good S d r f := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  refine ⟨(pow_ne_zero_iff hp).mp hf.ne, hf.deg.of_frobenius, fun z hz => ?_⟩
  have h := hf.low z hz
  rw [map_pow] at h
  exact h.of_frobenius

local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

section
variable (i : σ) (k : Fin s)

private theorem degD (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) (d - n * P[k]) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)

private theorem degD' (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) d ((D p i k)^[n] f) :=
  (degD i k hf n).mono (sub_le_self _ (by positivity))

private theorem lowD {z : σ → W p s K} (hf : Low (wt p) r (shift z f)) (n : ℕ) :
    Low (wt p) (r - n * P[k]) (shift z ((D p i k)^[n] f)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply, shift_invDeriv]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)

private theorem preserve {j : σ} {l : Fin s} (hf : D p j l f = 0) (n : ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f, hf]
  exact Function.iterate_fixed (map_zero _) _

private theorem lastD (hf : f ≠ 0) {a : ℕ} (ha : (D p i k)^[a] f = 0) :
    ∃ n < a, (D p i k)^[n] f ≠ 0 ∧ ∀ m > n, (D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] f = 0
    · obtain ⟨n, hn, h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _

private theorem vanishD {a : ℕ} (hf : Deg (wt p) (a * P[k]) f) :
    (D p i k)^[a + 1] f = 0 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (degD i k hf (a + 1))
  rw [sub_neg]
  gcongr
  simp

end

variable [CharP K p] {k l : Fin s} {a : ℕ}

/-- Eliminate one tangent component by forming a Wronskian
with respect to the penultimate tangent component. Its columns are
successive top derivatives. Column zero (no top differentiation)
retains index at least the original minus the penultimate derivative costs,
so the determinant also does. No truncation of Witt vectors. -/
theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf : Good S (a * P[k]) r f) :
    ∃ g, Good S (jump a * P[k]) (r - a * P[l]) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf.ne (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, ⟨hne', ?_, ?_⟩, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * P[k]) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    refine (Deg.det (c := fun _ => _) hM).mono ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro z hz
    rw [AlgHom.map_det]
    refine Low.det_col (wt_nonneg p) 0 (fun x => (lowD i l (hf.low z hz) x.val).mono ?_)
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

theorem double_le_jump (a : ℕ) : a + a ≤ jump a := by
  cases a with
  | zero => simp [jump]
  | succ a =>
    rw [jump, ← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf : Good S (a * P[k]) r f) (t : Finset σ) :
    ∃ g, Good S (jump^[t.card] a * P[k]) (r - jump^[t.card] a * P[l]) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, hkill⟩ := ih
    obtain ⟨q, hq, hqi, hpres⟩ := eliminate hkl i hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

local notation "b" => Fintype.card σ

theorem double_iterate_le_rise (n a : ℕ) : 2 * jump^[n] a ≤ rise n a :=
  Nat.mul_le_mul_right _ (by omega)

/-- Eliminate all and take a power to build in some room for
further losses of index. -/
theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise b a ≤ p) (hf : Good S (a * P[k]) P[k] f) :
    ∃ g, Good S (rise b a * P[k]) ((b + 1 : ℝ) * P[k]) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq, hkill⟩ := eliminate_set hkl hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, (hq.pow (2 * (b + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (P[k]), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise b a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]

variable [NeZero s]

/-- Kill the base derivations by taking cheap further derivatives.
The top kills ensure nilpotency with exponent at most `p ^ k`. -/
theorem kill_base (hf : Good S d r f) (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, Good S d (r - t.card * P[k]) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg.ne he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, ⟨hne, degD' i 0 hg.deg _, ?_⟩,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · intro z hz
      refine (lowD i 0 (hg.low z hz) n).mono ?_
      rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        add_mul, one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n

/-- The level descent. -/
theorem descend [PerfectRing K p] [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise b a ≤ p) (hf : Good S (a * P[k]) P[k] f) :
    ∃ g, Good S (rise b a * P[l]) P[l] g := by
  obtain ⟨q, hq, hkill⟩ := eliminate_all hkl ha hf
  obtain ⟨u, hu, _, hbase⟩ := kill_base hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  exact ⟨g, hu.root⟩

end OAI.NumberTheory.ABC.Zero
end
end
end

section
-- module Solutions.OAIQ843VT.ABC_Zero_Main
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projection of points of high index

Section 3, high-index projection lemma (`wit:zero`).
For the interface and specialization see `ABC.Zero.Statement`.
Proofs: `projection` and `badBound`. In particular:

* A nonzero scalar polynomial on finitely many Witt variables, length `s ≥ 1`,
  of degree at most `a * p^(s-1)`, cannot have index ≥ `p^(s-1)` at points
  whose bases are sufficiently generic: a nonzero ordinary polynomial of bounded
  degree vanishes on those bases. Here `a` is a natural number, the
  characteristic `p` is large in terms of `a`, `s` and the number of variables,
  and we work over a perfect field.
* The single-Witt-variable
  consequence bounds the number of distinct bases by `(8 * a) ^ (2 ^ s)`.
* Thus we use the manuscript's `δ = 1`; the existence result for
  other thresholds `δ > 0` would follow by taking a fixed power first.
  For a single variable our degree recursion at `δ = 1` agrees with
  (`wit:recursion`) for the integral initial `a`. We do not target
  the specific quantitative recursion for general `δ`.

## Proof overview

Degree and index as in §2: use polynomial weights, cost `p^k` for
each variable's slot `k`, with degree bound an upper weight bound
and high index at `z` a lower weight bound after translating by `z`.
Invariant derivatives are defined using formal Witt translation
(`ABC.Witt.Translate`). They commute, and lower degree and cost
index according to weight (`ABC.Witt.TranslateBounds`).

Our proof of (`wit:zero`) follows the manuscript's strategy (determinant
elimination and then extraction of p-th powers) but makes some changes:
rather than successively shortening the Witt length, we retain all
slots, but decrease the working level `k` from `s-1` to zero. We work
with tangent derivations `D` (particular invariant derivatives), one
for each variable-slot pair, instead of ordinary coordinate expansions.

* `Tangent`: Iterating such a derivation p times gives the one for the
  next slot, when there is one. We prove this with the finite difference
  operator (`Difference`): its p-th iterate, for a translation by
  the pure-slot pulse with value `t`, has `t^p` coefficient corresponding
  to p-fold composed derivation; on the other hand it's one difference for
  the translation by p times that pulse, i.e. by a pulse in the next slot
  with value `t^p`. Also, if all base tangents kill a polynomial then
  it's a p-th power: all tangents kill it by the iterate identity, and
  they give a frame at zero (`Root`).
* `Eliminate`: Suppose at level `k > 0` we have a nonzero polynomial
  of degree ≤ `a * p^k` with index ≥ `p^k` on points of interest.
  To eliminate a variable's level-`k` tangent `Q`, take `D` one level
  below, so `Q = D^[p]`. We pass from a polynomial `f` to the
  Wronskian (for `D`) of the sequence `Q^[j] f` through last nonzero.
  This is killed by `Q` (column shift) and nonzero (`Wronskian`:
  if zero then all higher derivative rows share a common annihilator;
  impossible since the rows for orders divisible by `p` give a triangular
  invertible matrix over the fraction field). This determinant uses a
  bounded number of rows/columns due to degree. Its first column retains the
  index bound up to a cost proportional to `p^(k-1)`. See also
  `Bounds` for elementary weight bounds.
  After all variables the polynomial has all level-`k` tangents killed
  and index ≥ `p^k/2` if `p` is large. Raise it to the power
  `2 * (b+1)`, for `b` variables. Next apply base tangents repeatedly
  while the polynomial stays nonzero. Since their `p^k` iterates kill
  this polynomial, this costs ≤ `b * p^k` in index. We can then take
  a p-th root. Now we are at level `k-1`, index ≥ `p^(k-1)`,
  degree ≤ `rise b a * p^(k-1)`.
* This file: iterate down to level zero. The resulting degree bound
  implies the polynomial depends only on bases; this solves the
  projection problem. For one variable, count roots.

Each step during the descent is a polynomial identity or bound at
fixed `p`, with explicit dependence on constants. The sufficiently-large-`p`
threshold is taken uniformly, even with coefficients depending on `p`.
-/

section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial

variable {σ K : Type*} [Fintype σ] [Field K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]

private theorem le_jump_iter (n a : ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))

theorem le_rise_iter (b n a : ℕ) : a ≤ (rise b)^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans (le_trans (le_jump_iter b _) (le_trans ?_ (double_iterate_le_rise ..)))
    omega

/-- Iterate the descent. -/
theorem project {S : Set (σ → W p s K)} {f : WP σ s K}
    (k a : ℕ) (hk : k < s) (ha : (rise (Fintype.card σ))^[k] a < p)
    (hf : Good S (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧
      g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      ∀ z ∈ S, eval (fun i => (z i).slot 0) g = 0 := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    refine ⟨g, fun h => hf.ne (by rw [h, map_zero]), (deg_one_nat_iff _).mp hd, ?_⟩
    intro z hz
    have he := (hf.low z hz).constantCoeff_eq_zero zero_lt_one
    rw [constantCoeff_shift, waeval, aeval_rename] at he
    exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf
    exact ih _ (by omega) ha hq

/-- Projection lemma, with our constants and hypotheses. -/
theorem projection : Projection := by
  intro s _ σ _ A
  filter_upwards [eventually_gt_atTop ((rise (Fintype.card σ))^[s - 1] A)] with p hp
  intro _ K _ _ _ f hn hd
  exact project (S := {z | Low (wt p) _ (shift z f)}) (s - 1) A
    (Nat.sub_lt (NeZero.pos s) (by decide)) hp ⟨hn, hd, fun _ h => h⟩

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ843VT.GeneralLinear_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal, permutation and inverse-transpose matrices -/

section
noncomputable section
open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

namespace Gn

variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S]

lemma val_perm (w : Equiv.Perm (Fin n)) :
    (perm R w).val = (w⁻¹).permMatrix R := rfl

lemma perm_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    perm R w i j = if i = w j then 1 else 0 := by
  simp [val_perm, Equiv.symm_apply_eq]

variable (f : R →+* S)

theorem map_perm (w : Equiv.Perm (Fin n)) :
    map f (perm R w) = perm S w := by
  ext i j
  simp [perm_apply, apply_ite f]

end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end
end

section
-- module Solutions.OAIQ843VT.GeneralLinear_Unitriangular
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unipotent subgroups from root patterns (strict partial orders) -/

section
noncomputable section

open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

namespace Pattern

variable {m n : ℕ} (r : Pattern n)

variable {R : Type} [CommRing R]

namespace Fits

variable {r} {A B : Mat n n R}

lemma diag (ha : r.Fits A) (i) : A i i = 1 := by rw [ha (r.irrefl i), one_apply_eq]

lemma det (ha : r.Fits A) : A.det = 1 := by
  have h : BlockTriangular A r.rank := by
    intro i j hij
    rw [ha (fun l => lt_asymm hij (r.rank_lt l))]
    exact one_apply_ne (ne_of_apply_ne _ hij.ne')
  rw [h.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : A.toSquareBlock r.rank a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change r.rank i = a at hi; change r.rank j = a at hj
    rw [one_apply]
    change A i j = _
    rw [ha (fun l => (r.rank_lt l).ne (hi.trans hj.symm))]
    simp [one_apply]
  rw [this, det_one]

end Fits

lemma mem_grp (g : Gn n R) : g ∈ r.grp R ↔ r.Fits g.val := .rfl

end Pattern

namespace Gn
variable {m n : ℕ} {R : Type} [CommRing R]

lemma mem_N (g : Gn n R) :
    g ∈ N n R ↔ ∀ ⦃i j⦄, j ≤ i → g i j = (1 : Mat n n R) i j := by
  simp [N, Pattern.mem_grp, Pattern.Fits]

@[simp] lemma tinv_perm (w : Equiv.Perm (Fin n)) :
    tinv (perm R w) = perm R w := by
  apply Units.ext; ext
  rw [val_tinv, ← map_inv, transpose_apply, perm_apply, perm_apply]
  simp [Equiv.eq_symm_apply, eq_comm]

end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end
end

section
-- module Solutions.OAIQ843VT.GeneralLinear_Bruhat
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaussian elimination and Bruhat decomposition

A single pivoting lemma underlies Bruhat, Cartan and Iwasawa (finite place).
For a pair of row/column operation groups with suitable pivot criterion,
reduce any rectangular matrix to a weighted partial permutation matrix.
-/

section
noncomputable section
set_option autoImplicit false

open Matrix

namespace OAI.LinearAlgebra.GeneralLinear.Elimination
variable {F : Type} [Field F] {m n : ℕ}

lemma val_left (A : Mat m n F) (i j) :
    (left A i j).val = 1 - op i (fun r => A r j / A i j) := rfl

lemma val_left_inv (A : Mat m n F) (i j) :
    ((left A i j)⁻¹).val = 1 + op i (fun r => A r j / A i j) := rfl

lemma val_right (A : Mat m n F) (i j) :
    (right A i j).val = 1 - (op j fun c => A i c / A i j)ᵀ := by
  simp only [right, Gn.val_tinv, inv_inv, val_left, transpose_sub, transpose_one, transpose_apply]

lemma mul_transpose_op (A : Mat m n F) (j : Fin n) (z : Fin n → F) (r c) :
    (A * (op j z)ᵀ) r c = if c = j then 0 else z c * A r j := by
  rw [← transpose_apply (A * (op j z)ᵀ) c r, transpose_mul, transpose_transpose, op_mul, transpose_apply]

lemma clearPivot_apply {A : Mat m n F} {i j} (h : A i j ≠ 0) (r c) :
    clearPivot A i j r c =
    if r = i ∧ c = j then A i j else A r c - (A r j * A i c / A i j) := by
  rw [clearPivot, val_left, val_right, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one]
  simp only [Matrix.sub_apply, op_mul, mul_transpose_op]
  by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc, h]
  field_simp

variable {A : Mat m n F} {i r : Fin m} {j c : Fin n}

lemma Bad.row (h : Bad A i j) (hc : A i c ≠ 0) : Bad A i c :=
  if e : j = c then e ▸ h else ⟨hc, fun hi => h.ne (hi.row e)⟩
lemma Bad.col (h : Bad A i j) (hr : A r j ≠ 0) : Bad A r j :=
  if e : i = r then e ▸ h else ⟨hr, fun hi => h.ne (hi.col e)⟩

lemma isolated_clearPivot (h : A i j ≠ 0) : Isolated (clearPivot A i j) i j :=
  ⟨by simpa [clearPivot_apply h], fun _ hc => by simp [clearPivot_apply h, hc, h],
    fun _ hr => by simp [clearPivot_apply h, hr, h]⟩

lemma clearPivot_preserves (h : Bad A i j) (hrc : Isolated A r c) :
    Isolated (clearPivot A i j) r c := by
  have hr : i ≠ r := by
    rintro rfl; exact (h.row hrc.ne).not_iso hrc
  have hc : j ≠ c := by
    rintro rfl; exact (h.col hrc.ne).not_iso hrc
  constructor
  · simpa [clearPivot_apply h.ne, hr.symm, hrc.row hc] using hrc.ne
  · intro c' hc'
    simp [clearPivot_apply h.ne, hr.symm, hrc.row hc, hrc.row hc']
  · intro r' hr'
    simp [clearPivot_apply h.ne, hc.symm, hrc.col hr, hrc.col hr']

lemma Pivotable.exists_reduced {H : Subgroup (Gn m F)} {K : Subgroup (Gn n F)}
    (h : Pivotable H K) (A : Mat m n F) :
    ∃ x ∈ H, ∃ y ∈ K, Reduced (x.val * A * y.val) := by
  let s (B : Mat m n F) : Set (Fin m × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ K, t = s (x.val * A * y.val)}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, K.one_mem, rfl⟩
  let B := x.val * A * y.val
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := h B ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, K.mul_mem hy hR, by
      simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B i j) ⊆ s B :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))

lemma exists_perm_term (g : Gn n F) : ∃ w : Equiv.Perm (Fin n), ∀ j, g (w j) j ≠ 0 := by
  have h := GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_apply] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨w, fun j h0 => hw ?_⟩
  rw [Finset.prod_eq_zero (f := fun i => g (w i) i) (Finset.mem_univ j) h0, smul_zero]

lemma Reduced.monomial {g : Gn n F} (h : Reduced g.val) :
    ∃ a w, g = Gn.diag a * Gn.perm F w := by
  obtain ⟨w, hw⟩ := exists_perm_term g
  refine ⟨fun i => Units.mk0 _ (hw (w.symm i)), w, Units.ext ?_⟩
  ext i j
  rw [Units.val_mul, Gn.val_diag, diagonal_mul, Gn.perm_apply]
  split
  next e => simp [e]
  next e => rw [mul_zero]; exact (h (hw j)).col e

lemma Pivotable.decomp {H K : Subgroup (Gn n F)} (h : Pivotable H K) (g : Gn n F) :
    ∃ x ∈ H, ∃ y ∈ K, ∃ a w, g = x * Gn.diag a * Gn.perm F w * y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_reduced g.val
  obtain ⟨a, w, he⟩ := Reduced.monomial (g := x*g*y) hxy
  exact ⟨_, H.inv_mem hx, _, K.inv_mem hy, a, w, by rw [mul_assoc _ (Gn.diag a), ← he]; simp [mul_assoc]⟩

lemma left_mem_N (hi : ∀ r, i < r → A r j = 0) : left A i j ∈ Gn.N m F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_left, Matrix.sub_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hi r (lt_of_le_of_ne hs h.symm)]
  · simp

lemma right_mem_N (hj : ∀ c, c < j → A i c = 0) : right A i j ∈ Gn.N n F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_right, Matrix.sub_apply, transpose_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hj s (lt_of_le_of_ne hs h)]
  · simp

lemma exists_best {α : Type} [LinearOrder α] (f : Fin m → Fin n → α)
    (h : ∃ i j, Bad A i j) :
    ∃ i j, Bad A i j ∧
      (∀ r, A r j ≠ 0 → f r j ≤ f i j) ∧ (∀ c, A i c ≠ 0 → f i c ≤ f i j) := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨⟨i, j⟩, hij, hb⟩ := Set.exists_max_image {ij : Fin m × Fin n | Bad A ij.1 ij.2}
    (fun ij => f ij.1 ij.2) (Set.toFinite _) ⟨(i, j), h⟩
  change Bad A i j at hij
  exact ⟨i, j, hij, fun r h => hb (r, j) (hij.col h), fun c h => hb (i, c) (hij.row h)⟩

lemma pivotable_N {K : Subgroup (Gn n F)} {α : Type} [LinearOrder α]
    (f : Mat m n F → Fin m → Fin n → α)
    (hf : ∀ A i j, A i j ≠ 0 → (∀ c, A i c ≠ 0 → f A i c ≤ f A i j) → right A i j ∈ K) :
    Pivotable (Gn.N m F) K := by
  intro A h
  obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => toLex (i, f A i j)) h
  refine ⟨i, j, hij, left_mem_N ?_, hf _ _ _ hij.ne ?_⟩
  · intro r hr
    by_contra hn
    rcases Prod.Lex.le_iff.mp (hL r hn) with h|⟨h, -⟩
    · exact hr.not_gt h
    · exact hr.ne' h
  · intro c hc
    simpa [Prod.Lex.le_iff] using hR c hc

lemma pivotable_bruhat : Pivotable (Gn.N m F) (Gn.N n F) :=
  pivotable_N (fun _ _ j => OrderDual.toDual j) fun _ _ _ _ h =>
    right_mem_N fun c hc => by_contra fun hn => hc.not_ge (h c hn)

end OAI.LinearAlgebra.GeneralLinear.Elimination

namespace OAI.LinearAlgebra.GeneralLinear.Gn
variable {F : Type} [Field F] {n : ℕ}

/-- Bruhat decomposition over any field. -/
theorem bruhat (g : Gn n F) :
    ∃ x ∈ N n F, ∃ y ∈ N n F, ∃ a w, g = x * diag a * perm F w * y :=
  Elimination.pivotable_bruhat.decomp g

end OAI.LinearAlgebra.GeneralLinear.Gn
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Fields_Core
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Field rank calculus

Shared wrappers around `IntermediateField`, algebraic independence and transcendence
degree, convenient to work in a fixed ambient field. No characteristic hypotheses needed.
-/

section
noncomputable section

universe u v w

open Set Function Cardinal

namespace IntermediateField

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

/-! ## Adjoining to an intermediate field -/

/-! ## Change of base -/

/-! ## Algebraic closure -/

theorem map_mem_acl (f : E →ₐ[F] E') :
    f x ∈ (K.map f).acl ↔ x ∈ K.acl :=
  mem_acl.trans ((isAlgebraic_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv
    (fun _ => rfl)).trans mem_acl.symm)

theorem map_acl_le (f : E →ₐ[F] E') (K : IntermediateField F E) :
    K.acl.map f ≤ (K.map f).acl :=
  map_le_iff_le_comap.mpr fun _ h => (map_mem_acl f).mpr h

/-! ## Finitary character -/

/-! ## Relative transcendence degree -/

open AlgebraicIndependent

variable {I : Type u} {a : I → E}

theorem matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff

theorem matroid_closure : (matroid F E).closure s = ((adjoin F s).acl : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]

/-! ## Independence criteria and bases -/

theorem exists_basis_subset (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent F ((↑) : t → E) ∧ s ⊆ (adjoin F t).acl := by
  obtain ⟨t, h⟩ := (matroid F E).exists_isBasis s
  refine ⟨t, h.subset, matroid_indep.mp h.indep, ?_⟩
  rw [← matroid_closure]
  exact h.subset_closure

/-! ## Changing generators -/

end IntermediateField
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Fields_Automorphism
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Homogeneity of algebraically closed fields

Main results:

* `exists_algHom_tb` and `exists_equiv_tb`: prescribe images on a transcendence basis.
* `exists_extend`: extend a homomorphism from a small subfield to a field automorphism.
* `fixed_iff`: fixed elements under all automorphisms, in characteristic zero.
-/

section
noncomputable section

open Function Set IntermediateField Cardinal

universe u v

namespace OAI.NumberTheory.Transcendence.Fields

variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}

theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..

theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)

end OAI.NumberTheory.Transcendence.Fields
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Fields_Kaehler
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Differentials realize the algebraic matroid in characteristic zero

Small API for algebraic independence, algebraicity, closure, change of base
and transcendence degrees via differentials.
-/

section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Fields

open IntermediateField Set KaehlerDifferential Module

variable {F : Type*} {E : Type u} [Field F] [Field E] {ι : Type*}

variable [Algebra F E]
  {s t : Set E} {x : E} {a : ι → E} {K L M : IntermediateField F E}

theorem dSpan_mono (h : s ⊆ t) : dSpan F s ≤ dSpan F t :=
  Submodule.span_mono (image_mono h)

variable [CharZero E]


/-! ## Change of base -/

section
omit [CharZero E]

variable (K)

theorem dProj_D (x : E) : dProj K (D F E x) = D K E x :=
  map_D F K E E x

theorem ker_dProj : LinearMap.ker (dProj K) = dSpan F (K : Set E) := by
  refine le_antisymm ?_ (dSpan_le.mpr fun x hx => ?_)
  · have h : (⊤ : Submodule K Ω[K⁄F]) ≤
        ((dSpan F (K : Set E)).restrictScalars K).comap (KaehlerDifferential.map F F K E) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      erw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (x := (x : E)) (s := (K : Set E)) x.2
    rw [dProj, ← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@h y trivial)
  rw [LinearMap.mem_ker, dProj_D]
  exact (D K E).map_algebraMap ⟨x, hx⟩

theorem li_dProj_iff {v : ι → Ω[E⁄F]} :
    LinearIndependent E (dProj K ∘ v) ↔ LinearIndependent E v ∧
      Disjoint (Submodule.span E (range v)) (dSpan F (K : Set E)) := by
  rw [← ker_dProj]
  exact ⟨fun h => ⟨h.of_comp _, Submodule.range_ker_disjoint h⟩,
    fun ⟨hi, hd⟩ => hi.map hd⟩

end

theorem ai_field_iff :
    AlgebraicIndependent K a ↔ AlgebraicIndependent F a ∧
      Disjoint (dSpan F (range a)) (dSpan F (K : Set E)) := by
  have he : D K E ∘ a = dProj K ∘ (D F E ∘ a) :=
    funext fun i => (dProj_D K (a i)).symm
  rw [ai_iff_li_differential, ai_iff_li_differential, he, li_dProj_iff, dSpan_range]


/-! ## Derivations -/

end OAI.NumberTheory.Transcendence.Fields
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Fields_Disjoint
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic disjointness and linear disjointness

Characterization via differentials and relative change-of-base calculus.
In characteristic zero over an algebraically closed base this agrees with
linear disjointness.
-/

section
noncomputable section

universe u

namespace IntermediateField

open OAI.NumberTheory.Transcendence.Fields Set Module Cardinal

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {K L A B C : IntermediateField F E} {ι : Type*} {a : ι → E}

/-! ## Differential criterion -/

section

variable [CharZero E]

theorem algebraicDisjoint_iff :
    A.AlgebraicDisjoint B ↔ Disjoint (dSpan F (A : Set E)) (dSpan F (B : Set E)) := by
  constructor
  · intro h
    obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
    have := (ai_field_iff.mp (h hi (fun x => ht x.2))).2
    rw [Subtype.range_coe] at this
    exact this.mono_left (dSpan_le_iff.mpr hs)
  intro h I x hx hm
  exact ai_field_iff.mpr ⟨hx, h.mono_left (dSpan_mono (range_subset_iff.mpr hm))⟩

namespace AlgebraicDisjoint

theorem of_ai (ha : AlgebraicIndependent B a) (hs : A ≤ (adjoin F (range a)).acl) :
    A.AlgebraicDisjoint B :=
  algebraicDisjoint_iff.mpr ((ai_field_iff.mp ha).2.mono_left (dSpan_le_iff.mpr hs))

/-! ## Linear disjointness -/

theorem liftDeriv (h : A.AlgebraicDisjoint B) (d : Derivation F B B) :
    ∃ d' : Derivation F E E, (∀ x : B, d' x = d x) ∧ ∀ x ∈ A, d' x = 0 := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
  obtain ⟨d', hd, hv⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation
    (h hi (fun x => ht x.2)) d (fun _ => 0)
  exact ⟨d', hd, fun x hx => OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
    (mem_acl.mp (hs hx)) (fun y hy => hv ⟨y, hy⟩)⟩

/-- Coefficients of a normalized relation are algebraic. -/
theorem coeff_alg (h : A.AlgebraicDisjoint B) (ha : LinearIndependent B a)
    (hm : ∀ i, a i ∈ A) (s : Finset ι) (c : ι → B)
    (hc : ∑ i ∈ s, c i • a i ∈ A) :
    ∀ i ∈ s, IsAlgebraic F (c i) := by
  intro i hi
  refine OAI.NumberTheory.Transcendence.FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_
  obtain ⟨d', hB, hA⟩ := h.liftDeriv d
  apply linearIndependent_iff'.mp ha s (fun j => d (c j)) _ i hi
  rw [← hA _ hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (d (c j) : E) * a j = d' ((c j : E) * a j)
  rw [d'.leibniz, hB, hA _ (hm j)]
  simp [mul_comm]

theorem span_alg (h : A.AlgebraicDisjoint B) {s : Set E} (hs : s ⊆ A)
    {x : E} (hx : x ∈ A) (hxs : x ∈ Submodule.span B s) :
    x ∈ Submodule.span ↥(B ⊓ algebraicClosure F E) s := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent B s
  rw [← he, ← Subtype.range_coe (s := t)] at hxs
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxs
  refine Submodule.sum_mem _ fun i hi' => ?_
  have hc := (h.coeff_alg hi (fun j => hs (ht j.2)) _ _ hx i hi').isIntegral
  have hm : (c i : E) ∈ B ⊓ algebraicClosure F E :=
    ⟨(c i).2, mem_algebraicClosure_iff.mpr (hc.map B.val).isAlgebraic⟩
  exact (Submodule.span ↥(B ⊓ algebraicClosure F E) s).smul_mem ⟨_, hm⟩ (Submodule.subset_span (ht i.2))

theorem li_of_li_alg (h : A.AlgebraicDisjoint B)
    (ha : LinearIndependent ↥(B ⊓ algebraicClosure F E) a) (hm : ∀ i, a i ∈ A) :
    LinearIndependent B a := by
  rw [linearIndependent_iff_notMem_span] at ha ⊢
  refine fun i hx => ha i (h.span_alg ?_ (hm i) hx)
  rintro _ ⟨j, -, rfl⟩
  exact hm j

theorem ld_of_ld_alg (h : A.AlgebraicDisjoint B)
    (halg : A.LinearDisjoint ↥(B ⊓ algebraicClosure F E)) : A.LinearDisjoint B := by
  let b := Module.Free.chooseBasis F A
  apply LinearDisjoint.of_basis_left b
  exact h.li_of_li_alg (halg.linearIndependent_left b.linearIndependent) fun i => (b i).2

theorem linearDisjoint [IsAlgClosed F] (h : A.AlgebraicDisjoint B) : A.LinearDisjoint B := by
  apply h.ld_of_ld_alg
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F E), inf_bot_eq]
  exact LinearDisjoint.bot_right _

end AlgebraicDisjoint

end

/-! ## Relative disjointness -/

end IntermediateField

/-! ## Persistence of polynomial relations -/
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_TopAlgebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularity and algebraic operations

For ringed spaces, regularity API including testing on generators.
-/

section

namespace OAI.NumberTheory.Transcendence.ModSh

open Filter Topology
open scoped TensorProduct

variable {X : Type} [TopologicalSpace X] {x : X} {U : Set X} {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {ι : Type*} [Finite ι]

variable {s : M.Raw} {t : N.Raw}

lemma Alt.regAt (f : M.Alt N ι) {v : ι → M.Raw} (hv : ∀ i, M.RegAt x (v i)) :
    N.RegAt x (fun y ↦ f y (fun i ↦ v i y)) :=
  f.toMulti.regAt hv

end OAI.NumberTheory.Transcendence.ModSh
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Wedge_Basis
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bases for exterior powers

Transfer the Mathlib basis to `Wedge`. Also the volume isomorphism for
a finite free module with chosen basis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Wedge

open Module Set

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} {n a : ℕ}

lemma volume_smul (b : Basis (Fin n) R M) (x : Wedge R n M) :
    volume b x • wedge R n b = x :=
  (volume b).symm_apply_apply x

end OAI.NumberTheory.Transcendence.Wedge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_ExteriorTop
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior powers on ringed spaces

Regularity and vector bundle criteria.
-/

section

namespace OAI.NumberTheory.Transcendence.ModSh

open Wedge (wedge)
open Set

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X} {U : Set X} {n : ℕ}

lemma regAt_wedge (M : ModSh R) {v : Fin n → M.Raw}
    (hv : ∀ i, M.RegAt x (v i)) :
    (M.exterior n).RegAt x (fun y ↦ wedge (R y) n (fun i ↦ v i y)) :=
  (M.wedgeSh n).regAt hv

end OAI.NumberTheory.Transcendence.ModSh
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Scheme_Sheaf
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ringed space of a scheme

* `X.𝒪` : the structure sheaf as a `RingSh`. Thus a sheaf of modules
  on `X` can be presented by `ModSh X.𝒪`.
* `f.map𝒪` : the induced morphism of ringed spaces
* `X.secEquiv` : recovers Mathlib sections via `X.𝒪.Sec`,
  compatibly with restrictions and maps
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0})

variable {X}

lemma RegAt.smul {M : ModSh X.𝒪} {x : X} {s : X.Raw} {t : M.Raw}
    (h : X.RegAt x s) (ht : M.RegAt x t) :
    M.RegAt x (s • t) := h.to𝒪.smul ht

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Criterion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates, charts and the tangent criterion

* Every partial coordinate system is finite and can be extended to a chart:
  `Coord.finite`, `Coord.exists_chart`. In particular a smooth morphism
  has étale coordinates locally: `SmoothAt.exists_chart`, `SmoothAt.exists_affineSpace`.
  Relative dimension is locally constant.
* At a smooth point, the coordinate property is equivalent to surjectivity
  on tangent spaces, the chart property to bijectivity. Similarly for
  smoothness and étaleness of any morphism between smooth schemes,
  `smoothAt_iff_surjective_relD`, `etaleAt_iff_bijective_relD`.
  These tests work even with points valued in a local ring.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {x : X}
  {ι : Type*} {z : ι → X.Os x}

lemma SmoothAt.eventually_rdim (h : f.SmoothAt x) :
    ∀ᶠ y in 𝓝 x, f.rdim y = f.rdim x := by
  obtain ⟨z, hz, hc⟩ := h.exists_chart_raw
  exact (hc.eventually z hz).mono fun y hy => hy.rdim.trans (Nat.card_fin _)

lemma isLocallyConstant_rdim (f : X ⟶ S) [Smooth f] :
    IsLocallyConstant f.rdim :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x => (f.smoothAt x).eventually_rdim

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MatrixApprox_PiKronecker
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite Kronecker products

Basic API for Kronecker products indexed by a finite type.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix Function

variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}

section
variable [CommMonoid R]

theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib

theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]

theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm

end

section
variable [CommMonoidWithZero R]

theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]

end

section
variable [CommSemiring R]

variable [DecidableEq ι]

theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))

end

/-! ## Tensor coordinates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_Smooth
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Further lemmas on smoothness

* Generic smoothness in characteristic zero.
* Smoothness of morphisms with transitive symmetry.
* Preservation of reducedness.
-/

section

namespace OAI.NumberTheory.Transcendence

open Function

variable {R S : Type*} [CommRing R] [CommRing S]

section Generic

-- Also used privately in Shared.FieldDerivation.
theorem formallySmooth_charZero (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

end Generic

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_TensorPower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concrete tensor powers

API specializes `MatrixApprox.piKronecker` to all factors the same.

* `tmat d A`: tensor-power matrix for slots indexed by `d`.
* `tspace d V`: submodule generated by pure tensors from `V`.
* `tLie d A`: infinitesimal action as a sum of slot terms.
* `flatten`: equivalence from tensors of tensors to tensors.

See `Shared.TensorWedge` for alternating tensors, `Shared.TensorAnalysis` for calculus.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TPower

open Matrix Function MatrixApprox
export MatrixApprox (piKVec piKVec_apply)

variable {R S d β ι κ μ : Type*}

section
variable (d) [Fintype d] [CommMonoid R]

theorem tmat_transpose (A : Matrix ι κ R) :
    tmat d (Aᵀ) = (tmat d A)ᵀ := rfl

theorem tmat_smul (a : R) (A : Matrix ι κ R) :
    tmat d (a • A) = a ^ Fintype.card d • tmat d A :=
  piKronecker_smul_const a (fun _ => A)

theorem tmat_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : Matrix ι κ R) (f : F) :
    tmat d (A.map f) = (tmat d A).map f :=
  piKronecker_map (fun _ => A) f

end

variable [Fintype d]

section
variable [CommSemiring R]

theorem tmat_diagonal [DecidableEq ι] (x : ι → R) :
    tmat d (diagonal x) = diagonal (piKVec (fun _ => x)) :=
  piKronecker_diagonal _

end

end OAI.NumberTheory.Transcendence.TPower
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_HorizontalDerivations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal derivations on rational functions

Integrality at ordinary points, logarithmic integrality at infinity,
and specialization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc
open Polynomial
open scoped RatFunc

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

local notation "ι" => algebraMap K[X] K⟮X⟯

namespace SpecZero

variable {x y : K⟮X⟯} {a b : K}

lemma poly (p : K[X]) : SpecZero (ι p) (p.eval 0) :=
  ⟨p, 1, eval_one, rfl, by rw [map_one, mul_one]⟩

lemma const (a : K) : SpecZero (algebraMap K K⟮X⟯ a) a := by
  simpa only [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C, eval_C] using poly (C a)

lemma zero : SpecZero (0 : K⟮X⟯) 0 := by simpa using const (0 : K)

lemma one : SpecZero (1 : K⟮X⟯) 1 := by simpa using const (1 : K)

lemma add (h : SpecZero x a) (h' : SpecZero y b) : SpecZero (x + y) (a + b) := by
  obtain ⟨p, q, hq, rfl, hp⟩ := h
  obtain ⟨r, s, hs, rfl, hr⟩ := h'
  refine ⟨p * s + r * q, q * s, by simp [hq, hs], by simp [hq, hs], ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← hp, ← hr]
  ring

lemma mul (h : SpecZero x a) (h' : SpecZero y b) : SpecZero (x * y) (a * b) := by
  obtain ⟨p, q, hq, rfl, hp⟩ := h
  obtain ⟨r, s, hs, rfl, hr⟩ := h'
  exact ⟨p * r, q * s, by simp [hq, hs], eval_mul, by rw [map_mul, map_mul, ← hp, ← hr]; ring⟩

lemma sum {I : Type*} {s : Finset I} {f : I → K⟮X⟯} {g : I → K}
    (h : ∀ i, SpecZero (f i) (g i)) :
    SpecZero (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  Finset.sum_hom_rel zero (fun i _ _ => (h i).add)

lemma prod {I : Type*} {s : Finset I} {f : I → K⟮X⟯} {g : I → K}
    (h : ∀ i, SpecZero (f i) (g i)) :
    SpecZero (∏ i ∈ s, f i) (∏ i ∈ s, g i) :=
  Finset.prod_hom_rel one (fun i _ _ => (h i).mul)

lemma ne_zero (h : SpecZero x a) (ha : a ≠ 0) : x ≠ 0 := by
  obtain ⟨p, q, -, rfl, hp⟩ := h
  rintro rfl
  have e : p = 0 := RatFunc.algebraMap_injective K (by rw [← hp, zero_mul, map_zero])
  exact ha (by rw [e, eval_zero])

lemma neg (h : SpecZero x a) : SpecZero (-x) (-a) := by
  simpa using (const (-1 : K)).mul h

lemma inv (h : SpecZero x a) (ha : a ≠ 0) : SpecZero x⁻¹ a⁻¹ := by
  have hx := h.ne_zero ha
  obtain ⟨p, q, hq, hp, he⟩ := h
  refine ⟨q * C a⁻¹, p * C a⁻¹, by simp [hp, ha], by simp [hq], ?_⟩
  rw [map_mul, map_mul, ← he, mul_assoc x, inv_mul_cancel_left₀ hx]

lemma div (h : SpecZero x a) (h' : SpecZero y b) (hb : b ≠ 0) :
    SpecZero (x / y) (a / b) := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv hb)

end SpecZero

lemma exists_horizontal [CharZero K] (d : Derivation k K K) : ∃ D, Horizontal d D := by
  have hx : AlgebraicIndependent K (fun _ : Unit => (RatFunc.X : K⟮X⟯)) :=
    algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X
  obtain ⟨D, h, h'⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation hx d (fun _ => 0)
  exact ⟨D, h, h' ()⟩

lemma exists_deriv_extend {F : Type*} [Field F] [Algebra k F]
    (K : Type*) [Field K] [CharZero K] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    (d : Derivation k F F) :
    ∃ D : Derivation k K K, ∀ a : F, D (algebraMap F K a) = algebraMap F K (d a) := by
  have hx : AlgebraicIndependent F (fun _ : Empty => (0 : K)) := algebraicIndependent_empty_type
  obtain ⟨D, h, -⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation hx d (fun _ => 0)
  exact ⟨D, h⟩

namespace Horizontal

variable {d : Derivation k K K} {D : Derivation k K⟮X⟯ K⟮X⟯} (h : Horizontal d D)
include h

lemma poly (p : K[X]) :
    ∃ p' : K[X], D (ι p) = ι p' ∧ p'.natDegree ≤ p.natDegree ∧
      p'.eval 0 = d (p.eval 0) := by
  obtain ⟨p', he, hc⟩ : ∃ p' : K[X], D (ι p) = ι p' ∧ ∀ i, p'.coeff i = d (p.coeff i) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨p', hp, hp'⟩ := hp
      obtain ⟨q', hq, hq'⟩ := hq
      exact ⟨p' + q', by rw [map_add, map_add, map_add, hp, hq],
        fun i => by rw [coeff_add, coeff_add, map_add, hp', hq']⟩
    | monomial n a =>
      refine ⟨monomial n (d a), ?_, fun i => ?_⟩
      · rw [RatFunc.algebraMap_monomial, RatFunc.algebraMap_monomial, D.leibniz,
          D.leibniz_pow, h.var, ← RatFunc.algebraMap_eq_C, h.const]
        simp [mul_comm]
      · rw [coeff_monomial, coeff_monomial]
        split <;> simp
  refine ⟨p', he, natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_), ?_⟩
  · rw [hc, coeff_eq_zero_of_natDegree_lt hi, map_zero]
  · simpa only [coeff_zero_eq_eval_zero] using hc 0

lemma spec_poly (p : K[X]) : SpecZero (D (ι p)) (d (p.eval 0)) := by
  obtain ⟨p', he, -, hc⟩ := h.poly p
  rw [he, ← hc]
  exact SpecZero.poly _

lemma specialize {z : K⟮X⟯} {a : K} (hz : SpecZero z a) :
    SpecZero (D z) (d a) := by
  obtain ⟨p, q, hq, rfl, he⟩ := hz
  have hq0 : q.eval 0 ≠ 0 := by rw [hq]; exact one_ne_zero
  have hs := ((h.spec_poly p).add ((show SpecZero z _ from ⟨p, q, hq, rfl, he⟩).mul
    (h.spec_poly q)).neg).div (SpecZero.poly q) hq0
  rw [← he, D.leibniz, smul_eq_mul, smul_eq_mul, add_comm, neg_add_cancel_left,
    mul_div_cancel_left₀ _ ((SpecZero.poly q).ne_zero hq0)] at hs
  simpa [hq] using hs

end Horizontal

variable (R : ValuationSubring K⟮X⟯) (hR : ∀ a : K, algebraMap K K⟮X⟯ a ∈ R)
include hR

private lemma trivialOn : R.valuation.IsTrivialOn K :=
  .of_le_one _ fun a => (R.valuation_le_one_iff _).mpr (hR a)

lemma poly_mem (ht : RatFunc.X ∈ R) (p : K[X]) : ι p ∈ R := by
  let := trivialOn R hR
  exact (R.valuation_le_one_iff _).mp
    (valuation_le_one_of_valuation_X_le_one K ((R.valuation_le_one_iff _).mpr ht) p)

namespace Horizontal

variable {d : Derivation k K K} {D : Derivation k K⟮X⟯ K⟮X⟯}

lemma finite (h : Horizontal d D) (ht : RatFunc.X ∈ R)
    {z : K⟮X⟯} (hz : z ∈ R) : D z ∈ R := by
  have pm := poly_mem R hR ht
  have hinv : (ι z.denom)⁻¹ ∈ R := by
    obtain ⟨a, b, he⟩ := z.isCoprime_num_denom
    have hn := (map_ne_zero_iff ι (RatFunc.algebraMap_injective K)).mpr z.denom_ne_zero
    rw [← one_div, ← map_one ι, ← he, map_add, map_mul, map_mul, add_div,
      mul_div_cancel_right₀ _ hn, mul_div_assoc, z.num_div_denom]
    exact add_mem (mul_mem (pm _) hz) (pm _)
  obtain ⟨_, hp, -⟩ := h.poly z.num
  obtain ⟨_, hq, -⟩ := h.poly z.denom
  rw [← z.num_div_denom, D.leibniz_div, hp, hq]
  exact mul_mem (pow_mem hinv _) (sub_mem (mul_mem (pm _) (pm _)) (mul_mem (pm _) (pm _)))

lemma infinity (h : Horizontal d D) (ht : RatFunc.X ∉ R)
    {z : K⟮X⟯} (hz : z ≠ 0) : D z / z ∈ R := by
  let := trivialOn R hR
  rw [← R.valuation_le_one_iff, not_le] at ht
  have aux (p : K[X]) (hp : p ≠ 0) : D (ι p) / ι p ∈ R := by
    obtain ⟨p', he, hd, -⟩ := h.poly p
    rw [he]
    by_cases hp' : p' = 0
    · rw [hp', map_zero, zero_div]; exact zero_mem _
    rw [← R.valuation_le_one_iff, map_div₀,
      ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coePolynomial_eq_algebraMap,
      valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X K ht hp,
      valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X K ht hp',
      div_le_one₀ (pow_pos (zero_lt_one.trans ht) _)]
    exact pow_le_pow_right₀ ht.le hd
  have h1 := RatFunc.num_ne_zero hz
  have h2 := z.denom_ne_zero
  convert sub_mem (aux z.num h1) (aux z.denom h2) using 1
  all_goals try with_reducible_and_instances rfl
  have hn := (map_ne_zero_iff ι (RatFunc.algebraMap_injective K)).mpr h1
  have hd := (map_ne_zero_iff ι (RatFunc.algebraMap_injective K)).mpr h2
  conv_lhs => rw [← z.num_div_denom, D.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

end Horizontal
end OAI.NumberTheory.Vojta.Geometry.Arc
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_TensorEvaluation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor evaluation in extension fields

Independence from the frame used.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

lemma deriv_sum_apply {I : Type*} (s : Finset I) (d : I → Derivation k F F) (x : F) :
    (∑ i ∈ s, d i) x = ∑ i ∈ s, d i x := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; rfl

lemma dlog_repr (v : α) (d : Derivation k F F) (i : Fin S.r) :
    (S.e v).repr d i = d (S.y v i) / S.y v i := by
  conv_rhs => rw [← (S.e v).sum_repr d, deriv_sum_apply, Finset.sum_div]
  simp [Derivation.smul_apply, mul_div_assoc, S.dlog_y]

lemma dlog_eval (v : α) (d : Derivation k F F) (z : F) :
    d z / z = ∑ i, (S.e v i z / z) * (d (S.y v i) / S.y v i) := by
  conv_lhs => rw [← (S.e v).sum_repr d, deriv_sum_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Derivation.smul_apply, smul_eq_mul, S.dlog_repr, mul_div_assoc, mul_comm]

variable {E : Type*} [Field E] [Algebra k E] (φ : F →ₐ[k] E)

lemma chain (v : α) (d : Derivation k E E) (z : F) :
    d (φ z) / φ z = ∑ i, φ (S.e v i z / z) * (d (φ (S.y v i)) / φ (S.y v i)) := by
  let := φ.toRingHom.toAlgebra
  let : IsScalarTower k F E := .of_algebraMap_eq (fun a => (φ.commutes a).symm)
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff F]
  intro L
  let d' := LinearMap.compDer L (d.compAlgebraMap F)
  have lm (a : F) (x : E) : L (φ a * x) = a * L x := L.map_smul a x
  have ld (a : F) : L (d (φ a) / φ a) = d' a / a := by
    rw [div_eq_inv_mul, ← map_inv₀, lm, div_eq_inv_mul]
    rfl
  rw [map_sub, sub_eq_zero, map_sum, ld, S.dlog_eval v]
  exact Finset.sum_congr rfl fun i _ => by rw [lm, ld]

lemma expand (v : α) (d : Fin S.d → Derivation k F F) :
    S.t d = ∑ i : Fin S.d → Fin S.r, (∏ j, d j (S.y v (i j)) / S.y v (i j)) *
      S.t (fun j => S.e v (i j)) := by
  conv_lhs => rw [show d = fun j => _ from funext fun j => ((S.e v).sum_repr (d j)).symm]
  rw [S.t.map_sum]
  simp_rw [S.t.map_smul_univ, smul_eq_mul, S.dlog_repr]

lemma eval_eq (d : Fin S.d → Derivation k E E) (v w : α) :
    S.eval φ d v = S.eval φ d w := by
  unfold eval
  -- expand the LHS input coefficients in w, RHS tensor entries in v
  conv_lhs =>
    arg 2; ext i; arg 1; arg 2; ext j; rw [S.chain φ w]
  conv_rhs =>
    arg 2; ext i; arg 2; rw [S.expand v]
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum,
    map_sum, map_prod, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm _ (∏ l, d l _ / _), mul_assoc]

lemma eval_mem (d : Fin S.d → Derivation k E E) (v : α)
    (R : ValuationSubring E) (h : ∀ z : F, z ∈ S.O v → φ z ∈ R)
    (hd : ∀ j i, d j (φ (S.y v i)) / φ (S.y v i) ∈ R) :
    S.eval φ d v / (φ (S.h v)) ^ S.N ∈ R := by
  rw [eval, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_assoc, div_eq_inv_mul, ← map_pow, ← map_inv₀, ← map_mul]
  exact mul_mem (prod_mem fun j _ => hd j _) (h _ (S.t_cost v i))

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_ValuativeCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The valuative criterion for integrality
-/

namespace OAI.NumberTheory.Vojta

lemma isIntegral_of_mem_valuationSubrings (R : Type*) [CommRing R]
    {F : Type*} [Field F] [Algebra R F] (x : F)
    (h : ∀ V : ValuationSubring F, (∀ r, algebraMap R F r ∈ V) → x ∈ V) :
    IsIntegral R x := by
  let S := integralClosure R F
  have : IsIntegrallyClosedIn S.toSubring F := inferInstanceAs (IsIntegrallyClosedIn S F)
  change x ∈ S.toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := S.toSubring), Subring.mem_iInf]
  rintro ⟨V, hV⟩
  exact h V fun r => hV (S.algebraMap_mem r)

end OAI.NumberTheory.Vojta
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_PolynomialTrajectories
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# No primitive polynomial trajectories

The negative twist and the valuative bounds rule out nonconstant
polynomial trajectories avoiding the boundary.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)
open Polynomial hiding map_ne_zero
open scoped RatFunc

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "J" => algebraMap K[X] K⟮X⟯
local notation "ιK" => algebraMap K K⟮X⟯

private lemma everywhere (z : K⟮X⟯)
    (hz : ∀ R : ValuationSubring K⟮X⟯, (∀ a, ιK a ∈ R) → z ∈ R) :
    ∃ a : K, ιK a = z := by
  change z ∈ (⊥ : IntermediateField K K⟮X⟯)
  exact (isIntegral_of_mem_valuationSubrings K z hz).mem_intermediateField_of_minpoly_splits
    ((IsAlgClosed.splits _).map _)

private lemma degree_of_dvd (P : ι → K[X])
    (hprim : ¬ ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0)
    (f : K[X]) (hf : ∀ i ∈ S.B, f ∣ P i) : _root_.Polynomial.degree f = 0 := by
  by_contra hn
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hn
  exact hprim ⟨a, fun i hi => ha.dvd (hf i hi)⟩

private lemma prim_ideal (P : ι → K[X])
    (hprim : ¬ ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0) :
    Ideal.span (P '' S.B) = ⊤ := by
  obtain ⟨⟨f, hf⟩⟩ := (inferInstance : (Ideal.span (P '' S.B)).IsPrincipal)
  change _ = Ideal.span {f} at hf
  rw [hf, Ideal.span_singleton_eq_top, isUnit_iff_degree_eq_zero]
  apply S.degree_of_dvd P hprim
  intro i hi
  rw [← Ideal.mem_span_singleton, ← hf]
  exact Ideal.subset_span ⟨i, hi, rfl⟩

variable [Algebra k K]

section Evaluation
variable (φ : F →ₐ[k] K⟮X⟯) (P : ι → K[X])
  (hone : algebraMap K[X] K⟮X⟯ (P S.one) ≠ 0)
  (hx : ∀ i, φ (S.x i) = algebraMap K[X] K⟮X⟯ (P i) / algebraMap K[X] K⟮X⟯ (P S.one))
  (hprim : ¬ ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0)
include hone hx hprim

private lemma avoid (R : ValuationSubring K⟮X⟯) (hR : ∀ a, ιK a ∈ R)
    (ht : RatFunc.X ∈ R) (v : α) (hv : ∀ z, z ∈ S.O v ↔ φ z ∈ R) :
    S.x (S.p v) / S.x (S.q v) ∈ S.O v := by
  have aux (f : K[X]) : J f / J (P (S.q v)) ∈ R := by
    have hm : f ∈ Submodule.span K[X] (P '' S.B) :=
      show f ∈ Ideal.span (P '' S.B) from (S.prim_ideal P hprim).symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun f _ => J f / J (P (S.q v)) ∈ R) ?_ ?_ ?_ ?_ hm
    · intro f hf
      obtain ⟨i, hi, rfl⟩ := hf
      have h := S.xq_pivot v i hi
      rw [hv, map_div₀, hx, hx, div_div_div_cancel_right₀ hone] at h
      exact h
    · rw [map_zero, zero_div]; exact zero_mem _
    · intro _ _ _ _ h h'
      rw [map_add, add_div]; exact add_mem h h'
    · intro a _ _ h
      rw [smul_eq_mul, map_mul, mul_div_assoc]
      exact mul_mem (poly_mem R hR ht a) h
  rw [hv, map_div₀, hx, hx, div_div_div_cancel_right₀ hone]
  exact aux _

variable (d : Fin S.d → Derivation k K⟮X⟯ K⟮X⟯)
  (hd : ∀ j, ∃ d', Horizontal d' (d j))
  (w : α)
include hd

private lemma eval_bound (R : ValuationSubring K⟮X⟯) (hR : ∀ a, ιK a ∈ R) :
    ∃ v, (∀ z, z ∈ S.O v → φ z ∈ R) ∧
      S.eval φ d w / φ (S.h v) ^ S.N ∈ R := by
  have hb (a : k) : algebraMap k F a ∈ R.comap φ.toRingHom := by
    change φ _ ∈ R
    rw [φ.commutes, IsScalarTower.algebraMap_apply k K K⟮X⟯]
    exact hR _
  obtain ⟨v, hv⟩ := S.cover _ hb
  have hv' (z) : z ∈ S.O v ↔ φ z ∈ R := by rw [hv]; rfl
  have hm := fun z => (hv' z).mp
  refine ⟨v, hm, ?_⟩
  rw [S.eval_eq φ d w v]
  apply S.eval_mem _ _ _ _ hm
  intro j i
  obtain ⟨d', hj⟩ := hd j
  by_cases ht : RatFunc.X ∈ R
  · have hi := S.y_inv_mem v i (S.avoid φ P hone hx hprim R hR ht v hv')
    rw [div_eq_mul_inv, ← map_inv₀]
    exact mul_mem (hj.finite R hR ht (hm _ (S.y_mem v i))) (hm _ hi)
  · exact hj.infinity R hR ht ((map_ne_zero φ).mpr (S.y_ne v i))

private lemma const (hN : 0 < S.N) (he : S.eval φ d w ≠ 0) (z : F) :
    ∃ a, ιK a = φ z := by
  obtain ⟨n, c, -, hc, hm⟩ := S.big (Set.finite_singleton z)
  let u := S.eval φ d w ^ n * φ c ^ S.N
  have hu : u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ ((map_ne_zero φ).mpr hc))
  have hub (R : ValuationSubring K⟮X⟯) (hR : ∀ a, ιK a ∈ R) :
      u ∈ R ∧ u * φ z ∈ R := by
    obtain ⟨v, hw, hb⟩ := S.eval_bound φ P hone hx hprim d hd w R hR
    let s := S.h v ^ n * c
    have heq : u = (S.eval φ d w / φ (S.h v) ^ S.N) ^ n * φ s ^ S.N := by
      have hn := (map_ne_zero φ).mpr (S.h_ne v)
      unfold u s
      rw [map_mul, map_pow, div_pow, mul_pow, pow_right_comm _ n S.N]
      field_simp
    have hs := hw s (hm v).1
    rw [heq]
    refine ⟨mul_mem (pow_mem hb _) (pow_mem hs _), ?_⟩
    rw [mul_assoc, ← congrArg (fun m => φ s ^ m) (Nat.succ_pred_eq_of_pos hN), pow_succ,
      mul_assoc _ (φ s), ← map_mul]
    exact mul_mem (pow_mem hb _) (mul_mem (pow_mem hs _) (hw _ ((hm v).2 z rfl)))
  obtain ⟨a, ha⟩ := everywhere _ fun R hR => (hub R hR).1
  obtain ⟨b, hb⟩ := everywhere _ fun R hR => (hub R hR).2
  exact ⟨b / a, by rw [map_div₀, ha, hb, mul_div_cancel_left₀ _ hu]⟩

end Evaluation

variable [CharZero K] [Algebra F K] [IsScalarTower k F K] (φ : F →ₐ[k] K⟮X⟯)

omit [IsAlgClosed K] [CharZero K] in
private lemma spec_all (hs : ∀ i, SpecZero (φ (S.x i)) (algebraMap F K (S.x i))) (z : F) :
    SpecZero (φ z) (algebraMap F K z) := by
  have hm : z ∈ IntermediateField.adjoin k (Set.range S.x) := by rw [S.gen]; trivial
  induction hm using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact hs i
  | algebraMap a =>
    rw [φ.commutes, IsScalarTower.algebraMap_apply k K K⟮X⟯,
      ← IsScalarTower.algebraMap_apply k F K]
    exact SpecZero.const _
  | add _ _ _ _ h h' =>
    rw [map_add, map_add]
    exact h.add h'
  | mul _ _ _ _ h h' =>
    rw [map_mul, map_mul]
    exact h.mul h'
  | inv x _ h =>
    by_cases hx : x = 0
    · rwa [hx, inv_zero, ← hx]
    rw [map_inv₀, map_inv₀]
    exact h.inv ((map_ne_zero _).mpr hx)

omit [IsAlgClosed K] in
private lemma nonzero_eval (hs : ∀ i, SpecZero (φ (S.x i)) (algebraMap F K (S.x i))) (w : α) :
    ∃ d : Fin S.d → Derivation k K⟮X⟯ K⟮X⟯,
      (∀ j, ∃ d', Horizontal d' (d j)) ∧ S.eval φ d w ≠ 0 := by
  have h := S.spec_all φ hs
  obtain ⟨d₀, hn : S.t d₀ ≠ 0⟩ := DFunLike.ne_iff.mp S.t_ne
  choose d' hd' using fun j => exists_deriv_extend K (d₀ j)
  choose d hd using fun j => exists_horizontal (d' j)
  refine ⟨d, fun j => ⟨_, hd j⟩, SpecZero.ne_zero ?_ ((map_ne_zero (algebraMap F K)).mpr hn)⟩
  rw [eval, S.expand w, map_sum]
  refine SpecZero.sum fun i => ?_
  rw [map_mul, map_prod]
  refine SpecZero.mul (SpecZero.prod fun j => ?_) (h _)
  rw [map_div₀, ← hd' j]
  exact ((hd j).specialize (h _)).div (h _) ((map_ne_zero _).mpr (S.y_ne _ _))

theorem primitive_constant (P : ι → K[X])
    (h0 : ∀ i, (P i).eval 0 = algebraMap F K (S.x i))
    (hx : ∀ i, φ (S.x i) = J (P i) / J (P S.one))
    (hprim : ¬ ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0)
    (hN : 0 < S.N) (i : ι) :
    P i = C (algebraMap F K (S.x i)) := by
  have hone : (P S.one).eval 0 = 1 := by rw [h0, S.x_one, map_one]
  have hs1 : SpecZero (J (P S.one)) 1 := hone ▸ SpecZero.poly _
  have hn := hs1.ne_zero one_ne_zero
  have hs j : SpecZero (φ (S.x j)) (algebraMap F K (S.x j)) := by
    rw [hx, ← h0, ← div_one ((P j).eval 0)]
    exact (SpecZero.poly _).div hs1 one_ne_zero
  obtain ⟨w, -⟩ := S.cover ⊤ fun _ => ValuationSubring.mem_top _
  obtain ⟨d, hd, he⟩ := S.nonzero_eval φ hs w
  have ha (j) : P j = P S.one * C (algebraMap F K (S.x j)) := by
    obtain ⟨a, ha⟩ := S.const φ P hn hx hprim d hd w hN he (S.x j)
    have hp : P j = P S.one * C a := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ha, hx,
        mul_div_cancel₀ _ hn]
    rw [← h0, hp, eval_mul, hone, one_mul, eval_C]
  have hd := S.degree_of_dvd P hprim (P S.one) fun j _ => ⟨_, ha j⟩
  rw [ha, eq_C_of_degree_eq_zero hd, coeff_zero_eq_eval_zero, hone, map_one, one_mul]

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_HigherCoefficients
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The high coefficient barrier

A truncated trajectory with no high coefficients gives an honest
polynomial trajectory, by low-degree defining equations. Thus it is
constant or hits the boundary, by `primitive_constant`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

section Clear
open MvPolynomial
open scoped Polynomial RatFunc

private lemma clear (f : MvPolynomial ι k) : ∃ m, Clear f m := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ _ P o d h => ⟨algebraMap k K[X] a, ?_, ?_⟩⟩
    · change (Polynomial.C _).natDegree ≤ _
      simp
    · intros; rw [AlgHom.commutes, pow_zero, one_mul, aeval_C]
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m+n, fun K _ _ P o d h => ?_⟩
    obtain ⟨u, du, hu⟩ := hm K P o d h
    obtain ⟨v, dv, hv⟩ := hn K P o d h
    have dp (i) : (P o ^ i).natDegree ≤ i * d :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (h o))
    refine ⟨u * P o ^ n + P o ^ m * v, ?_, fun A _ _ q s y ho hy => ?_⟩
    · rw [add_mul]
      exact Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_mul_le_of_le du (dp n))
        (Polynomial.natDegree_mul_le_of_le (dp m) dv)
    · rw [map_add, map_mul, map_pow, map_mul, map_pow, ho, map_add, pow_add,
        hu A q s y ho hy, hv A q s y ho hy]
      ring
  | mul_X a i ha =>
    obtain ⟨m, hm⟩ := ha
    refine ⟨m+1, fun K _ _ P o d h => ?_⟩
    obtain ⟨u, du, hu⟩ := hm K P o d h
    refine ⟨u * P i, ?_, fun A _ _ q s y ho hy => ?_⟩
    · rw [add_mul, one_mul]
      exact Polynomial.natDegree_mul_le_of_le du (h i)
    · rw [map_mul, hy, hu A q s y ho hy, pow_succ, map_mul, aeval_X]
      ring

private lemma lift_field {E : Type} [Field E] [Algebra k E] (y : ι → E)
    (h : RingHom.ker (aeval (R := k) S.x) = RingHom.ker (aeval y)) :
    ∃ φ : F →ₐ[k] E, ∀ i, φ (S.x i) = y i := by
  let e := aeval (R := k) S.x
  -- Same argument as Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
  -- (IsFractionRing instance on the field adjoin).
  have : IsFractionRing e.range F := .of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin k (Set.range S.x) := by rw [S.gen]; trivial
    rw [IntermediateField.mem_adjoin_iff_div, ← aeval_range] at hz
    obtain ⟨r, hr, s, hs, he⟩ := hz
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, he⟩
  let ψ := e.rangeRestrict.liftOfSurjective e.rangeRestrict_surjective (aeval y)
    (fun f hf => h.le (show e f = 0 from congrArg Subtype.val hf))
  have hψ f : ψ (e.rangeRestrict f) = aeval y f := AlgHom.liftOfSurjective_apply ..
  have hi : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro p
    obtain ⟨f, rfl⟩ := e.rangeRestrict_surjective p
    rw [hψ]
    exact fun hf => Subtype.ext (show e f = 0 from h.ge hf)
  refine ⟨IsFractionRing.liftAlgHom hi, fun i => ?_⟩
  rw [← aeval_X (R := k) S.x]
  change IsFractionRing.liftAlgHom hi (algebraMap e.range F (e.rangeRestrict (X i))) = _
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact (hψ _).trans (aeval_X ..)

-- Finite defining equations suffice; q will be the map to a truncated ring.
private lemma low_lift [Finite ι] :
    ∃ D : ℕ, 0 < D ∧
    ∀ (K : Type) [Field K] [Algebra k K]
      (A : Type) [CommRing A] [Algebra k A]
      (q : K[X] →ₐ[k] A) (P : ι → K[X]) (d : ℕ)
      (H : F →ₐ[k] A) (s : A),
      (∀ i, (P i).natDegree ≤ d) →
      (∀ g : K[X], g.natDegree ≤ D * d → q g = 0 → g = 0) →
      (∀ m : ℕ, s ^ m ≠ 0) →
      (∀ i, q (P i) = s * H (S.x i)) →
      ∃ φ : F →ₐ[k] K⟮X⟯, ∀ i,
        φ (S.x i) = algebraMap K[X] K⟮X⟯ (P i) / algebraMap K[X] K⟮X⟯ (P S.one) := by
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (RingHom.ker (aeval (R := k) S.x))
  choose m hm using fun f : MvPolynomial ι k => clear f
  refine ⟨t.sup m + 1, Nat.succ_pos _, ?_⟩
  intro K _ _ A _ _ q P d H s hd hq hs hx
  let j := IsScalarTower.toAlgHom k K[X] K⟮X⟯
  have hj : Function.Injective j := RatFunc.algebraMap_injective K
  let y i := j (P i) / j (P S.one)
  have hone : q (P S.one) = s := by rw [hx, S.x_one, map_one, mul_one]
  have hn : j (P S.one) ≠ 0 := by
    rw [map_ne_zero_iff _ hj]
    exact fun e => hs 1 (by rw [pow_one, ← hone, e, map_zero])
  have aux (f : MvPolynomial ι k) :
      (aeval y f = 0 → aeval S.x f = 0) ∧
      (f ∈ t → aeval S.x f = 0 → aeval y f = 0) := by
    obtain ⟨g, dg, hg⟩ := hm f K P S.one d hd
    have h := hg _ j _ y rfl (fun i => (mul_div_cancel₀ _ hn).symm)
    have e := hg A q s _ hone hx
    rw [← comp_aeval, AlgHom.comp_apply] at e
    have iff : aeval y f = 0 ↔ g = 0 := by
      rw [← map_eq_zero_iff j hj, h, mul_eq_zero, or_iff_right (pow_ne_zero _ hn)]
    rw [iff]
    constructor
    · intro h0
      rw [h0, map_zero] at e
      by_contra he
      exact hs (m f) ((((isUnit_iff_ne_zero.mpr he).map H).mul_left_eq_zero).mp e.symm)
    · intro hf he
      have hle := (Finset.le_sup (f := m) hf).trans (Nat.le_succ _)
      exact hq g (dg.trans (Nat.mul_le_mul_right d hle)) (by rw [e, he, map_zero, mul_zero])
  apply S.lift_field y
  refine le_antisymm ?_ (fun f => (aux f).1)
  rw [← ht, Submodule.span_le]
  intro f hf
  exact (aux f).2 hf (show f ∈ RingHom.ker (aeval S.x) from ht ▸ Submodule.subset_span hf)

end Clear

open PowerSeries
open scoped Polynomial

lemma barrier [Finite ι] (hN : 0 < S.N) : ∃ D, S.Barrier D := by
  obtain ⟨D, hD, hlift⟩ := S.low_lift
  use D
  intro K _ _ _ _ _ _ H hH s hs N hhigh
  let P i := trunc (N+1) (s * H (S.x i))
  have h0 i : (P i).eval 0 = algebraMap F K (S.x i) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_trunc, ite_eq_left (Nat.succ_pos _),
      coeff_zero_eq_constantCoeff, map_mul, hs, one_mul, hH]
  by_cases hprim : ∃ a : K, ∀ i ∈ S.B, (P i).eval a = 0
  · right
    simpa only [P, trunc_apply, Finset.range_eq_Ico, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial] using hprim
  have hd i : (P i).natDegree ≤ N / D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [Nat.div_lt_iff_lt_mul hD, mul_comm] at hj
    rw [coeff_trunc]
    split
    · exact hhigh i j (by omega) hj
    · rfl
  let q := Ideal.Quotient.mkₐ k (Ideal.span {(X : K⟦X⟧) ^ (N+1)})
  have hq (z) : q z = 0 ↔ ∀ j < N+1, coeff j z = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_span_singleton.trans X_pow_dvd_iff)
  let toPS : K[X] →ₐ[k] K⟦X⟧ :=
    { Polynomial.coeToPowerSeries.ringHom with
      commutes' := fun a => by
        rw [PowerSeries.algebraMap_apply]
        exact Polynomial.coe_C (algebraMap k K a) }
  have hi (g : K[X]) (dg : g.natDegree ≤ D * (N / D)) (hg : q g = 0) : g = 0 := by
    have dg' : g.natDegree ≤ N := dg.trans (Nat.mul_div_le _ _)
    ext j
    rw [Polynomial.coeff_zero]
    rcases le_or_gt j N with hj | hj
    · rw [← Polynomial.coeff_coe]
      exact (hq _).mp hg j (by omega)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (dg'.trans_lt hj)
  have hn (m : ℕ) : q s ^ m ≠ 0 := by
    intro he
    rw [← map_pow, hq] at he
    specialize he 0 (Nat.succ_pos _)
    rw [coeff_zero_eq_constantCoeff, map_pow, hs, one_pow] at he
    exact one_ne_zero he
  have hP i : q (P i) = q s * q (H (S.x i)) := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, hq]
    intro j hj
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hj, sub_self]
  obtain ⟨φ, hφ⟩ := hlift K _ (q.comp toPS) P _ (q.comp H) (q s) hd hi hn hP
  left
  intro i j hj hj'
  have h := congrArg (fun p : K[X] => p.coeff j)
    (S.primitive_constant φ P h0 hφ hprim hN i)
  simpa [P, coeff_trunc, Nat.lt_succ_of_le hj', Polynomial.coeff_C, hj.ne, hj.ne'] using h

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_Flow
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal flows with free inputs

Given a family of vector fields and input series, form the unique
trajectory determined by the ODE `Flow.deriv`. We prove multiplicativity
without hypotheses of involutivity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Flow
open PowerSeries

variable {k F R I : Type} [Field k] [Field F] [Algebra k F]
  [CommRing R] [Algebra F R] [Fintype I]
  (D : I → Derivation k F F) (u : I → R⟦X⟧)

variable [CharZero F]

lemma start (z : F) : coeff 0 (run D u z) = algebraMap F R z := f_zero D u z

lemma step (z : F) (n : ℕ) :
    coeff (n + 1) (run D u z) =
      (∑ i, coeff n (u i * run D u (D i z))) * algebraMap F R ((n : F) + 1)⁻¹ :=
  f_succ D u z n

lemma base (a : k) :
    run D u (algebraMap k F a) = C (algebraMap F R (algebraMap k F a)) :=
  f_base D u a

lemma deriv (z : F) : d⁄dX R (run D u z) = ∑ i, u i * run D u (D i z) := f_deriv D u z

lemma map_run {T : Type} [CommRing T] [Algebra F T] (φ : R →ₐ[F] T) (z : F) :
    map φ.toRingHom (run D u z) = run D (fun i => map φ.toRingHom (u i)) z := by
  ext n
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases n with
    | zero => rw [coeff_map, start, start]; exact φ.commutes z
    | succ n =>
      have e a : φ.toRingHom (algebraMap F R a) = algebraMap F T a := φ.commutes a
      rw [coeff_map, step, step, map_mul, map_sum, e]
      refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
      rw [← coeff_map, map_mul]
      exact coeff_mul_congr (fun _ _ => rfl) (fun m hm => ih m (by omega) _)

/-- Under a frame change and corresponding substitution on the inputs,
the flow is unchanged. A truncated identity suffices on inputs. -/
lemma change_frame (E : I → Derivation k F F) (v : I → R⟦X⟧) (b : I → I → F)
    (hE : ∀ j z, E j z = ∑ i, b i j * D i z) (N : ℕ)
    (hu : ∀ i n, n < N → coeff n (u i) =
      coeff n (∑ j, v j * run E v (b i j))) (z : F)
    (n : ℕ) (hn : n ≤ N) :
    coeff n (run D u z) = coeff n (run E v z) := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases n with
    | zero => rw [start, start]
    | succ n =>
      rw [step, step]
      refine congrArg (· * _) ?_
      calc
        _ = ∑ i, coeff n ((∑ j, v j * run E v (b i j)) * run E v (D i z)) := by
          exact Finset.sum_congr rfl fun i _ =>
            coeff_mul_congr (fun m hm => hu i m (by omega))
              (fun m hm => ih m (by omega) _ (by omega))
        _ = _ := by
          simp only [hE, Finset.sum_mul, map_sum, Finset.mul_sum, map_mul, mul_assoc]
          rw [Finset.sum_comm]

end OAI.NumberTheory.Vojta.Geometry.Arc.Flow
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_UniversalJet
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal distribution jets and substitution images

We use the convention that level is zero-indexed (weight = level + 1),
and slots on each level are given first by the scale (index 0), then
by the distribution. `traj` gives coordinate trajectories.

In an adapted local basis, `image` gives the substitution in local
jet variables. We prove weighted homogeneity and triangularity on
linear parts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Jet
open HeightFiltration PowerSeries
open MvPolynomial (IsWeightedHomogeneous aeval)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero F] {r : ℕ}
local notation "C'" => MvPolynomial.C

section
variable (F : Type) [Field F] (N : ℕ)

lemma slot_coeff (i : Fin (r + 1)) {n : ℕ} (h : n < N) :
    coeff n (slot F N i) = MvPolynomial.X (⟨n, h⟩, i) := by
  rw [slot, coeff_mk, dite_eq_left h]

lemma scale_zero : coeff 0 (scale F N r) = 1 := by
  simp [scale]

lemma scale_succ {n : ℕ} (h : n < N) :
    coeff (n + 1) (scale F N r) = MvPolynomial.X (⟨n, h⟩, 0) := by
  simp [scale, coeff_succ_X_mul, slot_coeff F N _ h]

end

variable (N : ℕ) (E : Fin r → Derivation k F F)

lemma traj_zero (z : F) : coeff 0 (traj N E z) = C' z := by
  rw [traj, coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff,
    scale_zero, one_mul, Flow.start]
  rfl

lemma traj_succ (z : F) (n : ℕ) :
    coeff (n + 1) (traj N E z) =
      coeff (n + 1) (Flow.run E (input F N) z) +
      coeff n (slot F N 0 * Flow.run E (input F N) z) := by
  rw [traj, scale, add_mul, one_mul, mul_assoc, map_add, coeff_succ_X_mul]

omit [CharZero F] in
private lemma slot_product_hom (i : Fin (r + 1))
    (f : (Poly N (r + 1) F)⟦X⟧) (n : ℕ)
    (h : ∀ m ≤ n, IsWeightedHomogeneous wt (coeff m f) m) :
    IsWeightedHomogeneous wt (coeff n (slot F N i * f)) (n + 1) := by
  rw [coeff_mul]
  refine .sum _ _ _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [show n + 1 = (p.1 + 1) + p.2 by omega]
  apply MvPolynomial.IsWeightedHomogeneous.mul _ (h _ (by omega))
  rw [slot, coeff_mk]
  split
  · exact MvPolynomial.isWeightedHomogeneous_X F wt _
  · exact MvPolynomial.isWeightedHomogeneous_zero ..

private lemma run_hom (z : F) (n : ℕ) :
    IsWeightedHomogeneous wt (coeff n (Flow.run E (input F N) z)) n := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Flow.start]
      exact MvPolynomial.isWeightedHomogeneous_C wt _
    | succ n =>
      rw [Flow.step]
      exact (MvPolynomial.IsWeightedHomogeneous.sum _ _ (n + 1) (fun i _ =>
        slot_product_hom _ i.succ _ n fun m hm => ih m (by omega) _)).mul
        (MvPolynomial.isWeightedHomogeneous_C wt _)

lemma traj_hom (z : F) (n : ℕ) :
    IsWeightedHomogeneous wt (coeff n (traj N E z)) n := by
  cases n with
  | zero => rw [traj_zero]; exact MvPolynomial.isWeightedHomogeneous_C wt _
  | succ n =>
    rw [traj_succ]
    exact (run_hom ..).add (slot_product_hom _ _ _ _ (fun m _ => run_hom ..))

variable (b : Fin r → Fin r → F) (p : F)

lemma image_zero (ℓ : Fin N) :
    image N E b p (ℓ, 0) = coeff (ℓ.val + 1) (traj N E p⁻¹) * C' p := rfl

lemma image_succ (ℓ : Fin N) (i : Fin r) :
    image N E b p (ℓ, i.succ) =
      ∑ j, coeff ℓ.val (input F N j * Flow.run E (input F N) (b i j)) := by
  simp [image]

lemma image_hom (a : Fin N × Fin (r + 1)) :
    IsWeightedHomogeneous wt (image N E b p a) (wt a) := by
  obtain ⟨ℓ, i⟩ := a
  induction i using Fin.cases with
  | zero =>
    rw [image_zero]
    exact (traj_hom ..).mul (MvPolynomial.isWeightedHomogeneous_C wt p)
  | succ i =>
    rw [image_succ]
    exact .sum _ _ _ fun j _ => slot_product_hom _ j.succ _ _ fun m _ => run_hom ..

-- Linear part at matching level picks up only the top slot times
-- the constant term of the flow.
private lemma slot_linear (z : F) (i j : Fin (r + 1)) (ℓ : Fin N) :
    (coeff ℓ.val (slot F N i * Flow.run E (input F N) z)).coeff (Finsupp.single (ℓ, j) 1) =
        if i = j then z else 0 := by
  rw [coeff_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single (ℓ.val, 0)]
  · dsimp
    rw [slot_coeff F N i ℓ.isLt, Flow.start, MvPolynomial.coeff_X_mul']
    by_cases hij : i = j
    · subst i
      simp [MvPolynomial.algebraMap_eq]
    · simp [hij]
  · rintro ⟨m, n⟩ h hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    dsimp at *
    have hm : m < N := by omega
    have hml : ℓ ≠ ⟨m, hm⟩ := by
      intro he
      have : ℓ.val = m := congrArg Fin.val he
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [slot_coeff F N i hm, MvPolynomial.coeff_X_mul']
    simp [Ne.symm hml]
  · simp

private lemma input_linear (z : F) (i : Fin r) (j : Fin (r + 1)) (ℓ : Fin N) :
    (coeff ℓ.val (input F N i * Flow.run E (input F N) z)).coeff (Finsupp.single (ℓ, j) 1) =
        if i.succ = j then z else 0 :=
  slot_linear N E z i.succ j ℓ

lemma image_diag (hp : p ≠ 0) (ℓ : Fin N) (i : Fin (r + 1)) :
    (image N E b p (ℓ, i)).coeff (Finsupp.single (ℓ, i) 1) =
      (Fin.cons 1 (fun j => b j j) : Fin _ → F) i := by
  induction i using Fin.cases with
  | zero =>
    rw [image_zero, Fin.cons_zero, mul_comm, MvPolynomial.coeff_C_mul,
      traj_succ, MvPolynomial.coeff_add, slot_linear,
      Flow.step, MvPolynomial.algebraMap_eq, mul_comm _ (C' _),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp [input_linear, hp]
  | succ i =>
    rw [image_succ, MvPolynomial.coeff_sum]
    simp [input_linear]

lemma image_tri (hb : ∀ i j, j < i → b i j = 0)
    (ℓ : Fin N) (i j : Fin (r + 1)) (hji : j < i) :
    (image N E b p (ℓ, i)).coeff (Finsupp.single (ℓ, j) 1) = 0 := by
  induction i using Fin.cases with
  | zero => simp at hji
  | succ i =>
    rw [image_succ, MvPolynomial.coeff_sum]
    induction j using Fin.cases with
    | zero => simp [input_linear]
    | succ j => simpa [input_linear] using hb i j (by simpa using hji)

/-- Transformation law: a coordinate trajectory is expressed on
normalized coordinates after substitution. -/
lemma transport (hp : p ≠ 0) (D : Fin r → Derivation k F F)
    (hE : ∀ j z, E j z = ∑ i, b i j * D i z)
    (z : F) (n : ℕ) (hn : n ≤ N) :
    aeval (image N E b p) (coeff n (traj N D z)) =
      C' p * coeff n (traj N E (z / p)) := by
  let φ : Poly N (r + 1) F →ₐ[F] Poly N (r + 1) F := aeval (image N E b p)
  have hφ a : φ.toRingHom (MvPolynomial.X a) = image N E b p a :=
    MvPolynomial.aeval_X (R := F) ..
  have hs (m : ℕ) (hm : m ≤ n) :
      coeff m (map φ.toRingHom (scale F N r)) =
      coeff m (C (C' p) * traj N E p⁻¹) := by
    rw [coeff_map, coeff_C_mul]
    cases m with
    | zero =>
      rw [scale_zero, map_one, traj_zero, ← map_mul, mul_inv_cancel₀ hp, map_one]
    | succ m =>
      rw [scale_succ _ _ (by omega), hφ, image_zero, mul_comm]
  change φ.toRingHom _ = _
  rw [← coeff_map, ← coeff_C_mul, traj, traj, div_eq_inv_mul, map_mul,
    map_mul (Flow.run E _), ← mul_assoc (scale F N r), ← traj, ← mul_assoc, Flow.map_run]
  refine Flow.coeff_mul_congr hs fun m hm => ?_
  refine Flow.change_frame _ _ _ _ b hE N ?_ z m (hm.trans hn)
  intro i j hj
  rw [coeff_map, input, slot_coeff _ _ _ hj, hφ, image_succ, map_sum]

end OAI.NumberTheory.Vojta.Geometry.Arc.Jet
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_ArcTests
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building arc tests

Any distribution with adapted local frames gives arc tests of every
length and hence pseudo-effectivity of the determinant.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

open HeightFiltration Jet PowerSeries
open MvPolynomial (aeval)
local notation "C'" => MvPolynomial.C

variable {r : ℕ} [CharZero F]

section Integral

variable (N : ℕ) (E : Fin r → Derivation k F F) (O : ValuationSubring F)

omit [CharZero F] in
private lemma slot_mul_bound (i : Fin (r + 1)) (a : F) (g : (Poly N (r + 1) F)⟦X⟧) (n : ℕ)
    (h : ∀ m ≤ n, ∀ d, (coeff m g).coeff d / a ∈ O) (d) :
    (coeff n (slot F N i * g)).coeff d / a ∈ O := by
  rw [coeff_mul, MvPolynomial.coeff_sum, Finset.sum_div]
  refine sum_mem fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [slot, coeff_mk]
  split
  · rw [MvPolynomial.coeff_X_mul']
    split
    · exact h _ (by omega) _
    · rw [zero_div]; exact zero_mem _
  · rw [zero_mul, MvPolynomial.coeff_zero, zero_div]; exact zero_mem _

-- If a principal module aO is stable under the distribution derivations,
-- it is also stable coefficient-by-coefficient under universal jets.
private lemma integral (hk : ∀ x : k, algebraMap k F x ∈ O)
    (hE : ∀ i z, z ∈ O → E i z ∈ O)
    (a : F) (ha : a ≠ 0) (hla : ∀ i, E i a / a ∈ O)
    (z : F) (hz : z / a ∈ O) (n : ℕ) (d) :
    (coeff n (traj N E z)).coeff d / a ∈ O := by
  have stable (i) (x : F) (hx : x / a ∈ O) : E i x / a ∈ O := by
    rw [← mul_div_cancel₀ x ha]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_cancel_left₀ _ ha,
      mul_div_assoc]
    exact add_mem (hE _ _ hx) (mul_mem hx (hla i))
  have run (n : ℕ) (x : F) (hx : x / a ∈ O) (e) :
      (coeff n (Flow.run E (input F N) x)).coeff e / a ∈ O := by
    induction n using Nat.strongRecOn generalizing x e with
    | ind n ih =>
      cases n with
      | zero =>
        rw [Flow.start, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
        split
        · exact hx
        · rw [zero_div]; exact zero_mem _
      | succ n =>
        rw [Flow.step, MvPolynomial.algebraMap_eq, mul_comm _ (C' _),
          MvPolynomial.coeff_C_mul, mul_div_assoc, MvPolynomial.coeff_sum, Finset.sum_div]
        refine mul_mem ?_ (sum_mem fun i _ => slot_mul_bound N O i.succ a _ _ (fun m hm =>
          ih m (by omega) _ (stable i x hx)) _)
        simpa using hk (((n : k) + 1)⁻¹)
  cases n with
  | zero =>
    rw [traj_zero]
    simpa only [Flow.start, MvPolynomial.algebraMap_eq] using run 0 z hz d
  | succ n =>
    rw [traj_succ, MvPolynomial.coeff_add, add_div]
    exact add_mem (run _ _ hz d) (slot_mul_bound _ _ _ _ _ _ (fun m _ => run m z hz) d)

end Integral

section Exclude

variable (N : ℕ) (D : Fin r → Derivation k F F) (hD : LinearIndependent F D)
variable {K : Type} [Field K] [Algebra F K]

include hD

-- The coordinate-series coefficients generate the full polynomial
-- algebra of jets. At each level, solve for the scales and then
-- recover the inputs using independence on field generators.

private lemma detect (c : Fin r → F)
    (h : ∀ i, ∑ j, c j * D j (S.x i) = 0)
    (j) : c j = 0 := by
  apply Fintype.linearIndependent_iff.mp hD c _ j
  ext z
  have hm : z ∈ IntermediateField.adjoin k (Set.range S.x) := by rw [S.gen]; trivial
  rw [Derivation.zero_apply]
  refine OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
    (s := Set.range S.x) (isAlgebraic_algebraMap (A := F)
      (⟨z, hm⟩ : IntermediateField.adjoin k (Set.range S.x))) ?_
  rintro _ ⟨i, rfl⟩
  rw [deriv_sum_apply]
  simpa only [Derivation.smul_apply, smul_eq_mul] using h i

private lemma generates (A : Subalgebra F (Poly N (r + 1) F))
    (h : ∀ i n, n ≤ N → coeff n (traj N D (S.x i)) ∈ A) (a) :
    MvPolynomial.X a ∈ A := by
  have hs (n : ℕ) (hn : n < N) : coeff n (slot F N (r := r) 0) ∈ A := by
    have e := h S.one (n+1) hn
    rw [S.x_one, traj, map_one, mul_one, scale_succ _ _ hn] at e
    rwa [slot_coeff _ _ _ hn]
  have inp (n : ℕ) : n < N → ∀ j : Fin r, coeff n (input F N j) ∈ A := by
    induction n using Nat.strongRecOn with | ind n ih =>
    intro hn j
    -- Lower inputs give the flow to order n
    have flow (m : ℕ) : m ≤ n → ∀ z, coeff m (Flow.run D (input F N) z) ∈ A := by
      induction m using Nat.strongRecOn with | ind m ih' =>
      intro hm z
      cases m with
      | zero => rw [Flow.start]; exact A.algebraMap_mem _
      | succ m =>
        rw [Flow.step]
        refine mul_mem (sum_mem fun j _ => ?_) (A.algebraMap_mem _)
        rw [coeff_mul]
        refine sum_mem fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        exact mul_mem (ih _ (by omega) (by omega) j) (ih' _ (by omega) (by omega) _)
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A.toSubmodule _).mp
    intro L hL
    rw [Submodule.mem_dualAnnihilator] at hL
    apply S.detect D hD (fun j => L (coeff n (input F N j))) _ j
    intro i
    -- Top flow coefficient on xᵢ is also in A (from trajectory)
    have e : coeff (n+1) (Flow.run D (input F N) (S.x i)) ∈ A := by
      have ht := h i (n+1) hn
      rw [traj_succ, coeff_mul] at ht
      refine (add_mem_cancel_right ?_).mp ht
      refine sum_mem fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      exact mul_mem (hs _ (by omega)) (flow _ (by omega) _)
    have d : L (coeff n (d⁄dX _ (Flow.run D (input F N) (S.x i)))) = 0 := by
      rw [coeff_derivative]
      exact hL _ (A.mul_mem e (add_mem (natCast_mem _ _) (one_mem _)))
    rw [Flow.deriv, map_sum, map_sum] at d
    rw [← d]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_mul, map_sum, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
    · dsimp
      rw [Flow.start, mul_comm, mul_comm _ (algebraMap F _ _), ← Algebra.smul_def,
        L.map_smul, smul_eq_mul]
    · rintro ⟨a, b⟩ hm hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hm
      have : a < n := by
        by_contra! hb
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      exact hL _ (A.mul_mem (ih a this (by omega) j) (flow b (by omega) _))
  obtain ⟨n, i⟩ := a
  rw [← slot_coeff F N i n.isLt]
  induction i using Fin.cases with
  | zero => exact hs _ n.isLt
  | succ j => exact inp _ n.isLt j

-- Thus by the barrier, high coefficients yield the required root test.
private lemma root {L : ℕ} (hb : S.Barrier L)
    [IsAlgClosed K] (x : Fin N × Fin (r + 1) → K) (hx : x ≠ 0)
    (high : ∀ i n, n ≤ N → N < L * n → aeval x (coeff n (traj N D (S.x i))) = 0) :
    ∃ a : K, ∀ i ∈ S.B, ∑ n ∈ Finset.range (N + 1),
      aeval x (coeff n (traj N D (S.x i))) * a ^ n = 0 := by
  let := charZero_of_injective_algebraMap (algebraMap F K).injective
  let := Algebra.compHom K (algebraMap k F)
  let : IsScalarTower k F K := .of_algebraMap_eq (fun _ => rfl)
  let φ := (aeval (R := F) x).toRingHom
  let u j := map φ (input F N j)
  let s := map φ (scale F N r)
  have hs : coeff 0 s = 1 := by rw [coeff_map, scale_zero, map_one]
  let H : F →ₐ[k] K⟦X⟧ :=
    { Flow.run D u with
      commutes' := fun a => by
        change Flow.run D u _ = _
        rw [Flow.base, PowerSeries.algebraMap_apply]; rfl }
  have start z : constantCoeff (H z) = algebraMap F K z := by
    rw [← coeff_zero_eq_constantCoeff]
    exact Flow.start ..
  have map_traj z n :
      aeval x (coeff n (traj N D z)) = coeff n (s * H z) := by
    change φ _ = _
    rw [← coeff_map, traj, map_mul, Flow.map_run]; rfl
  simp only [map_traj] at high ⊢
  rcases hb K H start s (by rwa [← coeff_zero_eq_constantCoeff]) N high with h | h
  · -- Trajectories were constant, so x is the zero specialization
    apply (hx _).elim
    funext a
    rw [← MvPolynomial.aeval_X (R := F) x,
      ← MvPolynomial.aeval_X (R := F) (0 : Fin N × Fin (r + 1) → K) a]
    refine S.generates N D hD (AlgHom.equalizer (aeval x) (aeval 0)) (fun i n hn => ?_) a
    rw [AlgHom.mem_equalizer]
    cases n with
    | zero => rw [traj_zero, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    | succ n =>
      rw [map_traj, h i _ (Nat.succ_pos _) hn, MvPolynomial.aeval_zero,
        MvPolynomial.constantCoeff_eq]
      have hc : (coeff (n+1) (traj N D (S.x i))).coeff 0 = 0 := by
        by_contra he
        simpa using traj_hom N D _ _ he
      rw [hc, map_zero]
  · exact h

end Exclude

omit [CharZero F] in
private lemma preserves (v : α) (hv : S.good v) (d : Derivation k F F)
    (hd : S.Regular v d) (z : F) (hz : z ∈ S.O v) :
    d z ∈ S.O v := by
  rw [← (S.e v).sum_repr d, deriv_sum_apply]
  refine sum_mem fun i _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  exact mul_mem (hd i) (S.good_mem v hv i z hz)

omit [CharZero F] in
private lemma log_boundary (v : α) (hv : S.good v) (d : Derivation k F F)
    (hd : S.Regular v d) :
    d (S.x (S.q v) / S.x (S.p v)) / (S.x (S.q v) / S.x (S.p v)) ∈ S.O v := by
  rw [← (S.e v).sum_repr d, deriv_sum_apply, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
  exact mul_mem (hd i) (S.good_boundary v hv i)

/-- Arc test from jets of the distribution with frame D.
We use locally regular frames E with triangular transition from D. -/
lemma test {L : ℕ} (hb : S.Barrier L)
    (D : Fin r → Derivation k F F) (hD : LinearIndependent F D)
    (E : S.V → Fin r → Derivation k F F)
    (hE : ∀ v i, S.Regular v.val (E v i))
    (b : S.V → Fin r → Fin r → F)
    (htri : ∀ v i j, j < i → b v i j = 0)
    (htrans : ∀ v j, E v j = ∑ i, b v i j • D i)
    (H : S.V → F) (hH : ∀ v, H v * S.x (S.p v.val) ∈ S.O' v)
    (N : ℕ) :
    Nonempty (Test S.O' H N (r + 1) L
      (fun v => Fin.cons 1 (fun i => b v i i))) := by
  have ht v j z : E v j z = ∑ i, b v i j * D i z := by
    rw [htrans, deriv_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
  have hp (v : S.V) := S.xp_ne v.val
  refine ⟨{
    images := fun v => image N (E v) (b v) (S.x (S.p v.val))
    images_hom := fun _ _ => image_hom ..
    images_tri := fun v => image_tri _ _ _ _ (htri v)
    images_diag := fun v => image_diag _ _ _ _ (hp v)
    ι := ι
    boundary := S.B
    coords := fun i n => coeff n (traj N D (S.x i))
    coords_hom := fun _ _ _ => traj_hom ..
    generates := S.generates N D hD
    coords_cost := ?_
    coords_local := ?_
    arc := fun _ _ _ _ => S.root N D hD hb
  }⟩
  · intro i n hn v d
    rw [transport _ _ _ _ (hp v) _ (ht v) _ _ hn, MvPolynomial.coeff_C_mul, ← mul_assoc]
    apply mul_mem (hH v)
    rw [← div_one (MvPolynomial.coeff d _)]
    refine integral N (E v) _ (S.base_mem v.val)
      (fun j => S.preserves _ v.property _ (hE v j)) 1 one_ne_zero ?_ _ ?_ n d
    · simp
    · rw [div_one]
      exact S.xp_pivot v.val i
  · intro v
    refine ⟨S.q v.val, S.q_mem _, _, S.xq_ne _, traj_zero .., fun n hn d => ?_⟩
    rw [transport _ _ _ _ (hp v) _ (ht v) _ _ hn, MvPolynomial.coeff_C_mul,
      mul_comm, ← div_div_eq_mul_div]
    have hnz := div_ne_zero (S.xq_ne v.val) (hp v)
    exact integral N (E v) _ (S.base_mem v.val)
      (fun j => S.preserves _ v.property _ (hE v j)) _ hnz
      (fun j => S.log_boundary _ v.property _ (hE v j)) _
      (by rw [div_self hnz]; exact one_mem _) n d

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_Effectivity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effectivity calculus

We work multiplicatively on costs indexed by the good valuations.
`Eff` means effectiveness up to powering; `Pseudo` means the same
after allotting arbitrarily small positive height budget.
Here we also apply the cheap determinant theorem.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

open HeightFiltration

lemma eff (f : S.Cost) (c : F) (hc : c ≠ 0)
    (h : ∀ v, f v * c ∈ S.O' v) : S.Eff f :=
  ⟨1, c, Nat.one_pos, hc, by simpa only [pow_one]⟩

lemma eff_one : S.Eff 1 :=
  S.eff _ 1 one_ne_zero (by simp)

lemma eff_height : S.Eff S.height := by
  obtain ⟨n, c, hn, hc, h⟩ := S.big Set.finite_empty
  exact ⟨n, c, hn, hc, fun v => (h v.val).1⟩

section
variable {S} {f g : S.Cost}

lemma Eff.mul (hf : S.Eff f) (hg : S.Eff g) : S.Eff (f * g) := by
  obtain ⟨m, c, hm, hc, h⟩ := hf
  obtain ⟨n, d, hn, hd, h'⟩ := hg
  refine ⟨m * n, c ^ n * d ^ m, Nat.mul_pos hm hn,
    mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd), fun v => ?_⟩
  rw [Pi.mul_apply, mul_pow, mul_mul_mul_comm, pow_mul, pow_mul' (g v), ← mul_pow, ← mul_pow]
  exact mul_mem (pow_mem (h v) _) (pow_mem (h' v) _)

lemma Eff.pow (hf : S.Eff f) (n : ℕ) : S.Eff (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact S.eff_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma Eff.root {n : ℕ} (hn : 0 < n) (hf : S.Eff (f ^ n)) : S.Eff f := by
  obtain ⟨m, c, hm, hc, h⟩ := hf
  exact ⟨n * m, c, Nat.mul_pos hn hm, hc, fun v => by rw [pow_mul]; exact h v⟩

lemma Eff.pseudo (hf : S.Eff f) : S.Pseudo f :=
  fun k => S.eff_height.mul (hf.pow k)

lemma Pseudo.mul (hf : S.Pseudo f) (hg : S.Pseudo g) : S.Pseudo (f * g) := by
  intro k
  apply Eff.root (n := 2) (by decide)
  rw [mul_pow, ← pow_mul, mul_pow, sq, mul_mul_mul_comm]
  exact (hf _).mul (hg _)

lemma Pseudo.pow (hf : S.Pseudo f) (n : ℕ) : S.Pseudo (f ^ n) := by
  intro k
  rw [← pow_mul]
  exact hf _

lemma Pseudo.prod {I : Type*} {s : Finset I} {x : I → S.Cost}
    (h : ∀ i ∈ s, S.Pseudo (x i)) : S.Pseudo (∏ i ∈ s, x i) :=
  Finset.prod_induction _ _ (fun _ _ => Pseudo.mul) S.eff_one.pseudo h

lemma Pseudo.root {n : ℕ} (hn : 0 < n) (hf : S.Pseudo (f ^ n)) : S.Pseudo f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro k
  apply Eff.root hn
  rw [mul_pow, pow_succ S.height, pow_right_comm f, mul_assoc]
  exact (S.eff_height.pow n).mul (hf k)

end

private lemma budget {n : ℕ} (hn : 0 < n) {c : F} (hc : c ≠ 0)
    (hm : ∀ v : S.V, S.height v ^ n * c ∈ S.O' v) :
    Budget S.O' (fun v => S.height v ^ n * c) where
  ne v := mul_ne_zero (pow_ne_zero _ (S.h_ne _)) hc
  integral := hm
  big x := by
    obtain ⟨m, d, -, hd, h⟩ := S.big (Set.finite_singleton x)
    refine ⟨m, d ^ n / c ^ m, div_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hc), fun v => ?_⟩
    rw [mul_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hc),
      pow_right_comm (S.height v), ← mul_pow]
    have hy : S.height v ^ m * d ∈ S.O' v := (h v.val).1
    refine ⟨pow_mem hy _, ?_⟩
    rw [← Nat.succ_pred_eq_of_pos hn, pow_succ, mul_assoc]
    exact mul_mem (pow_mem hy _) ((h v.val).2 x rfl)

/-- Determinant of any distribution, with triangular frame changes. -/
lemma pseudo_distribution (cheap : FiltrationDeterminantBound) [Finite ι] [CharZero F]
    (hN : 0 < S.N) {r : ℕ} (D : Fin r → Derivation k F F) (hD : LinearIndependent F D)
    (E : S.V → Fin r → Derivation k F F)
    (hE : ∀ v i, S.Regular v.val (E v i))
    (b : S.V → Fin r → Fin r → F)
    (htri : ∀ v i j, j < i → b v i j = 0)
    (htrans : ∀ v j, E v j = ∑ i, b v i j • D i) :
    S.Pseudo (fun v => ∏ i, b v i i) := by
  obtain ⟨L, hL⟩ := S.barrier hN
  obtain ⟨n, c, hn, hc, h⟩ := S.big (Set.finite_range S.x)
  have budget := S.budget hn hc (fun v => (h v.val).1)
  intro k
  obtain ⟨m, hm, d, hd, h'⟩ := cheap S.O' _ budget (r + 1) L _
    (fun N _ => S.test hL D hD E hE b htri htrans _
      (fun v => (h v.val).2 _ (Set.mem_range_self _)) N)
    (k * n)
  refine ⟨n * m, c ^ m * d, Nat.mul_pos hn hm, mul_ne_zero (pow_ne_zero _ hc) hd, fun v => ?_⟩
  specialize h' v
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul] at h'
  rw [pow_mul, Pi.mul_apply, mul_pow (S.height v), Pi.pow_apply, ← pow_mul,
    ← mul_assoc, ← mul_pow, mul_right_comm _ _ c]
  exact h'

/-- Use the excess in the slope inequality to clear any small budget.
We also exploit pseudo-effectivity of `f` itself, to handle d=0 uniformly. -/
lemma eff_of_slope {f : S.Cost} (hf : S.Pseudo f)
    (ht : S.Pseudo ((S.height ^ S.N)⁻¹ * f ^ S.d))
    (a : ℕ) (ha : S.d < S.N * a) :
    S.Eff (f ^ a / S.height) := by
  apply Eff.root (Nat.succ_pos (S.d * 2))
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le
    (show (S.d * 2 + 1) + 1 ≤ S.N * (a * 2) by rw [← mul_assoc]; omega)
  have he := ((S.eff_height.pseudo.pow r).mul
    ((ht.pow (a * 2)).mul (hf.pow a))) 1
  rw [pow_one] at he
  convert he using 1
  all_goals try with_reducible_and_instances rfl
  funext v
  have hn : S.height v ≠ 0 := S.h_ne _
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Pi.div_apply]
  rw [mul_pow, inv_pow, ← pow_mul, hr, pow_add _ _ r, pow_succ _ (S.d * 2 + 1), div_pow]
  field_simp
  simp only [Nat.succ_eq_add_one]
  ring

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_EffectivityTheorem
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concluding the arc argument

Combine positivity for prefixes with tensor weights.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

open InvariantTheory HeightFiltration

lemma adapted (git : TensorPrinciple) (b : S.Frame) : Nonempty (S.Adapted b) := by
  choose c h hi hr using fun v => git.triangulate (S.O' v) b (S.e v.val)
  exact ⟨c, h, hr, hi⟩

namespace Adapted

variable {S} {b : S.Frame} (C : S.Adapted b)

lemma det_factor (p : S.Frame) :
    ∃ f : S.Cost, S.Pseudo f ∧ S.det p = (∏ j, C.diag j) * f := by
  let f : S.Cost := fun v => (C.c v).det (S.e v.val) * p.det b
  refine ⟨f, Eff.pseudo (S.eff f (b.det p) (b.isUnit_det p).ne_zero ?_), ?_⟩
  · intro v
    rw [show f v = _ from rfl, mul_assoc, p.det_mul_det, p.det_self, mul_one,
      Basis.det_apply, Matrix.det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem ..) (prod_mem fun _ _ => C.inv ..)
  · funext v
    have he : b.det (C.c v) = ∏ j, C.diag j v := by
      rw [Basis.det_apply, Matrix.det_of_isUpperTriangular]
      · rfl
      · exact fun i j h => C.upper v j i h
    rw [Pi.mul_apply, Finset.prod_apply, ← he]
    unfold f
    rw [← mul_assoc, b.det_mul_det, mul_comm, p.det_mul_det]
    rfl

variable (cheap : FiltrationDeterminantBound) [Finite ι] [CharZero F] (hN : 0 < S.N)
include cheap hN

-- Apply the distribution result to any prefix.
lemma lower (s : Finset (Fin S.r)) (hs : ∀ i j, i ≤ j → j ∈ s → i ∈ s) :
    S.Pseudo (∏ j ∈ s, C.diag j) := by
  let e := s.orderEmbOfFin rfl
  have he : Finset.map e.toEmbedding Finset.univ = s := s.map_orderEmbOfFin_univ rfl
  rw [← he, Finset.prod_map, Finset.prod_fn]
  refine S.pseudo_distribution cheap hN (b ∘ e) (b.linearIndependent.comp e e.injective)
    (fun v j => C.c v (e j)) (fun v j => C.reg v _)
    (fun v i j => b.repr (C.c v (e j)) (e i))
    (fun v i j hji => C.upper v _ _ (e.strictMono hji)) ?_
  intro v j
  let f := fun i => b.repr (C.c v (e j)) i • b i
  change _ = ∑ i, f (e.toEmbedding i)
  rw [← Finset.sum_map, he]
  rw [Finset.sum_subset (Finset.subset_univ s) (f := f)]
  · exact (b.sum_repr _).symm
  · intro i _ hi
    have hji := lt_of_not_ge (fun h => hi (hs i (e j) h (s.orderEmbOfFin_mem rfl j)))
    unfold f
    rw [C.upper v _ _ hji, zero_smul]

lemma layers (w : Fin S.r → ℕ) (hw : Monotone w) (m : ℕ) :
    S.Pseudo (∏ j, C.diag j ^ (m - w j)) := by
  have step (i : ℕ) :
      S.Pseudo (∏ j, if w j ≤ i then C.diag j else 1) := by
    rw [← Finset.prod_filter]
    apply C.lower cheap hN
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (fun j k hjk h => (hw (a := j) (b := k) hjk).trans h :
        ∀ j k, j ≤ k → w k ≤ i → w j ≤ i)
  have h := Pseudo.prod (s := Finset.range m) (fun i _ => step i)
  rw [Finset.prod_comm] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_filter,
    show (Finset.range m).filter (fun i => w j ≤ i) = Finset.Ico (w j) m by
      ext; simp [and_comm],
    Finset.prod_const, Nat.card_Ico]

-- Therefore the full determinant to power m dominates the weighted
-- determinant cost if the weights are nondecreasing and ≤ m.
lemma weighted_factor (p : S.Frame) (w : Fin S.r → ℕ)
    (hw : Monotone w) (m : ℕ) (hm : ∀ j, w j ≤ m) :
    ∃ f : S.Cost, S.Pseudo f ∧ S.det p ^ m = (∏ j, C.diag j ^ w j) * f := by
  obtain ⟨g, hg, e⟩ := C.det_factor p
  refine ⟨_, (C.layers cheap hN w hw m).mul (hg.pow m), ?_⟩
  rw [e, mul_pow, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  exact congrArg (· * _) (Finset.prod_congr rfl fun j _ => by
    rw [← pow_add, Nat.add_sub_of_le (hm j)])

end Adapted

lemma regular_cost (v : α) (d : Fin S.d → Derivation k F F)
    (hd : ∀ j, S.Regular v (d j)) :
    (S.h v ^ S.N)⁻¹ * S.t d ∈ S.O v := by
  rw [S.expand v, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [mul_left_comm]
  simp only [← S.dlog_repr]
  exact mul_mem (prod_mem fun j _ => hd j _) (S.t_cost v i)

-- Here we evaluate the invariant theory constraint.
lemma certificate (c : Certificate (fun _ => S.r) S.t)
    (C : ∀ i, S.Adapted (c.basis i)) :
    S.Eff (((S.height ^ S.N)⁻¹) ^ c.m * ∏ i, ∏ j, (C i).diag j ^ c.w i j) := by
  apply S.eff _ c.q c.q_ne
  intro v
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Finset.prod_apply]
  rw [mul_right_comm]
  exact c.mem (S.O' v) (fun i => (C i).c v) (fun i => (C i).upper v)
    ((S.h v.val ^ S.N)⁻¹) (fun j => S.regular_cost v.val _ (fun i => (C i).reg v _))

variable (git : TensorPrinciple) (cheap : FiltrationDeterminantBound) [Finite ι] [CharZero F]
  (hN : 0 < S.N) (p : S.Frame)
include git cheap hN

lemma det_pseudo : S.Pseudo (S.det p) := by
  obtain ⟨C⟩ := S.adapted git p
  obtain ⟨f, hf, e⟩ := C.det_factor p
  rw [e]
  exact (C.lower cheap hN _ (fun _ _ _ _ => Finset.mem_univ _)).mul hf

lemma tensor_pseudo : S.Pseudo ((S.height ^ S.N)⁻¹ * S.det p ^ S.d) := by
  have := Module.Finite.of_basis p
  have dim : finrank F (Derivation k F F) = S.r := by rw [finrank_eq_card_basis p, Fintype.card_fin]
  obtain ⟨c⟩ := git.exists_cert (fun _ => S.r) (fun _ => dim) S.t_ne
  let C i := (S.adapted git (c.basis i)).some
  have hm i j : c.w i j ≤ c.m := by
    rw [← c.w_sum i]
    exact Finset.single_le_sum (f := c.w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  choose f hf e using fun i => (C i).weighted_factor cheap hN p (c.w i) (c.w_mono i) c.m (hm i)
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => e i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib] at he
  apply Pseudo.root c.m_pos
  rw [mul_pow, pow_right_comm (S.det p), he, ← mul_assoc]
  exact (S.certificate c C).pseudo.mul (Pseudo.prod fun i _ => hf i)

end OAI.NumberTheory.Vojta.Geometry.Arc.Data

namespace OAI.NumberTheory.Vojta.Geometry.Arc

/-- Arc argument from the invariant theory and cheap-filtration lemmas. -/
theorem arc (git : InvariantTheory.TensorPrinciple) (cheap : HeightFiltration.FiltrationDeterminantBound) : Claim := by
  intro k F ι α _ _ _ _ _ S a ha p
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hN : 0 < S.N := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at ha; omega
  obtain ⟨m, c, hm, hc, h⟩ := S.eff_of_slope (S.det_pseudo git cheap hN p)
    (S.tensor_pseudo git cheap hN p) a ha
  exact ⟨m, c, hm, hc, fun v hv => h ⟨v, hv⟩⟩

end OAI.NumberTheory.Vojta.Geometry.Arc
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field notation/API

`X.Fn` is mathlib's function field as a type. It is definitionally also the generic
stalk but given a distinct name for typeclass inference.

* `π.spFn` for a scheme over `Sp A` gives the hom `A →+* X.Fn`; induced algebra
  via `letI := π.spFn.toAlgebra`.
* `X.toFn x : X.Os x →+* X.Fn` generization.
* `X.ptFn : X.pt X.Fn` generic point.
-/

section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

lemma Hom.spOs_apply (π : X ⟶ Sp A) (x : X) (a : A) : π.spOs x a = π.spCoord a x := rfl

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line of a boundary

`Cuts I L s` means the regular section `s` of `L` cuts out `I`.
For effective Cartier `I`, this characterizes the pair up to isomorphism.
We realize our chosen section and line, and compare under basic operations.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence LineBundle
open scoped nonZeroDivisors

variable {I J : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

variable {D : Set X} {E : Set Y}

lemma cuts_boundary (h : (boundaryIdeal D).IsCartier) :
    Cuts (boundaryIdeal D) (boundaryLine D) (boundarySection D) :=
  cuts_cartier h

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_SimpleCrossings
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic operations with SNC boundaries -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData

variable {f : X ⟶ S} {D : Set X}

lemma SNC.smooth (h : SNC f D) : Smooth f :=
  have ⟨_, _, hs, _⟩ := h
  hs.smooth

open CategoryTheory.Limits

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Chart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local boundary coordinate systems

We find log charts on relative SNC pairs over reduced bases.
Differential independence in all characteristics is built into the definitions.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {x : X} {ι : Type} [Fintype ι]

open Scheme.IdealSheafData
open scoped nonZeroDivisors

namespace IsLogChart

variable {z : ι → X.Os x}

lemma regular (h : IsLogChart f D x z) (i : ι) : z i ∈ (X.Os x)⁰ :=
  h.chart.coord.mem_nonZeroDivisors i

lemma ne_zero (h : IsLogChart f D x z) (i : ι) : z i ≠ 0 :=
  nonZeroDivisors.ne_zero (h.regular i)

lemma associated (h : IsLogChart f D x z) (hc : (boundaryIdeal D).IsCartier) :
    Associated (boundarySection D x) (∏ i, z i) := by
  obtain ⟨u, hu, e⟩ := exists_unit_of_span_eq ((cuts_boundary hc).regular hc x)
    (((cuts_boundary hc).stalk x).symm.trans h.eqn)
  exact ⟨hu.unit, (mul_comm _ _).trans e⟩

open Filter Topology

end IsLogChart

open KaehlerDifferential

open Scheme.Hom

open Filter Topology OAI.NumberTheory.Transcendence LineBundle

lemma exists_unit_frame (L : X.Line) {a : X.Os x} (ha : IsUnit a) :
    ∃ u : X.Rawˣ, L.RegAt x u.val ∧ u.val x = a := by
  classical
  obtain ⟨s, hs, rfl⟩ := L.sheets.exists_regAt a
  let t : X.Raw := fun y => if IsUnit (s y) then s y else 1
  have ht : IsUnit t :=
    Pi.isUnit_iff.mpr fun y => by dsimp [t]; split <;> simp_all only [isUnit_one]
  exact ⟨ht.unit, RegAt.congr (L := L) hs ((RegAt.eventually_isUnit hs ha).mono
    fun _ hy => (ite_eq_left hy).symm), ite_eq_left ha⟩

variable [IsIntegral X]

lemma IsLogChart.toFn_ne_zero {z : ι → X.Os x} (h : IsLogChart f D x z) (i : ι) :
    X.toFn x (z i) ≠ 0 :=
  (map_ne_zero_iff _ (X.toFn_injective x)).mpr (h.ne_zero i)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Ultrafield_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ultraproduct of varying fields

The arithmetic stages use limits of sequences of points. This file only packages
their fields (and the fields of models/conjugates) into ultraproducts. Equality
is literal eventual equality; this is not a metric ultraproduct.
The ultraproduct machinery is available more generally for commutative rings.

For a constant field one could equally use mathlib's `Filter.Germ`; the explicit
bridge is `Ultrafield.germEquiv` below.
-/

noncomputable section
open Filter
namespace OAI.NumberTheory.Vojta.Geometry
variable {ι : Type*} (u : Ultrafilter ι) (F : ι → Type*) [∀ i, CommRing (F i)]

section

namespace Ultrafield

variable {u F}

lemma mk_eq_iff {x : ∀ i, F i} {y : Ultrafield u F} :
    mk x = y ↔ ∀ᶠ i in u, x i = rep y i := by
  rw [← mk_eq_mk, mk_rep]

end Ultrafield

end

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_GrowthBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic lemmas for the growth API
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Filter MvPolynomial

section linSub
variable {σ τ υ R : Type} [CommRing R]

variable [Fintype τ] [Fintype υ]

theorem linSub_X (M : Matrix σ τ R) (i : σ) :
    linSub M (X i) = ∑ j, C (M i j) * X j := aeval_X _ _

theorem linSub_C (M : Matrix σ τ R) (c : R) :
    linSub M (C c) = C c := aeval_C _ _

theorem linSub_one [DecidableEq τ] :
    linSub (R := R) (τ := τ) 1 = AlgHom.id R _ := by
  ext i
  simp [linSub_X, Matrix.one_apply]

theorem linSub_mul (M : Matrix σ τ R) (N : Matrix τ υ R) :
    linSub (M * N) = (linSub N).comp (linSub M) := by
  ext i
  simp only [linSub_X, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, AlgHom.comp_apply,
    linSub_C, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]

theorem totalDegree_linSub_le (M : Matrix σ τ R) (p : MvPolynomial σ R) :
    totalDegree (linSub M p) ≤ p.totalDegree := by
  cases subsingleton_or_nontrivial R
  · simp [Subsingleton.elim p 0]
  have h (i : σ) : totalDegree (∑ j, C (M i j) * X j) ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => (totalDegree_mul _ _).trans (by simp)
  exact (totalDegree_bind₁_le h p).trans_eq (mul_one _)

end linSub

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_PolynomialExtension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ExtensionDatum.mk_red
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending Frobenius probes to polynomial rings

The main construction `Probes.poly` takes a separating family of forms on
coefficients in an ultraproduct and constructs one on polynomials, with degree
control after extraction. Polynomial variables act by q-th powers; we sort
monomials by residues modulo q.

All rings here will ultimately be domains, and q will be a power of the
characteristic (at each index) although that's not required yet.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth

open Filter MvPolynomial


namespace Rep
variable {I : Type} {u : Ultrafilter I} {S : I → Type} [∀ i, CommRing (S i)]
  {x y : Ultrafield u S} {xs ys : ∀ i, S i}

theorem pow (h : Rep x xs) (n : ℕ) : Rep (x ^ n) (fun i => xs i ^ n) :=
  (map_pow Ultrafield.mk xs n).trans (congrArg (· ^ n) h)

theorem sum {J : Type} {x : J → Ultrafield u S} {xs : J → ∀ i, S i}
    (s : Finset J) (h : ∀ j ∈ s, Rep (x j) (xs j)) :
    Rep (∑ j ∈ s, x j) (fun i => ∑ j ∈ s, xs j i) := by
  unfold Rep
  rw [show (fun i => ∑ j ∈ s, xs j i) = (∑ j ∈ s, xs j) by ext i; simp, map_sum]
  exact Finset.sum_congr rfl h

end Rep

variable {I : Type} {u : Ultrafilter I} {S : I → Type} [∀ i, CommRing (S i)]
variable {σ : Type}

variable {q : I → ℕ}

variable {R : Type} [CommRing R]

variable {e : R →+* Ultrafield u S}

theorem Probes.poly_deg [Finite σ] {P : Probes e} {hq : ∀ i, 0 < q i}
    {ψ} (hψ : ψ ∈ (P.poly σ hq).maps)
    {x : bd σ u S q} {n : ℕ} (hx : DegLe q x.val n) :
    totalDegree (ψ x) ≤ n := by
  obtain ⟨φ, _, b, _, hc⟩ := hψ
  refine Finset.sup_le fun d hd => hx.degree_of_ic hq (b := b) (fun he => ?_)
  exact mem_support_iff.mp hd (by rw [hc, he, map_zero])

theorem Probes.poly_coeff [Finite σ] {P : Probes e} {hq : ∀ i, 0 < q i}
    {ψ} (hψ : ψ ∈ (P.poly σ hq).maps)
    (x : bd σ u S q) (d : σ →₀ ℕ) :
    ∃ φ ∈ P.maps, ∃ c, MvPolynomial.coeff d (ψ x) = φ (ic c x.val) := by
  obtain ⟨φ, hφ, _, _, hc⟩ := hψ
  exact ⟨φ, hφ, _, hc x d⟩

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_FrobeniusProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probes at a Frobenius scale

We define the property of having "bounded probes": linear forms on internal
elements for the scalar action via q-powers, taking internal boxes to
finite-dimensional subspaces.

We also provide compatibility with internal polynomial rings and some lemmas
on their standard-polynomial inclusions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth

open Filter MvPolynomial

section Standard
variable {I : Type} {u : Ultrafilter I}
  {R : Type} [CommRing R] {S : I → Type} [∀ i, CommRing (S i)] {σ : Type}

variable {e : R →+* Ultrafield u S}

theorem Rep.standard_C (σ : Type) {a : R} {as : ∀ i, S i} (h : Rep (e a) as) :
    Rep (standard σ e (C a)) (fun i => C (as i)) :=
  h.polyMap_C σ

theorem rep_standard_X (e : R →+* Ultrafield u S) (s : σ) :
    Rep (standard σ e (X s)) (fun _ => X s) :=
  (rep_polyMap_X e (fun _ => 1) s).congr (by simp)


theorem standard_deg (e : R →+* Ultrafield u S) (p : MvPolynomial σ R) :
    ∃ d, ∀ᶠ i in u, totalDegree ((standard σ e p).rep i) ≤ d := by
  have : ∃ d, DegLe (fun _ => 1) (standard σ e p) d :=
    (polyMap σ e (fun _ => 1) p).property
  simpa only [DegLe, mul_one] using this

theorem ic_standard (e : R →+* Ultrafield u S) (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    ic (fun _ => d) (standard σ e p) = e (MvPolynomial.coeff d p) := by
  classical
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    have h := Rep.rep (e a)
    rw [coeff_C]
    split
    · rw [((h.standard_C σ).ic _).eq_iff h]
      simp_all
    · rw [map_zero, ((h.standard_C σ).ic _).eq_iff Rep.zero]
      simp_all [coeff_C]
  | add p p' ih ih' =>
    rw [map_add, ic_add, ih, ih', MvPolynomial.coeff_add, map_add]
  | mul_X p s ih =>
    have h := Rep.rep (standard σ e p)
    rw [mul_comm, map_mul, coeff_X_mul']
    split
    · rw [← ih, (((rep_standard_X e s).mul h).ic _).eq_iff (h.ic _)]
      simp_all [coeff_X_mul']
    · rw [map_zero, (((rep_standard_X e s).mul h).ic _).eq_iff Rep.zero]
      simp_all [coeff_X_mul']

theorem standard_injective (he : Function.Injective e) :
    Function.Injective (standard σ e) := by
  intro p p' h
  ext d
  apply he
  rw [← ic_standard, ← ic_standard, h]

variable {T : I → Type} [∀ i, CommRing (T i)]

/-- Standard polynomials sent through an internal ring map. -/
theorem standard_comp (e : R →+* Ultrafield u S)
    (g : ∀ i, MvPolynomial σ (S i) →+* T i) :
    (Ultrafield.map g).comp (standard σ e) =
      eval₂Hom ((Ultrafield.map (fun i => (g i).comp C)).comp e)
        (fun s => Ultrafield.mk (fun i => g i (X s))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, eval₂Hom_C, RingHom.comp_apply]
    have h := Rep.rep (e a)
    rw [((h.standard_C σ).map g).eq_iff (h.map _)]
    exact .of_forall fun _ => rfl
  · intro s
    rw [RingHom.comp_apply, eval₂Hom_X']
    exact Eq.symm ((rep_standard_X e s).map g)

theorem ultra_map_injective {g : ∀ i, S i →+* T i} (hg : ∀ i, Function.Injective (g i)) :
    Function.Injective (Ultrafield.map (u := u) g) := by
  intro x y
  have hx := Rep.rep x
  have hy := Rep.rep y
  rw [(hx.map g).eq_iff (hy.map g), hx.eq_iff hy]
  exact fun h => h.mono fun i hi => hg i hi

end Standard

variable {k : Type} [Field k]

variable {U : UltraDatum k}
section Frobenius

variable {R : Type} [CommRing R]
  {S : U.I → Type} [∀ i, CommRing (S i)] [∀ i, CharP (S i) (U.p i)]

variable {e : R →+* Ultrafield U.u S}

theorem Rep.twisted (m : ℕ) {x : R} {xs : ∀ i, S i} (h : Rep (e x) xs) :
    Rep (twist e m x) (fun i => xs i ^ q U m i) :=
  h.map _

/-- Twisted action on controlled polynomials is the q-power of the
standard inclusion. -/
theorem comp_polyMap_twist (σ : Type) (e : R →+* Ultrafield U.u S) (m : ℕ) :
    (bd σ U.u S (q U m)).subtype.comp (polyMap σ (twist e m) (q U m)) =
      twist (standard σ e) m := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have h := Rep.rep (e a)
    simp only [RingHom.comp_apply, Subring.coe_subtype]
    rw [((h.twisted m).polyMap_C σ).eq_iff ((h.standard_C σ).twisted m)]
    simp
  · intro s
    simp only [RingHom.comp_apply, Subring.coe_subtype]
    rw [(rep_polyMap_X ..).eq_iff ((rep_standard_X e s).twisted m)]
    simp

theorem Rep.polyMap_twist {σ : Type} {p : MvPolynomial σ R} {ps : ∀ i, MvPolynomial σ (S i)}
    (h : Rep (standard σ e p) ps) (m : ℕ) :
    Rep (polyMap σ (twist e m) (q U m) p).val (fun i => ps i ^ q U m i) := by
  rw [show (polyMap σ (twist e m) (q U m) p).val = twist (standard σ e) m p from
    RingHom.congr_fun (comp_polyMap_twist σ e m) p]
  exact h.twisted m

end Frobenius

variable {G : Type} [Field G] [Algebra k G]

theorem rep_red (E : ExtensionDatum U G) (g : G) :
    Rep (E.incl g) (fun i => E.red i g) :=
  E.mk_red g

variable {E : ExtensionDatum U G} {m n : ℕ} {s t : Finset G}
  {x : Ultrafield U.u E.G'}

theorem Rep.inBox {xs : ∀ i, E.G' i} (h : Rep x xs) :
    InBox E m s n x ↔ ∀ᶠ i in U.u, xs i ∈ E.box s i ^ (n * q U m i) := by
  apply eventually_congr
  filter_upwards [h.eq (Rep.rep _)] with i hi
  rw [hi]

theorem InBox.twist_mul (hx : InBox E m s n x) (h : s ⊆ t) {g : G} (hg : g ∈ t) :
    InBox E m t (1+n) (twist E.incl m g * x) := by
  apply (((rep_red E g).twisted m).mul (Rep.rep x)).inBox.mpr
  filter_upwards [hx] with i hi
  rw [add_mul, one_mul, pow_add]
  exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (E.red_mem_box _ hg) _)
    (E.box_pow_mono h _ le_rfl hi)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_PolynomialBoxes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial boxes

With respect to finite algebra generators and coordinates, we consider a box:
the degree filtration on the polynomial algebra, with each generator and each
variable costing one unit. We compare with total degree and coefficient bounds.

We also prove the peeling lemma: a high box is spanned by q-th powers of
generators times a lower box.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
open MvPolynomial
variable {σ : Type} [Fintype σ] {J : Type}
variable {k G : Type} [CommRing k] [CommRing G] [Algebra k G]


theorem peel [Fintype J] {t : J → G} {n q : ℕ} (h : Fintype.card J * q < q + n)
    {x : G} (hx : x ∈ Submodule.span k (Set.range t) ^ (q+n)) :
    ∃ y : J → G, (∀ j, y j ∈ Submodule.span k (Set.range t) ^ n) ∧
      x = ∑ j, t j ^ q * y j := by
  classical
  rw [Submodule.span_pow] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp hx
    choose g hg using hf
    obtain ⟨j, hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g
      (n := q) (by simpa)
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hj.le
    have hprod : ∏ i ∈ s, f i = t j ^ q := by
      calc
        _ = ∏ _ ∈ s, t j := Finset.prod_congr rfl fun i hi => by
          rw [← hg, (Finset.mem_filter.mp (hs hi)).2]
        _ = _ := by simp [hcard]
    refine ⟨fun k => if k = j then ∏ i ∈ sᶜ, f i else 0, ?_, ?_⟩
    · intro k
      dsimp only
      split
      · rw [Submodule.span_pow]
        apply Submodule.subset_span
        simpa [Finset.card_compl, hcard] using Set.finsetProd_mem_finsetProd sᶜ
          (fun _ => Set.range t) f (fun i _ => ⟨_, hg i⟩)
      · exact Submodule.zero_mem _
    · rw [← s.prod_mul_prod_compl, hprod]
      simp
  | zero => exact ⟨fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨y, hy', rfl⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨fun j => y j + z j, fun j => Submodule.add_mem _ (hy' j) (hz j),
      by simp [mul_add, Finset.sum_add_distrib]⟩
  | smul a _ _ hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨fun j => a • y j, fun j => Submodule.smul_mem _ _ (hy j),
      by simp [Finset.smul_sum]⟩

theorem gen_mem_pb (t : J → G) (N : Matrix σ σ G) (a) :
    generators t N a ∈ pb k t N := Submodule.subset_span ⟨_, rfl⟩

theorem one_le_pb (t : J → G) (N : Matrix σ σ G) :
    1 ≤ pb k t N := Submodule.one_le.mpr (gen_mem_pb t N none)

variable {t : J → G} {N : Matrix σ σ G} {p : MvPolynomial σ G} {n : ℕ}

theorem deg_of_mem_pb [Nontrivial G] (hp : p ∈ pb k t N ^ n) :
    p.totalDegree ≤ n := by
  suffices pb k t N ^ n ≤ (restrictTotalDegree σ G n).restrictScalars k from
    (mem_restrictTotalDegree ..).mp (this hp)
  rw [pb, Submodule.span_pow, Submodule.span_le]
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp hx
  apply (mem_restrictTotalDegree ..).mpr
  apply (totalDegree_finsetProd ..).trans
  apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans (by simp)
  intro i _
  obtain ⟨a, ha⟩ := hf i
  rw [← ha]
  rcases a with _|(_|a)
  · simp [generators]
  · simp [generators]
  · exact (totalDegree_linSub_le N (X a)).trans (by simp)

theorem pb_pow_le_coeffsIn (V : Submodule k G) (h1 : (1 : G) ∈ V)
    (ht : ∀ j, t j ∈ V) (hN : ∀ a b, N a b ∈ V) (n : ℕ) :
    pb k t N ^ n ≤ coeffsIn σ (V ^ n) := by
  by_cases hn : n = 0
  · rw [hn, pow_zero, pow_zero, Submodule.one_le, ← map_one C, C_mem_coeffsIn]
    exact Submodule.one_le.mp le_rfl
  rw [coeffsIn_pow hn]
  apply pow_le_pow_left'
  rw [pb, Submodule.span_le]
  rintro _ ⟨(_|(_|a)), rfl⟩
  · change 1 ∈ coeffsIn σ V
    rwa [← map_one C, C_mem_coeffsIn]
  · exact C_mem_coeffsIn.mpr (ht _)
  · classical
    rw [generators, linSub_X]
    apply Submodule.sum_mem
    intro b _
    rw [mem_coeffsIn]
    intro d
    rw [coeff_C_mul, coeff_X]
    split <;> simp [hN]

theorem linSub_mem_pb {m : ℕ}
    (hc : ∀ d, MvPolynomial.coeff d p ∈ Submodule.span k (insert 1 (Set.range t)) ^ m)
    (hd : p.totalDegree ≤ n) :
    linSub N p ∈ pb k t N ^ (m+n) := by
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd'
  rw [monomial_eq, map_mul, linSub_C, pow_add]
  apply Submodule.mul_mem_mul
  · let f := IsScalarTower.toAlgHom k G (MvPolynomial σ G)
    suffices (Submodule.span k (insert 1 (Set.range t)) ^ m).map f.toLinearMap ≤
        pb k t N ^ m from this ⟨_, hc d, rfl⟩
    rw [Submodule.map_pow, Submodule.map_span]
    apply pow_le_pow_left'
    apply Submodule.span_le.mpr
    rintro _ ⟨_, (rfl | ⟨j, rfl⟩), rfl⟩
    · change C 1 ∈ pb k t N
      rw [map_one]
      exact gen_mem_pb _ _ none
    · exact gen_mem_pb _ _ (some (.inl j))
  · apply pow_le_pow_right' (one_le_pb (k := k) t N) ((le_totalDegree hd').trans hd)
    rw [Finsupp.prod, map_prod, Finsupp.sum]
    generalize d.support = s
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
      exact Submodule.one_le.mp le_rfl
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, map_pow]
      exact Submodule.mul_mem_mul
        (Submodule.pow_mem_pow _ (gen_mem_pb t N (some (.inr a))) _) ih

theorem fg_linSub (N : Matrix σ σ G) (n : ℕ) {V : Submodule k G} (hV : V.FG) :
    ∃ W : Submodule k G, W.FG ∧ ∀ p : MvPolynomial σ G,
      p.totalDegree ≤ n → p ∈ coeffsIn σ V → linSub N p ∈ coeffsIn σ W := by
  obtain ⟨s, rfl⟩ := hV
  let t : s → G := (↑)
  let W := Submodule.span k (insert 1 (Set.range t ∪ Set.range (Function.uncurry N)))
  have hW : W.FG :=
    Submodule.fg_span (((Set.finite_range _).union (Set.finite_range _)).insert _)
  have h : pb k t N ^ (1+n) ≤ coeffsIn σ (W ^ (1+n)) :=
    pb_pow_le_coeffsIn W
      (Submodule.subset_span (Or.inl rfl))
      (fun j => Submodule.subset_span (Or.inr (Or.inl ⟨j, rfl⟩)))
      (fun a b => Submodule.subset_span (Or.inr (Or.inr ⟨⟨a, b⟩, rfl⟩))) _
  refine ⟨_, hW.pow (1+n), fun p hd hc => h (linSub_mem_pb (fun d => ?_) hd)⟩
  rw [pow_one]
  refine Submodule.span_mono ?_ (mem_coeffsIn.mp hc d)
  intro x hx
  exact Or.inr ⟨⟨x, hx⟩, rfl⟩

theorem gen_mul_mem [DecidableEq σ] {M : Matrix σ σ G} (h : N * M = 1)
    (A : Subalgebra k G) (ht : ∀ j, t j ∈ A) (V : Submodule A G)
    (hp : p ∈ coeffsIn σ V) (i) :
    linSub M (generators t N i) * p ∈ coeffsIn σ V := by
  rcases i with _|(_|a)
  · simpa [generators]
  · rename_i j
    rw [generators, linSub_C, mem_coeffsIn]
    intro d
    rw [coeff_C_mul]
    exact V.smul_mem (⟨t j, ht j⟩ : A) (mem_coeffsIn.mp hp d)
  · rw [generators, ← AlgHom.comp_apply, ← linSub_mul, h, linSub_one, AlgHom.id_apply,
      mem_coeffsIn]
    intro d
    rw [coeff_X_mul']
    split
    · exact mem_coeffsIn.mp hp _
    · exact V.zero_mem

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_BoundedProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extraction from bounded probes

Pass probes through the polynomial ring, apply them to powers of the
given polynomial. On each chart, the given polynomial satisfies a box
bound; this transfers via peeling to the probe images, giving a uniform
chart bound even as the power varies.

In particular the extraction is from a single family of probes that
works for all the charts. We don't require the probes to *commute* with
substitutions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth

open Filter MvPolynomial

variable {σ : Type} [Fintype σ]
variable {k : Type} [Field k] {U : UltraDatum k}
variable {G : Type} [Field G] [Algebra k G]
variable {J : Type}

variable {E : ExtensionDatum U G} {m : ℕ}
variable {t : J → G} {N M : Matrix σ σ G} {n : ℕ} {p : InternalPolynomial σ U.u E.G'}

theorem Rep.inPB {ps} (h : Rep p ps) :
    InPB E m t N n p ↔
      ∀ᶠ i in U.u, ps i ∈
        pb (U.k' i) (E.red i ∘ t) (N.map (E.red i)) ^ (n * q U m i) := by
  apply eventually_congr
  filter_upwards [h.eq (Rep.rep _)] with i hi
  rw [hi]

theorem InPB.pow (h : InPB E m t N n p) (d : ℕ) :
    InPB E m t N (d*n) (p^d) := by
  apply ((Rep.rep p).pow d).inPB.mpr
  filter_upwards [h] with i hi
  rw [mul_assoc, mul_comm d, pow_mul]
  exact Submodule.pow_mem_pow _ hi d

theorem InPB.mono (h : InPB E m t N n p) {n'} (hn : n ≤ n') :
    InPB E m t N n' p := by
  filter_upwards [h] with i hi
  exact pow_le_pow_right' (one_le_pb (k := U.k' i) (E.red i ∘ t) (N.map (E.red i)))
    (Nat.mul_le_mul_right _ hn) hi

theorem InPB.deg (h : InPB E m t N n p) :
    DegLe (q U m) p n := by
  filter_upwards [h] with i hi using deg_of_mem_pb hi

theorem rep_gen (E : ExtensionDatum U G) (t : J → G) (N : Matrix σ σ G) (a) :
    Rep (standard σ E.incl (generators t N a))
      (fun i => generators (E.red i ∘ t) (N.map (E.red i)) a) := by
  rcases a with _|(j|a)
  · simp only [generators, map_one]
    exact Rep.one
  · exact (rep_red E (t j)).standard_C σ
  · simp only [generators, linSub_X, map_sum, map_mul, Matrix.map_apply]
    exact Rep.sum _ fun b _ =>
      ((rep_red E (N a b)).standard_C σ).mul (rep_standard_X E.incl b)

local notation "Q" => q U m
local notation "B" => bd σ U.u E.G' Q
local notation "τ" => polyMap σ (twist E.incl m) Q

theorem peel_internal [Fintype J] (hn : Fintype.card (Option (J ⊕ σ)) ≤ n)
    {x : B} (hx : InPB E m t N (n+1) x.val) :
    ∃ y : Option (J ⊕ σ) → B, (∀ a, InPB E m t N n (y a).val) ∧
      x = ∑ a, τ (generators t N a) * y a := by
  have h : ∀ᶠ i in U.u, ∃ y : Option (J ⊕ σ) → MvPolynomial σ (E.G' i),
      (∀ a, y a ∈ pb (U.k' i) (E.red i ∘ t) (N.map (E.red i)) ^ (n * Q i)) ∧
      x.val.rep i = ∑ a, generators (E.red i ∘ t) (N.map (E.red i)) a ^ Q i * y a := by
    filter_upwards [hx] with i hi
    rw [add_comm n, add_mul, one_mul] at hi
    apply peel _ hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by simpa using q_pos U m i)
  obtain ⟨ys, hys⟩ := Filter.skolem.mp h
  have hy (a) : InPB E m t N n (Ultrafield.mk (fun i => ys i a)) := by
    apply (Rep.mk _).inPB.mpr
    filter_upwards [hys] with i hi using hi.1 a
  refine ⟨fun a => ⟨_, n, (hy a).deg⟩, hy, ?_⟩
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  have hsum := Rep.sum Finset.univ fun a _ =>
    ((rep_gen E t N a).polyMap_twist m).mul (Rep.mk (fun i => ys i a))
  exact ((Rep.rep _).eq_iff hsum).mpr (hys.mono fun i hi => hi.2)

variable {P : Probes (twist E.incl m)}
local notation "PP" => P.poly σ (q_pos U m)

theorem probe_fixed [Finite J] (hP : Bounded E m P)
    (t : J → G) (N M : Matrix σ σ G) (n : ℕ) :
    ∃ W : Submodule k G, W.FG ∧ ∀ ψ ∈ (PP).maps, ∀ x : B,
      InPB E m t N n x.val → linSub M (ψ x) ∈ coeffsIn σ W := by
  obtain ⟨s, hs⟩ :=
    ((Set.finite_range t).union (Set.finite_range (Function.uncurry N))).exists_finset_coe
  obtain ⟨V, hV, h⟩ := hP s n
  obtain ⟨W, hW, hw⟩ := fg_linSub M n hV
  refine ⟨W, hW, fun ψ hψ x hx => hw _ (Probes.poly_deg hψ hx.deg) ?_⟩
  rw [mem_coeffsIn]
  intro d
  obtain ⟨φ, hφ, c, hc⟩ := Probes.poly_coeff hψ x d
  rw [hc]
  apply h φ hφ
  apply ((Rep.rep x.val).ic c).inBox.mpr
  filter_upwards [hx] with i hi
  refine mem_coeffsIn.mp (pb_pow_le_coeffsIn (E.box s i) ?_ ?_ ?_ _ hi) _
  · exact Submodule.one_le.mp (E.one_le_box _ _)
  · intro j
    apply E.red_mem_box
    exact hs.ge <| Or.inl ⟨j, rfl⟩
  · intro a b
    apply E.red_mem_box
    exact hs.ge <| Or.inr ⟨⟨a, b⟩, rfl⟩

variable [DecidableEq σ]

theorem probe_all [Fintype J] (hP : Bounded E m P)
    (A : Subalgebra k G) (ht : ∀ j, t j ∈ A) (hNM : N * M = 1) :
    ∃ s : Finset G, ∀ ψ ∈ (PP).maps, ∀ n, ∀ x : B,
      InPB E m t N n x.val →
        linSub M (ψ x) ∈ coeffsIn σ (Submodule.span A (s : Set G)) := by
  let r := Fintype.card (Option (J ⊕ σ))
  obtain ⟨_, ⟨s, rfl⟩, h⟩ := probe_fixed hP t N M r
  refine ⟨s, fun ψ hψ n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    by_cases hn : n ≤ r
    · exact mem_coeffsIn.mpr fun d => Submodule.span_le_restrictScalars k A _
        (mem_coeffsIn.mp (h ψ hψ x (hx.mono hn)) d)
    · cases n with
      | zero => exact (hn (Nat.zero_le _)).elim
      | succ n =>
        have hr : r ≤ n := by omega
        obtain ⟨y, hy, rfl⟩ := peel_internal hr hx
        rw [map_sum, map_sum]
        apply Submodule.sum_mem
        intro a _
        rw [(PP).linear ψ hψ, map_mul]
        exact gen_mul_mem hNM A ht _ (ih n (Nat.lt_succ_self _) _ (hy a)) a

theorem red_matrix_rel (E : ExtensionDatum U G) (h : M * N = 1) :
    ∀ᶠ i in U.u, M.map (E.red i) * N.map (E.red i) = 1 := by
  simp_rw [← Matrix.ext_iff, eventually_all]
  intro a b
  have h1 : Rep (E.incl ((M * N) a b))
      (fun i => (M.map (E.red i) * N.map (E.red i)) a b) := by
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
    exact Rep.sum _ fun c _ => (rep_red E (M a c)).mul (rep_red E (N c b))
  have h2 : Rep (E.incl ((1 : Matrix σ σ G) a b)) (fun i => (1 : Matrix σ σ (E.G' i)) a b) := by
    by_cases he : a = b
    · simpa only [Matrix.one_apply, ite_eq_left he, map_one] using
        (Rep.one (u := U.u) (S := E.G'))
    · simpa only [Matrix.one_apply, ite_eq_right he, map_zero] using
        (Rep.zero (u := U.u) (S := E.G'))
  exact (h1.eq_iff h2).mp (by rw [h])

theorem chart (hP : Bounded E m P) (A : Subalgebra k G) (h : G)
    (hM : IsUnit M) (x : B)
    {R : ∀ i, MvPolynomial σ (E.G' i)} (hx : Rep x.val R)
    (hc : E.CostAll A Q (fun i => Set.range (fun b =>
      E.red i h ^ Q i * coeff b (linSub (M.map (E.red i)) (R i))))) :
    ∃ s : Finset G, ∀ n : ℕ, ∀ ψ ∈ (PP).maps, ∀ b,
      h ^ n * coeff b (linSub M (ψ (x^n))) ∈ Submodule.span A (s : Set G) := by
  obtain ⟨d, hd⟩ := x.property
  obtain ⟨s, hs, c, hc⟩ := hc
  let t : s → G := (↑)
  let N : Matrix σ σ G := ↑(hM.unit⁻¹)
  have hMN : M * N = 1 := hM.unit.val_inv
  have hNM : N * M = 1 := hM.unit.inv_val
  have hb : InPB E m t N (c+d) (τ (C h) * x).val := by
    rw [Subring.coe_mul]
    apply ((((rep_red E h).twisted m).polyMap_C σ).mul hx).inPB.mpr
    filter_upwards [red_matrix_rel E hMN, hc, hx.degLe.mp hd] with i hi hci hdi
    let y := C (E.red i h ^ Q i) * linSub (M.map (E.red i)) (R i)
    have he : linSub (N.map (E.red i)) y = C (E.red i h ^ Q i) * R i := by
      dsimp [y]
      rw [map_mul, linSub_C, ← AlgHom.comp_apply, ← linSub_mul, hi, linSub_one]
      rfl
    rw [add_mul, ← he]
    apply linSub_mem_pb
    · intro b
      have he' : Set.range (E.red i ∘ t) = E.red i '' (s : Set G) := by
        rw [Set.range_comp]
        simp [t]
      rw [he']
      exact hci _ ⟨b, (coeff_C_mul ..).symm⟩
    · refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_linSub_le ..).trans hdi
  obtain ⟨s', hs'⟩ := probe_all hP A (t := t) (fun j => hs j.property) hNM
  refine ⟨s', fun n ψ hψ b => ?_⟩
  have hb' : InPB E m t N (n*(c+d)) ((τ (C h) * x)^n).val := by
    rw [Subring.coe_pow]
    exact hb.pow n
  have hmem := mem_coeffsIn.mp (hs' ψ hψ _ _ hb') b
  rw [mul_pow, ← map_pow (τ), ← map_pow C, (PP).linear ψ hψ, map_mul, linSub_C,
    coeff_C_mul] at hmem
  exact hmem

theorem extraction (hprobes : HasProbes E) : E.GoodExtraction := by
  intro σ _ _ J A h M hM m N R _ hR hc
  obtain ⟨P, hP⟩ := hprobes m
  obtain ⟨hne, hd⟩ := eventually_and.mp hR
  let x : bd σ U.u E.G' (q U m) := ⟨Ultrafield.mk R, N, (Rep.mk R).degLe.mpr hd⟩
  have hx : Rep x.val R := Rep.mk R
  choose s hs using fun j => chart hP (A j) (h j) (hM j) x hx (hc j)
  refine ⟨s, fun n => ?_⟩
  have hx' : Rep (x^n).val (fun i => R i ^ n) := by
    rw [Subring.coe_pow]
    exact hx.pow n
  have hn : x^n ≠ 0 := by
    have : (x^n).val ≠ 0 :=
      (hx'.ne_iff Rep.zero).mpr (hne.mono fun _ hi => pow_ne_zero _ hi)
    exact fun h => this (by rw [h]; rfl)
  obtain ⟨ψ, hψ, hψx⟩ := (P.poly σ (q_pos U m)).sep hn
  refine ⟨ψ (x^n), hψx, Probes.poly_deg hψ ?_, fun j => hs j n ψ hψ⟩
  apply hx'.degLe.mpr
  filter_upwards [hd] with i hi
  rw [mul_assoc]
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hi)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_LinearExtension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending probes

Suppose A → B already has a family of probes, and we have inclusions
of A and B in fields K and F respectively, with K = Frac(A) mapping
compatibly into F. Then K → F has a family of probes with control on
the B-span of a finite subset of F.

This uses some standard facts on modules over domains:
* Finite torsion-free modules inject into finite free modules (scale to a
  submodule spanned by a linearly independent family).
* The fraction field is injective as a module over the domain (Baer).

We also prove a lemma to pass probes K → F to probes G → F for G a finite
extension of K inside F.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth


open Module in
/-- Finite separating dual family. The argument is the scaling idea also
used in mathlib `Module.basisOfFiniteTypeTorsionFree`. -/
theorem finite_dual (B M : Type) [CommRing B] [IsDomain B] [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module.IsTorsionFree B M] :
    ∃ s : Set (M →ₗ[B] B), s.Finite ∧ ∀ x : M, x ≠ 0 → ∃ φ ∈ s, φ x ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank B M))
  let W := Submodule.span B (Set.range f)
  have ht : IsTorsion B (M ⧸ W) := by
    apply finrank_eq_zero_iff_isTorsion.mp
    simpa [W, finrank_span_eq_card hf] using W.finrank_quotient_add_finrank
  obtain ⟨d, haw, hd⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  let e : M →ₗ[B] W := (LinearMap.lsmul B M d).codRestrict W fun x =>
    (Submodule.Quotient.mk_eq_zero W).mp (Submodule.mem_annihilator.mp haw (W.mkQ x) trivial)
  let basis : Basis _ B W := Basis.span hf
  refine ⟨Set.range (fun i => (basis.coord i).comp e), Set.finite_range _, fun x hx => ?_⟩
  by_contra! hc
  have he : e x = 0 := basis.ext_elem fun i => by rw [map_zero]; exact hc _ ⟨i, rfl⟩
  exact smul_ne_zero (nonZeroDivisors.ne_zero hd) hx (congrArg Subtype.val he)

theorem field_injective {A K : Type} [CommRing A] [Field K] [Algebra A K]
    (h : Function.Injective (algebraMap A K)) : Module.Injective A K := by
  apply Module.Baer.injective
  intro I g
  by_cases hz : ∀ x : I, x = 0
  · exact ⟨0, fun x hx => by rw [hz ⟨x, hx⟩, map_zero]; rfl⟩
  obtain ⟨y, hy⟩ := not_forall.mp hz
  refine ⟨LinearMap.toSpanSingleton A K (g y / algebraMap A K y), fun x hx => ?_⟩
  have hn : algebraMap A K y ≠ 0 := (map_ne_zero_iff _ h).mpr (fun he => hy (Subtype.ext he))
  rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def, ← mul_div_assoc, div_eq_iff hn,
    mul_comm _ (algebraMap A K y), ← Algebra.smul_def, ← Algebra.smul_def,
    ← map_smul, ← map_smul]
  congr 1
  exact Subtype.ext (mul_comm _ _)

theorem sep_extend {A K F : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [Module.Injective A K] [AddCommGroup F] [Module A F] [Module.IsTorsionFree A F]
    (W : Submodule A F) (P : (W →ₗ[A] K) → Prop) (h0 : P 0)
    (h : ∀ y : W, y ≠ 0 → ∃ f, P f ∧ f y ≠ 0)
    (x : F) (hx : x ≠ 0) :
    ∃ g : F →ₗ[A] K, P (g.comp W.subtype) ∧ g x ≠ 0 := by
  by_cases he : ∃ a : A, a ≠ 0 ∧ a • x ∈ W
  · obtain ⟨a, ha, haw⟩ := he
    obtain ⟨f, hf, hf'⟩ := h ⟨_, haw⟩ (fun hy => smul_ne_zero ha hx (congrArg Subtype.val hy))
    obtain ⟨g, hg⟩ := Module.Injective.out W.subtype W.subtype_injective f
    refine ⟨g, ?_, fun he => hf' ?_⟩
    · rwa [show g.comp W.subtype = f from LinearMap.ext hg]
    · rw [← hg]
      change g (a • x) = 0
      rw [map_smul, he, smul_zero]
  · let j := LinearMap.toSpanSingleton A _ (W.mkQ x)
    have hj : Function.Injective j := by
      apply (injective_iff_map_eq_zero j).mpr
      intro a ha
      rw [show j a = a • W.mkQ x from rfl, ← map_smul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at ha
      by_contra hn
      exact he ⟨a, hn, ha⟩
    obtain ⟨g, hg⟩ := Module.Injective.out j hj (Algebra.linearMap A K)
    refine ⟨g.comp W.mkQ, ?_, ?_⟩
    · have he' : W.mkQ.comp W.subtype = 0 :=
        LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero W).mpr y.property
      simpa [LinearMap.comp_assoc, he']
    · have : g (W.mkQ x) = 1 := by simpa [j] using hg 1
      exact this.symm ▸ one_ne_zero

theorem probes_of_good {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (Good : (S →+ R) → Prop)
    (h : ∀ x : S, x ≠ 0 → ∃ φ : S →ₗ[R] R, Good φ.toAddMonoidHom ∧ φ x ≠ 0) :
    ∃ P : Probes (algebraMap R S), ∀ φ ∈ P.maps, Good φ := by
  refine ⟨{ maps := {φ | Good φ ∧ ∀ a x, φ (algebraMap R S a * x) = a * φ x}
            linear := fun _ h => h.2
            sep := ?_ },
          fun _ h => h.1⟩
  intro x hx
  obtain ⟨φ, hg, hx⟩ := h x hx
  exact ⟨φ.toAddMonoidHom, ⟨hg, fun a y => by rw [← Algebra.smul_def]; exact φ.map_smul a y⟩, hx⟩

theorem probes_field (K F : Type) [Field K] [Field F] (e : K →+* F) :
    Nonempty (Probes e) := by
  let := e.toAlgebra
  obtain ⟨P, _⟩ := probes_of_good (R := K) (S := F) (fun _ => True) (by
    intro x hx
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hx
    exact ⟨φ, trivial, by rw [hφ]; exact one_ne_zero⟩)
  exact ⟨P⟩

/-- Lift probes on A → B to probes on K → F, controlling values on
multiples of specified elements of F by arbitrary elements of B. -/
theorem lift_probes
    {A B K F : Type} [CommRing A] [IsDomain A] [CommRing B] [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K]
    {i : A →+* B} (P : Probes i)
    (j : K →+* F) (k : B →+* F)
    (hk : Function.Injective k) (h : ∀ a, j (algebraMap A K a) = k (i a))
    {ι : Type} [Finite ι] (x : ι → F) :
    ∃ (P' : Probes j) (s : Set B), s.Finite ∧
      ∀ ψ ∈ P'.maps, ∀ l b, ∃ c ∈ s, ∃ φ ∈ P.maps,
        ψ (k b * x l) = algebraMap A K (φ (b * c)) := by
  have : IsDomain B := Function.Injective.isDomain k hk
  let := i.toAlgebra
  let := j.toAlgebra
  let := k.toAlgebra
  let := (j.comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K F := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A B F := .of_algebraMap_eq h
  have hi := IsFractionRing.injective A K
  have : Module.IsTorsionFree A F :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (j.injective.comp hi)
  have : Module.IsTorsionFree B F := Module.isTorsionFree_iff_algebraMap_injective.mpr hk
  have : Module.Injective A K := field_injective hi
  -- The B-span is finite, torsion-free, so linear forms separate.
  let W := Submodule.span B (Set.range x)
  let v (l : ι) : W := ⟨x l, Submodule.subset_span (Set.mem_range_self _)⟩
  have : Module.Finite B W := Module.Finite.span_of_finite B (Set.finite_range _)
  obtain ⟨t, ht, hsep⟩ := finite_dual B W
  have : Finite t := ht
  let s := insert 0 (Set.range (fun p : t × ι => p.1.val (v p.2)))
  -- On W we ask for control by coefficients in s.
  let Good (f : W →ₗ[A] K) :=
    ∀ l b, ∃ c ∈ s, ∃ φ ∈ P.maps, f (b • v l) = algebraMap A K (φ (b * c))
  have h0 : Good 0 := by
    obtain ⟨φ, hφ, _⟩ := P.sep one_ne_zero
    exact fun _ _ => ⟨0, Set.mem_insert .., φ, hφ, by simp⟩
  have hgood (y : W) (hy : y ≠ 0) : ∃ f, Good f ∧ f y ≠ 0 := by
    obtain ⟨d, hd, hy⟩ := hsep y hy
    obtain ⟨φ, hφ, hy⟩ := P.sep hy
    let e : B →ₗ[A] A := { φ with
      map_smul' := fun a b => by rw [Algebra.smul_def]; exact P.linear φ hφ a b }
    refine ⟨(Algebra.linearMap A K).comp (e.comp (d.restrictScalars A)), ?_,
      (map_ne_zero_iff _ hi).mpr hy⟩
    intro l b
    refine ⟨d (v l), Or.inr ⟨⟨⟨d, hd⟩, l⟩, rfl⟩, φ, hφ, ?_⟩
    change algebraMap A K (φ (d (b • v l))) = _
    rw [map_smul, smul_eq_mul]
  let Good' (ψ : F →+ K) :=
    ∀ l b, ∃ c ∈ s, ∃ φ ∈ P.maps,
      ψ (k b * x l) = algebraMap A K (φ (b * c))
  obtain ⟨P', hP'⟩ := probes_of_good Good' (by
    intro y hy
    obtain ⟨g, hg, hgy⟩ :=
      sep_extend (W.restrictScalars A) Good h0 hgood y hy
    refine ⟨g.extendScalarsOfIsLocalization (nonZeroDivisors A) K, fun l b => ?_, hgy⟩
    exact hg l b)
  exact ⟨P', s, (Set.finite_range _).insert _, hP'⟩

/-- Curry probes through a finite extension. The formula also describes their
control in terms of the original probes and a finite list of constants. -/
theorem curry_probes {K G F ι : Type} [Field K] [Field G] [Field F] [Algebra K G]
    [Fintype ι] (e : Module.Basis ι K G)
    (i : G →+* F) (P : Probes (i.comp (algebraMap K G))) :
    ∃ (d : ι → G) (P' : Probes i), ∀ ψ ∈ P'.maps, ∃ φ ∈ P.maps, ∀ x,
      ψ x = ∑ l, φ (i (e l) * x) • d l := by
  have := Module.Finite.of_basis e
  -- Choose any functional nonzero at 1; this induces a perfect pairing.
  obtain ⟨t, ht⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := G))
  let f : G →ₗ[K] Module.Dual K G := (LinearMap.mul K G).compr₂ t
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hx'
    have h : t (x*x⁻¹) = 0 := DFunLike.congr_fun hx x⁻¹
    rw [mul_inv_cancel₀ hx', ht] at h
    exact one_ne_zero h
  let u := f.linearEquivOfInjective hf Subspace.dual_finrank_eq.symm
  have hu (x y) : u x y = t (x*y) := rfl
  refine ⟨fun l => u.symm (e.coord l), ?_⟩
  let := i.toAlgebra
  apply probes_of_good
  intro x hx
  obtain ⟨φ, hφ, hx⟩ := P.sep hx
  let g (y : F) : Module.Dual K G :=
    { toFun := fun a => φ (i a * y)
      map_add' := by intros; rw [map_add, add_mul, map_add]
      map_smul' := by
        intro b a
        rw [Algebra.smul_def, map_mul i, mul_assoc]
        exact P.linear φ hφ b _ }
  let p (y : F) := u.symm (g y)
  have hp (y a) : u (p y) a = φ (i a * y) :=
    DFunLike.congr_fun (u.apply_symm_apply (g y)) a
  have hadd (y z : F) : p (y+z) = p y + p z := by
    apply u.injective
    ext a
    rw [hp, map_add, LinearMap.add_apply, hp, hp, mul_add, map_add]
  have hsmul (a : G) (y : F) : p (a • y) = a • p y := by
    apply u.injective
    ext b
    rw [hp, hu, smul_eq_mul, mul_comm a, mul_assoc, mul_comm a b, ← hu, hp, map_mul i, mul_assoc]
    rfl
  refine ⟨{ toFun := p, map_add' := hadd, map_smul' := hsmul }, ⟨φ, hφ, ?_⟩, ?_⟩
  · intro y
    have h := congrArg u.symm (e.sum_dual_apply_smul_coord (g y))
    simp only [map_sum, map_smul] at h
    exact h.symm
  · intro (he : p x = 0)
    have h := hp x 1
    rw [he, map_zero, LinearMap.zero_apply, map_one, one_mul] at h
    exact hx h.symm

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_ScalarProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar probes

We prove existence of bounded probes given a reduction with a suitable
transcendence basis (we only require that its lifts be algebraically
independent at each index).

Set A = k[T] for variables indexing that basis, K = k(T) a subfield of G,
B the internal polynomials of degree O(q), with A acting by q-powers.
First obtain probes with values in K by lifting our polynomial probes
for A → B. These are controlled on the B-span of a finite list of elements
of G spanning over K. We prove an expansion lemma: after clearing
denominators any internal box lies in that B-span, with controlled degrees.
Thus these probes send boxes to finite-dimensional k-vector spaces.

Finally pass from K to G by a finite-extension device.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
open Filter MvPolynomial


section Expansion

variable {k G σ ι : Type} [Field k] [Field G] [Algebra k G] [Fintype ι]

variable {ev : MvPolynomial σ k →ₐ[k] G} {e : ι → G}

theorem combos_mul {n m : ℕ} {p : MvPolynomial σ k} (hp : p.totalDegree ≤ n)
    {x : G} (hx : x ∈ combos ev e m) :
    ev p * x ∈ combos ev e (n+m) := by
  obtain ⟨b, hb, rfl⟩ := hx
  exact ⟨fun l => p * b l,
    fun l => (totalDegree_mul ..).trans (add_le_add hp (hb l)),
    by simp [Finset.mul_sum, mul_assoc]⟩

theorem mem_combos_of_pow (s : Set G) (he : 1 ∈ Set.range e)
    {d : G} {C : ℕ}
    (h : ∀ t ∈ s, ∀ l, d * (t * e l) ∈ combos ev e C)
    {n : ℕ} {x : G} (hx : x ∈ Submodule.span k s ^ n) :
    d ^ n * x ∈ combos ev e (C*n) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    rw [pow_zero, one_mul]
    suffices 1 ≤ combos ev e (C*0) from this hx
    rw [Submodule.one_le]
    obtain ⟨l, hl⟩ := he
    classical
    exact ⟨fun j => if j = l then 1 else 0,
      fun j => by dsimp; split <;> simp, by simp [apply_ite, hl]⟩
  | succ n ih =>
    rw [pow_succ] at hx
    rw [pow_succ, Nat.mul_succ]
    refine Submodule.mul_induction_on hx (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have hy' (l) : d * (y * e l) ∈ combos ev e C := by
        induction hy using Submodule.span_induction with
        | mem _ hy => exact h _ hy l
        | zero => simp
        | add _ _ _ _ hy hz =>
          rw [add_mul, mul_add]
          exact Submodule.add_mem _ hy hz
        | smul a _ _ hy =>
          rw [smul_mul_assoc, mul_smul_comm]
          exact Submodule.smul_mem _ _ hy
      obtain ⟨b, hb, hb'⟩ := ih hx
      rw [show d ^ n * d * (x * y) = (d ^ n * x) * (d * y) by ac_rfl, hb', Finset.sum_mul]
      apply Submodule.sum_mem
      intro l _
      rw [mul_assoc, mul_comm (e l), mul_assoc d]
      exact combos_mul (hb l) (hy' l)
    · rw [mul_add]
      exact Submodule.add_mem _ hx hy

end Expansion

/-- Clear denominators simultaneously in a spanning family. -/
theorem clear_denoms (A : Type) {K G ι J : Type} [CommRing A] [IsDomain A]
    [Field K] [Field G] [Algebra A K] [IsFractionRing A K] [Algebra K G]
    [Fintype ι] [Finite J] {e : ι → G}
    (he : Submodule.span K (Set.range e) = ⊤) (x : J → G) :
    ∃ d : K, d ≠ 0 ∧ ∃ b : J → ι → A, ∀ j,
      algebraMap K G d * x j =
        ∑ l, algebraMap K G (algebraMap A K (b j l)) * e l := by
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun K).mp
    (show x j ∈ Submodule.span K (Set.range e) by rw [he]; trivial)
  obtain ⟨d, hd⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) (Function.uncurry c)
  have hb (j l) : ∃ p, algebraMap A K p = algebraMap A K d * c j l := by
    rw [← Algebra.smul_def]
    exact hd (j, l)
  choose b hb using hb
  refine ⟨algebraMap A K d, (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
    (nonZeroDivisors.ne_zero d.property), b, fun j => ?_⟩
  rw [← hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Algebra.smul_def, hb, map_mul, mul_assoc]

variable {k G : Type} [Field k] [Field G] [Algebra k G]
  {U : UltraDatum k} {E : ExtensionDatum U G}
variable {σ : Type}

local notation "A" => MvPolynomial σ k

variable {K : Type} [Field K] [Algebra (MvPolynomial σ k) K] [Algebra K G]
  {ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] E.G' i}

theorem Rep.evU_apply (ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] E.G' i)
    {p : InternalPolynomial σ U.u U.k'} {ps} (h : Rep p ps) :
    Rep (evU ev p) (fun i => ev i (ps i)) :=
  h.map _

theorem Compatible.twist_poly (hev : Compatible K ev) (m : ℕ) (p : A) :
    twist E.incl m (algebraMap K G (algebraMap A K p)) =
      evU ev (polyMap σ (twist U.incl m) (q U m) p).val := by
  have hp := Rep.rep (standard σ U.incl p)
  have h := hp.evU_apply ev
  rw [← hev] at h
  rw [(h.twisted m).eq_iff ((hp.polyMap_twist m).evU_apply ev)]
  simp

variable [IsFractionRing (MvPolynomial σ k) K] {ι : Type} [Fintype ι] {e : ι → G}

/-- Clear denominators and transfer to almost all indices. -/
theorem transfer {J : Type} [Finite J]
    (hev : Compatible K ev) (he : Submodule.span K (Set.range e) = ⊤)
    (x : J → G) (xs : ∀ i, J → E.G' i)
    (hx : ∀ j, Rep (E.incl (x j)) (fun i => xs i j)) :
    ∃ d : K, d ≠ 0 ∧ ∃ C : ℕ, ∀ᶠ i in U.u, ∀ j,
      E.red i (algebraMap K G d) * xs i j ∈ combos (ev i) (E.red i ∘ e) C := by
  obtain ⟨d, hd, b, hb⟩ := clear_denoms A he x
  let bs (j : J) (l : ι) := (standard σ U.incl (b j l)).rep
  choose c hc using fun j l => standard_deg U.incl (b j l)
  cases nonempty_fintype J
  let C := Finset.univ.sup (Function.uncurry c)
  refine ⟨d, hd, C, eventually_all.mpr fun j => ?_⟩
  have h := congrArg E.incl (hb j)
  unfold Compatible at hev
  simp only [map_mul, map_sum, hev] at h
  have hsum := Rep.sum Finset.univ fun l _ =>
    ((Rep.rep (standard σ U.incl (b j l))).evU_apply ev).mul (rep_red E (e l))
  rw [((rep_red E _).mul (hx j)).eq_iff hsum] at h
  filter_upwards [h, eventually_all.mpr (hc j)] with i hi hc
  exact ⟨fun l => bs j l i,
    fun l => (hc l).trans (Finset.le_sup (f := Function.uncurry c) (Finset.mem_univ (j, l))), hi⟩

variable (m : ℕ)
local notation "Q" => q U m
local notation "B" => bd σ U.u U.k' Q
local notation "jK" => RingHom.comp (twist E.incl m) (algebraMap K G)

/-- Expansion lemma for boxes. -/
theorem expansion (hev : Compatible K ev)
    (he : Submodule.span K (Set.range e) = ⊤) (he1 : 1 ∈ Set.range e)
    (s : Finset G) (n : ℕ) :
    ∃ d : K, d ≠ 0 ∧ ∃ C : ℕ, ∀ x, InBox E m s n x →
      ∃ b : ι → B, (∀ l, DegLe Q (b l).val C) ∧
        jK d * x = ∑ l, evU ev (b l).val * E.incl (e l) := by
  classical
  let s' := insert 1 s
  obtain ⟨d, hd, C, h⟩ := transfer hev he
    (fun p : s' × ι => (p.1 : G) * e p.2)
    (fun i p => E.red i p.1 * E.red i (e p.2))
    (fun p => by
      rw [map_mul]
      exact (rep_red E _).mul (rep_red E _))
  refine ⟨d ^ n, pow_ne_zero _ hd, C*n, fun x hx => ?_⟩
  have h1 : ∀ᶠ i in U.u, E.red i 1 = 1 := ((rep_red E 1).eq_iff Rep.one).mp (map_one _)
  have hmem : ∀ᶠ i in U.u,
      (E.red i (algebraMap K G d) ^ Q i) ^ n * x.rep i ∈
        combos (ev i) (E.red i ∘ e) (C*n*Q i) := by
    filter_upwards [hx, h, h1] with i hx hi h1
    rw [← pow_mul, mul_comm (Q i), mul_assoc]
    unfold ExtensionDatum.box at hx
    refine mem_combos_of_pow _ ?_ ?_ hx
    · obtain ⟨l, hl⟩ := he1
      exact ⟨l, by simp [hl, h1]⟩
    · rintro _ (rfl|⟨g, hg, rfl⟩) l
      · simpa [h1] using hi (⟨1, Finset.mem_insert_self ..⟩, l)
      · exact hi (⟨g, Finset.mem_insert_of_mem hg⟩, l)
  change ∀ᶠ i in U.u, ∃ b : ι → MvPolynomial σ (U.k' i), _ at hmem
  obtain ⟨bs, hbs⟩ := Filter.skolem.mp hmem
  have hb (l) : DegLe Q (u := U.u) (Ultrafield.mk (fun i => bs i l)) (C*n) :=
    (Rep.mk _).degLe.mpr (hbs.mono fun i hi => hi.1 l)
  refine ⟨fun l => ⟨_, _, hb l⟩, hb, ?_⟩
  rw [map_pow, RingHom.comp_apply]
  have hsum := Rep.sum Finset.univ fun l _ =>
    ((Rep.mk (fun i => bs i l)).evU_apply ev).mul (rep_red E (e l))
  exact (((((rep_red E _).twisted m).pow n).mul (Rep.rep x)).eq_iff hsum).mpr
    (hbs.mono fun i hi => hi.2)

variable [Algebra k K] [IsScalarTower k (MvPolynomial σ k) K]
variable [Fintype σ]

theorem bounded_probes_K (hev : Compatible K ev)
    (hinj : ∀ i, Function.Injective (ev i))
    (he : Submodule.span K (Set.range e) = ⊤) (he1 : 1 ∈ Set.range e) :
    ∃ P : Probes jK, ∀ s n, ∃ V : Submodule k K, V.FG ∧
      ∀ φ ∈ P.maps, ∀ x, InBox E m s n x → φ x ∈ V := by
  -- Start with probes for A → B.
  obtain ⟨P₀⟩ := probes_field _ _ (twist U.incl m)
  -- Lift to K → F.
  let j := (evU ev).comp (B).subtype
  have hj : Function.Injective j := by
    have : Function.Injective (evU ev) :=
      ultra_map_injective (g := fun i => (ev i).toRingHom) hinj
    exact fun _ _ h => Subtype.ext (this h)
  obtain ⟨P, S, hS, hP⟩ := lift_probes (P₀.poly σ (q_pos U m)) jK j hj
    (hev.twist_poly m) (E.incl ∘ e)
  have : Finite S := hS
  obtain ⟨r, hr⟩ : ∃ r, ∀ b ∈ S, DegLe Q b.val r := by
    cases nonempty_fintype S
    choose r hr using fun b : S => (show ∃ r, DegLe Q b.val.val r from b.val.property)
    exact ⟨Finset.univ.sup r, fun b hb =>
      (hr ⟨b, hb⟩).mono (Finset.le_sup (Finset.mem_univ _))⟩
  refine ⟨P, fun s n => ?_⟩
  obtain ⟨d, hd, c, h⟩ := expansion m hev he he1 s n
  -- Denominator d; numerator degree c + r.
  let V := (restrictTotalDegree σ k (c+r)).map (IsScalarTower.toAlgHom k A K).toLinearMap
  have hfg : V.FG := Submodule.FG.map _ (Module.Finite.iff_fg.mp inferInstance)
  refine ⟨V.map (LinearMap.mulLeft k d⁻¹), hfg.map _, fun φ hφ x hx => ?_⟩
  refine ⟨d * φ x, ?_, inv_mul_cancel_left₀ hd _⟩
  obtain ⟨b, hb, hbx⟩ := h x hx
  rw [← P.linear φ hφ, hbx, map_sum]
  apply V.sum_mem
  intro l _
  obtain ⟨b', hb', ψ, hψ, hψb⟩ := hP φ hφ l (b l)
  refine ⟨ψ (b l * b'), ?_, hψb.symm⟩
  apply (mem_restrictTotalDegree ..).mpr
  exact Probes.poly_deg hψ ((hb l).mul (hr _ hb'))

variable [IsScalarTower k K G] [Module.Finite K G]

theorem has_probes (hev : Compatible K ev)
    (hinj : ∀ i, Function.Injective (ev i)) : HasProbes E := by
  classical
  intro m
  let b := Module.finBasis K G
  let e : Option _ → G := fun i => Option.elim i 1 b
  have he : Submodule.span K (Set.range e) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  obtain ⟨P, hP⟩ := bounded_probes_K m hev hinj he ⟨none, rfl⟩
  obtain ⟨d, P', hP'⟩ := curry_probes b (twist E.incl m) P
  refine ⟨P', fun s n => ?_⟩
  obtain ⟨V, hfg, h⟩ := hP (s ∪ Finset.univ.image b) (1+n)
  let W (l) := V.map ((LinearMap.toSpanSingleton K G (d l)).restrictScalars k)
  refine ⟨⨆ l, W l, Submodule.fg_iSup _ (fun _ => hfg.map _), fun ψ hψ x hx => ?_⟩
  obtain ⟨φ, hφ, hψ⟩ := hP' ψ hψ
  rw [hψ]
  apply Submodule.sum_mem
  intro l _
  apply le_iSup W l
  exact ⟨_, h φ hφ _ (hx.twist_mul Finset.subset_union_left (by simp)), rfl⟩

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_IndependentReductions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Construction of independent reductions; proof of the reduction principle

Includes a code adaptation (ultraproduct algebraically closed) from
`Transcendence.Deep.Primitive.UltraPair`.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
namespace Growth

open Filter MvPolynomial

section Ultra

variable {I : Type} (u : Ultrafilter I) {F : I → Type} [∀ i, Field (F i)]

-- Code adapted from Transcendence/Deep/Primitive/UltraPair.lean
-- (`FieldProduct` instance); avoids large imports.
theorem ultra_closed [∀ i, IsAlgClosed (F i)] : IsAlgClosed (Ultrafield u F) := by
  apply IsAlgClosed.of_exists_root
  intro p hp h
  let m := Ultrafield.mk (u := u) (F := F)
  have hl : p ∈ Polynomial.lifts m :=
    (Polynomial.lifts_iff_coeff_lifts p).mpr fun _ => Ultrafield.mk_surjective _
  obtain ⟨q, rfl, _, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
  choose x hx using fun i => IsAlgClosed.exists_root (q.map (Pi.evalRingHom F i))
    (by rw [hq.degree_map, ← hq.degree_map m]; exact h.degree_pos.ne')
  have h0 : q.eval x = 0 := by
    funext i
    exact (Polynomial.eval_map_apply (Pi.evalRingHom F i) x).symm.trans (hx i)
  exact ⟨m x, by rw [Polynomial.eval_map_apply, h0, map_zero]⟩

theorem ultra_charZero (p : I → ℕ) [∀ i, CharP (F i) (p i)] (h : Tendsto p u atTop) :
    CharZero (Ultrafield u F) where
  cast_injective m n e := by
    have : Ultrafield.mk (u := u) (F := F) m = Ultrafield.mk n := by
      rw [map_natCast, map_natCast, e]
    obtain ⟨i, he, hm, hn⟩ := ((Ultrafield.mk_eq_mk.mp this).and
      ((h.eventually (eventually_gt_atTop m)).and (h.eventually (eventually_gt_atTop n)))).exists
    exact CharP.natCast_injOn_Iio (F i) (p i) hm hn (by simpa only [Pi.natCast_apply] using he)

end Ultra

theorem rat_datum : Nonempty (UltraDatum ℚ) := by
  choose p hp hpr using Nat.exists_infinite_primes
  have prime (i) : Fact (p i).Prime := ⟨hpr i⟩
  let u := Ultrafilter.of (atTop (α := ℕ))
  have large : Tendsto p u atTop :=
    (tendsto_atTop_mono hp tendsto_id).mono_left (Ultrafilter.of_le _)
  let F (i) := AlgebraicClosure (ZMod (p i))
  have hchar (i) : CharP (F i) (p i) := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod (p i)) (F i)) _ (hpr i).ne_zero
  have := ultra_charZero (F := F) u p large
  exact ⟨{
    I := ℕ
    u := u
    p := p
    prime := prime
    large := large
    k' := F
    incl := Rat.castHom _
  }⟩

variable {k G : Type} [Field k] [Field G] [Algebra k G]
variable (U : UltraDatum k) {σ : Type}

local notation "Uk" => Ultrafield U.u U.k'

section InternalVars
variable {F : U.I → Type} [∀ i, Field (F i)] [∀ i, Algebra (U.k' i) (F i)]
variable (ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] F i)

theorem comp_standard {R : Type} [CommRing R] (e : R →+* Uk) :
    (Ultrafield.map (fun i => (ev i).toRingHom)).comp (standard σ e) =
      eval₂Hom ((base U F).comp e) (vars U ev) := by
  have : (fun i => (ev i).toRingHom.comp C) = (fun i => algebraMap (U.k' i) (F i)) := by
    funext i
    ext x
    exact (ev i).commutes x
  rw [standard_comp, this]
  rfl

theorem vars_ai (hinj : ∀ i, Function.Injective (ev i)) :
    letI := (base U F).toAlgebra
    AlgebraicIndependent Uk (vars U ev) := by
  let := (base U F).toAlgebra
  change Function.Injective (eval₂Hom ((base U F).comp (RingHom.id Uk)) (vars U ev))
  rw [← comp_standard]
  exact (ultra_map_injective (g := fun i => (ev i).toRingHom) hinj).comp
    (standard_injective (RingHom.injective _))

end InternalVars

theorem big (k σ : Type) [Field k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F), IsAlgClosed F ∧
      ∃ ev : MvPolynomial σ k →ₐ[k] F, Function.Injective ev := by
  let K := FractionRing (MvPolynomial σ k)
  let F := AlgebraicClosure K
  let i := IsScalarTower.toAlgHom k (MvPolynomial σ k) K
  let j := IsScalarTower.toAlgHom k K F
  exact ⟨F, inferInstance, inferInstance, inferInstance, j.comp i,
    j.injective.comp (IsFractionRing.injective _ K)⟩

theorem extension {t : σ → G} (ht : IsTranscendenceBasis k t) :
    ∃ E : ExtensionDatum U G, Realizes U E t := by
  choose F fld alg closed hb using fun i => big (U.k' i) σ
  choose ev hinj using hb
  have char (i) : CharP (F i) (U.p i) :=
    CharP.of_ringHom_of_ne_zero (algebraMap (U.k' i) (F i)) _ (U.prime i).out.ne_zero
  let := U.incl.toAlgebra
  let := (base U F).toAlgebra
  let := ((base U F).comp U.incl).toAlgebra
  have : IsScalarTower k Uk (Ultrafield U.u F) := IsScalarTower.of_algebraMap_eq' rfl
  have hai : AlgebraicIndependent k (vars U ev) :=
    AlgebraicIndependent.restrictScalars (algebraMap k Uk).injective (vars_ai U ev hinj)
  have := ultra_closed (F := F) U.u
  obtain ⟨f, hf⟩ := OAI.NumberTheory.Transcendence.Fields.exists_algHom_tb ht hai
  exact ⟨{
      G' := F
      incl := f.toRingHom
      commutes := f.commutes
    }, ev, hinj, funext hf⟩

theorem datum (k : Type) [Field k] [CharZero k] : Nonempty (UltraDatum k) := by
  let := (Rat.castHom k).toAlgebra
  obtain ⟨U⟩ := rat_datum
  obtain ⟨_, ht⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨E, _⟩ := extension U ht
  exact ⟨{
    I := U.I
    u := U.u
    p := U.p
    prime := U.prime
    large := U.large
    k' := E.G'
    incl := E.incl
  }⟩

open IntermediateField in
theorem tb_indep [IsAlgClosed k]
    {L D : Type} [Field L] [Field D] [CharZero D]
    [Algebra k L] [Algebra k D] [Algebra L D] [IsScalarTower k L D]
    (f : G →ₐ[k] D) {t : σ → G} (ht : IsTranscendenceBasis k t)
    (hai : AlgebraicIndependent L (f ∘ t))
    {ι : Type} {x : ι → G} (hx : LinearIndependent k x) :
    LinearIndependent L (f ∘ x) := by
  let g := IsScalarTower.toAlgHom k L D
  have hai' : AlgebraicIndependent g.fieldRange (f ∘ t) := by
    let := g.equivFieldRange.symm.toRingEquiv.toRingHom.toAlgebra
    have : IsScalarTower g.fieldRange L D := IsScalarTower.of_algebraMap_eq fun y =>
      (congrArg Subtype.val (g.equivFieldRange.apply_symm_apply y)).symm
    exact hai.restrictScalars (algebraMap g.fieldRange L).injective
  have had : f.fieldRange.AlgebraicDisjoint g.fieldRange := by
    apply AlgebraicDisjoint.of_ai hai'
    rw [Set.range_comp, ← adjoin_map]
    rintro _ ⟨y, rfl⟩
    exact map_acl_le f (adjoin k (Set.range t)) ⟨y, mem_acl.mpr (ht.isAlgebraic_field.1 y), rfl⟩
  have hld : f.fieldRange.LinearDisjoint L := (linearDisjoint_iff _ _).mpr
    (linearDisjoint_iff'.mp had.linearDisjoint)
  have hx' : LinearIndependent k (f.equivFieldRange ∘ x) :=
    hx.map' f.equivFieldRange.toLinearMap (LinearMap.ker_eq_bot.mpr f.equivFieldRange.injective)
  have h := hld.linearIndependent_left hx'
  exact h

variable {U} {E : ExtensionDatum U G} {t : σ → G}

theorem independent [IsAlgClosed k] (ht : IsTranscendenceBasis k t) (h : Realizes U E t) :
    E.Independent := by
  obtain ⟨ev, hinj, hev⟩ := h
  let := U.incl.toAlgebra
  let := (base U E.G').toAlgebra
  let := ((base U E.G').comp U.incl).toAlgebra
  have : IsScalarTower k Uk (Ultrafield U.u E.G') := IsScalarTower.of_algebraMap_eq' rfl
  have := ultra_charZero (F := E.G') U.u U.p U.large
  let f : G →ₐ[k] Ultrafield U.u E.G' := { E.incl with commutes' := E.commutes }
  have hai : AlgebraicIndependent Uk (E.incl ∘ t) := hev.symm ▸ vars_ai U ev hinj
  intro ι x hx
  exact tb_indep f ht hai hx

theorem incl_eval
    {ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] (E.G' i)}
    (hev : E.incl ∘ t = vars U ev) (p : MvPolynomial σ k) :
    E.incl (aeval t p) = evU ev (standard σ U.incl p) := by
  let := ((base U E.G').comp U.incl).toAlgebra
  let f : G →ₐ[k] Ultrafield U.u E.G' := { E.incl with commutes' := E.commutes }
  change (f.comp (aeval t)) p =
    ((Ultrafield.map (fun i => (ev i).toRingHom)).comp (standard σ U.incl)) p
  rw [comp_aeval, comp_standard, ← hev]
  rfl

theorem probes [CharZero k] [Algebra.EssFiniteType k G]
    (ht : IsTranscendenceBasis k t) (h : Realizes U E t) :
    HasProbes E := by
  have := charZero_of_injective_algebraMap (algebraMap k G).injective
  have := Module.Finite.finite_basis (OAI.NumberTheory.Transcendence.Fields.kaehlerBasis ht)
  cases nonempty_fintype σ

  let K := IntermediateField.adjoin k (Set.range t)
  have := Algebra.EssFiniteType.of_comp k K G
  have := ht.isAlgebraic_field
  have : Module.Finite K G := Algebra.finite_of_essFiniteType_of_isAlgebraic

  let A := MvPolynomial σ k
  let e : FractionRing A ≃ₐ[k] K := ht.1.aevalEquivField
  let j := e.toAlgHom.comp (IsScalarTower.toAlgHom k A (FractionRing A))
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k A K :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let e' : FractionRing A ≃ₐ[A] K := { e with commutes' := fun _ => rfl }
  have := IsFractionRing.of_algEquiv e'
  have hm (p : A) : algebraMap K G (algebraMap A K p) = aeval t p :=
    ht.1.aevalEquivField_algebraMap_apply_coe p

  obtain ⟨ev, hinj, hev⟩ := h
  have hc : Compatible K ev := fun p =>
    (congrArg E.incl (hm p)).trans (incl_eval hev p)
  exact has_probes hc hinj

end Growth

theorem reductionPrinciple : ReductionPrinciple := by
  intro k _ _ _
  obtain ⟨U⟩ := Growth.datum k
  refine ⟨U, ?_⟩
  intro G _ _ _
  obtain ⟨_, ht⟩ := exists_isTranscendenceBasis k G
  obtain ⟨E, h⟩ := Growth.extension U ht
  exact ⟨E, Growth.independent ht h, Growth.extraction (Growth.probes ht h)⟩

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittDifferential
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero' _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two Witt lemmas for A and DenseOpen

* Witt vectors of a subring, as a subring.
* For polynomial evaluation, the new slot at positive index j contributes
  via the differential with a Frobenius twist; the residual is what one
  gets by setting slots from j on to zero in the inputs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}

/-! ## New slot acts by differential -/

section
variable [CharP R p]

private theorem slot_mul_starts {j : Fin s} (x y : W p s R) (hx : x.Starts j.val) :
    (x*y).slot j = W.base y ^ (p ^ j.val) * x.slot j := by
  have hy : W.Starts 1 (y - W.teich (W.base y)) := W.starts_one_iff.mpr (by simp)
  have hs := hx.mul hy
  rw [← W.slot_teich_mul,
    show x*y = W.teich (W.base y) * x + x*(y-W.teich (W.base y)) by ring,
    W.slot_add_of_starts _ _ (hs.mono (Nat.le_succ _)), hs _ (Nat.lt_succ_self _), add_zero]

private theorem symbol_aux [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x y : σ → W p s R) (h : ∀ i, (x i - y i).Starts j.val) (f : MvPolynomial σ A) :
    (eval₂Hom φ x f - eval₂Hom φ y f).Starts j.val ∧
      (eval₂Hom φ x f - eval₂Hom φ y f).slot j =
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) *
        (x i - y i).slot j := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [W.Starts.zero]
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [W.slot_add_of_starts _ _ hg.1, hf.2, hg.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    have hxy : W.base (x k) = W.base (y k) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact h k 0 hj)
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      show eval₂Hom φ x f * x k - eval₂Hom φ y f * y k =
        (eval₂Hom φ x f - eval₂Hom φ y f) * y k + (x k-y k) * eval₂Hom φ x f by ring]
    refine ⟨(hf.1.mul_right _).add ((h k).mul_right _), ?_⟩
    rw [W.slot_add_of_starts _ _ ((h k).mul_right _), slot_mul_starts _ _ hf.1,
      slot_mul_starts _ _ (h k), hf.2, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]

    congr 1
    · rw [← hxy]
      exact Finset.sum_congr rfl fun _ _ => by rw [← iterateFrobenius_def]; ring
    · rw [Finset.sum_eq_single k]
      · simp [iterateFrobenius_def]
      · intro i _ ne; simp [Ne.symm ne]
      · simp

theorem symbol_cut [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x : σ → W p s R) (f : MvPolynomial σ A) :
    (eval₂Hom φ (fun i => cut j (x i)) f).slot j =
    (eval₂Hom φ x f).slot j -
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j := by
  have hsplit (i : σ) : x i - cut j (x i) =
      W.mk (fun k => if k.val < j.val then 0 else (x i).slot k) := by
    rw [sub_eq_iff_eq_add]
    ext k
    rw [W.slot_add_of_disjoint]
    · by_cases h : k < j <;> simp [cut, h]
    · intro l
      by_cases h : l < j <;> simp [cut, h]
  have hs := symbol_aux φ j hj x (fun i => cut j (x i)) (fun i => by
    rw [hsplit]
    exact fun k hk => ite_eq_left hk) f
  rw [eq_sub_iff_add_eq]
  calc
    _ = (eval₂Hom φ (fun i => cut j (x i)) f).slot j +
        (eval₂Hom φ x f - eval₂Hom φ (fun i => cut j (x i)) f).slot j := by
      simp only [hs.2, hsplit, lt_self_iff_false, ↓reduceIte]
    _ = _ := by rw [← W.slot_add_of_starts _ _ hs.1, add_sub_cancel]

end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_JetPullback
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Pullback and symbol (interface)

Given a list of charts of a source field, we ask for Witt lifts and a
symbol extraction property. These are meant to have freely prescribed
jets of the log coordinates, though we don't need the prescription in
the interface. All the special-characteristic assertions use the
given reduction (`ExtensionDatum`); no whole variety in positive
characteristic is needed.

See [L] §2 (lemma "Witt filtration"), §5 (yielding equation
"spread-symbol"). Here instead of bundles, log bases are specified,
and twisting is encoded by explicit bounds on coefficients. Regularity
statements meant to hold on spreading out become complexity bounds in
terms of fixed chart generators, compatible with `GoodExtraction`.

Our lift, on each chart, takes the field and produces a sequence
of Witt vectors, using polynomial coefficients in velocity variables
(Y, one copy of the chart indices for each positive Witt slot).
"Witness" allows extraction of tensors from a polynomial in lifts of
field elements, provided this evaluation has the desired nonvanishing
and bounds. The charts to be used, the functions to be substituted
in this polynomial, and the twist factors can all depend on the source.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets

open Filter MvPolynomial OAI.NumberTheory.ABC.Witt
open KaehlerDifferential Module

variable {k : Type} [Field k] {U : UltraDatum k}
variable {G : Type} [Field G] [Algebra k G]

variable {J B : Type} {s : ℕ} {E : ExtensionDatum U G}

lemma strictMono_energy (p : ℕ) [Fact p.Prime] :
    StrictMono (fun n : ℕ => (n : ℝ) * (p : ℝ)^n) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  exact fun _ _ h => mul_lt_mul (by exact_mod_cast h) (pow_le_pow_right₀ hp.le h.le)
    (pow_pos (zero_lt_one.trans hp) _) (by positivity)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_FreeLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free Witt lift on each chart

We construct the scalar lift and free Witt lifts, with uniqueness for the latter.
These lifts go directly into ultraproducts of rings; their local growth
properties (slot **energy** bound; coefficient-cost bound) are checked by
lifting through suitable **subrings**.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
open Filter hiding mk
open MvPolynomial OAI.NumberTheory.ABC.Witt
open Ultrafield (mk mk_rep mk_eq_mk)
variable {k G : Type} [Field k] [Field G] [Algebra k G] {U : UltraDatum k}
variable {J : Type} {s : ℕ} {E : ExtensionDatum U G}

/-! ## Elementary ultraproduct helpers -/

theorem red_ne (E : ExtensionDatum U G) {g : G} (h : g ≠ 0) :
    ∀ᶠ i in U.u, E.red i g ≠ 0 := by
  rwa [← Ultrafield.mk_ne_zero, E.mk_red, map_ne_zero]

/-! ## Scalar lift -/

theorem scalar_lift (k : Type) [Field k] [CharZero k] (U : UltraDatum k) (s : ℕ) [NeZero s] :
    ∃ f : k →+* WittUltraproduct U s U.k', IsLift f := by
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  let : Algebra ℚ k := (Rat.castHom k).toAlgebra
  have := OAI.NumberTheory.Transcendence.formallySmooth_charZero ℚ k
  have : Algebra.FormallySmooth ℤ k := .comp ℤ ℚ k
  let q := RingHom.toIntAlgHom (drop (s := s) (R := U.k'))
  have hq : Function.Surjective q := fun x => by
    refine ⟨mk fun i => W.teich (x.rep i), ?_⟩
    change drop _ = _
    rw [drop, Ultrafield.map_mk, Ultrafield.mk_eq_iff]
    exact .of_forall fun _ => W.base_teich _
  let f := U.incl.toIntAlgHom
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective f q hq drop_nil).toRingHom,
    Algebra.FormallySmooth.liftOfSurjective_apply f q hq drop_nil⟩

/-! ## Formal lifting tools -/

lemma frame_field (c : Chart k G J) : Frame k c.x := by
  let f : MvPolynomial J k →ₐ[k] c.R := aeval (xR c)
  let g : MvPolynomial J k →ₐ[k] G := aeval c.x
  let := f.toRingHom.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial J k) c.R := c.etale
  let := g.toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial J k) c.R G :=
    .of_algebraMap_eq' <| by
      have e : g = c.R.val.comp f := by ext; simp [g, f, xR]
      exact congrArg AlgHom.toRingHom e
  have := c.frac
  have : Algebra.FormallyEtale c.R G := .of_isLocalization (nonZeroDivisors _)
  exact Algebra.FormallyEtale.comp (MvPolynomial J k) c.R G

/-! ## Free lifts -/

variable [NeZero s]

theorem free_exists (E : ExtensionDatum U G)
    {ι : k →+* WittUltraproduct U s U.k'} (hι : IsLift ι) (c : Chart k G J) :
    Nonempty (Free E ι c) := by
  have hc (a : k) : incl (algebraMap k G a) = drop (constIncl (ι a) : V E J s) := by
    rw [incl, RingHom.comp_apply, E.commutes, ← hι]
    obtain ⟨w, hw⟩ := Ultrafield.mk_surjective (ι a)
    rw [← hw, constIncl, drop]
    simp only [Ultrafield.map_mk]
    exact mk_eq_mk.mpr (.of_forall fun _ => by rw [W.base_map]; rfl)
  have hx (j : J) : incl (c.x j) = drop (bt (c.x j) * mk (wind E s j)) := by
    have : drop (mk (wind E s j)) = 1 := by
      rw [drop, Ultrafield.map_mk, ← mk_onee, mk_eq_mk]
      exact .of_forall fun _ => by simp [W.base_apply, slot_wind]
    rw [map_mul, drop_bt, this, mul_one]
  obtain ⟨f, hf, hf', hf''⟩ := frame_lift (frame_field c) drop drop_nil incl
    (fun g => ⟨bt g, drop_bt g⟩) (constIncl.comp ι) _ hc hx
  exact ⟨⟨f, hf, hf', hf''⟩⟩

variable {ι : k →+* WittUltraproduct U s U.k'} {c : Chart k G J}

namespace Free
variable (F : Free E ι c)

lemma bt_normalized (g : G) (h : g ≠ 0) :
    bt g * F.normalized g = F.lift g := by
  change bt g * (bt _ * F.lift _) = _
  rw [← mul_assoc, ← bt_mul, mul_inv_cancel₀ h, bt_one, one_mul]

lemma base_normalized {g : G} (hg : g ≠ 0) :
    ∀ᶠ i in U.u, W.base ((F.normalized g).rep i) = 1 := by
  filter_upwards [F.rep_normalized g, red_ne E hg, F.base g] with i hi hi' hi''
  rw [hi, map_mul, W.base_teich, hi'', ← map_mul, inv_mul_cancel₀ hi', map_one]

end Free

/-! ## Energy -/

omit [NeZero s] in
private lemma bt_energy (g : G) : (bt g : V E J s) ∈ energyRing := by
  refine ⟨_, fun i => ?_, show mk _ = bt g from rfl⟩
  change WEnergy _ (W.teich (C _))
  rw [← W.map_teich]
  exact WEnergy.map_C

private lemma lift_energy (F : Free E ι c) (g : G) :
    F.lift g ∈ energyRing := by
  refine frame_mem (frame_field c) drop drop_nil energyRing F.lift
    (fun a => ⟨bt a, bt_energy a, (drop_bt a).trans (F.reduction a).symm⟩) ?_ ?_ g
  · intro a
    refine ⟨_, fun i => ?_, (ev_eq_mk.mpr (F.comm a)).symm⟩
    let w := W.map (algebraMap (U.k' i) (E.G' i)) ((ι a).rep i)
    change WEnergy _ (W.map C w)
    exact WEnergy.map_C
  · intro j
    rw [F.coord]
    refine mul_mem (bt_energy _) ⟨_, fun i l => ?_, rfl⟩
    rw [slot_wind]
    split
    · exact Deg.X le_rfl
    · exact Deg.one (by positivity)

omit [NeZero s] in
private lemma get_energy {w : V E J s} (hw : w ∈ energyRing) :
    ∀ᶠ i in U.u, WEnergy (Ewt (U.p i)) (w.rep i) := by
  obtain ⟨w', h, rfl⟩ := hw
  filter_upwards [Ultrafield.eventually_rep_mk U.u w'] with i hi
  rw [hi]; exact h i

lemma Free.energy_lift (F : Free E ι c) (g : G) :
    ∀ᶠ i in U.u, WEnergy (Ewt (U.p i)) ((F.lift g).rep i) :=
  get_energy (lift_energy F g)

lemma Free.energy_normalized (F : Free E ι c) (g : G) :
    ∀ᶠ i in U.u, WEnergy (Ewt (U.p i)) ((F.normalized g).rep i) :=
  get_energy (energyRing.mul_mem (bt_energy (g⁻¹)) (lift_energy F g))

/-! ## Growth -/

lemma liftsOfFree_lift {B : Type} [Fintype J] {chart : B → Chart k G J}
    (F : ∀ b, Free E ι (chart b)) (b : B) :
    (liftsOfFree F).lift b = (F b).lift := by unfold liftsOfFree; rfl

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_CoordinateChange
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Change of coordinates and the Frobenius twists

We give the transition rule between the different chart lifts and calculate
its same-slot linear terms, the terms relevant for the symbol.

The latter calculation works as follows (in a single chart). Take the
linear coefficient for a slot-l variable. Below slot l it vanishes
by energy, so in additions and multiplications at slot l it is only
the differential term (see `WittDifferential`) that matters. Thus on the
field we get a derivation (valued in the ultraproduct, module action
with a Frobenius twist). We can identify it since we are in coordinates.

This is an elementary analogue of the transition and energy statements in
[L, Witt filtration lemma]; in particular, although we use ultraproducts,
the transition for a polynomial in the lifts (of any internal degree) requires
agreement only on a fixed finite number of inputs.
-/


noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
open Filter hiding mk
open MvPolynomial OAI.NumberTheory.ABC.Witt
open Ultrafield (mk mk_rep mk_eq_mk)
variable {k G : Type} [Field k] [Field G] [Algebra k G] {U : UltraDatum k}
variable {J : Type} {s : ℕ} {E : ExtensionDatum U G}
variable {ι : k →+* WittUltraproduct U s U.k'} {c : Chart k G J}


section
variable [NeZero s]

private lemma coord_rep (F : Free E ι c) (j : J) :
    ∀ᶠ i in U.u, (F.lift (c.x j)).rep i =
      W.teich (C (E.red i (c.x j))) * wind E s j i := by
  rw [← ev_eq_mk, F.coord, bt, mk_mule]

omit [NeZero s] in
private lemma fixes_scalar {i : U.I} (m : Vel E J s i →ₐ[E.G' i] Vel E J s i)
    (w : W (U.p i) s (U.k' i)) :
    W.map m (W.map (algebraMap (U.k' i) _) w) = W.map (algebraMap (U.k' i) _) w := by
  ext j : 1
  exact m.commutes (algebraMap _ _ _)

end

/-! ## Transition maps -/

namespace Free
variable [NeZero s] {b : Chart k G J} (F : Free E ι b)

theorem transition (F' : Free E ι c) (g : G) :
    ∀ᶠ i in U.u,
      W.map (aeval (R := E.G' i) (F.sub c i)) ((F'.lift g).rep i) = (F.lift g).rep i := by
  let m i : Vel E J s i →ₐ[E.G' i] Vel E J s i := aeval (F.sub c i)
  suffices (Ultrafield.map fun i => W.map (m i)).comp F'.lift = F.lift by
    rw [← Ultrafield.mk_eq_iff, map_rep]; exact RingHom.congr_fun this g
  apply frame_ext (frame_field c) drop drop_nil
  · intro z
    rw [RingHom.comp_apply, ← map_rep _ (F'.lift _), drop, Ultrafield.map_mk, ← map_rep, mk_eq_mk]
    filter_upwards [F'.base z, F.base z] with i h h'
    rw [W.base_map, h, h']
    exact (m i).commutes _
  · intro a
    rw [RingHom.comp_apply, ← map_rep, Ultrafield.mk_eq_iff]
    filter_upwards [F'.comm a, F.comm a] with i h h'
    rw [h, h', fixes_scalar]
  · intro j
    rw [RingHom.comp_apply, ← map_rep, Ultrafield.mk_eq_iff]
    have h : ∀ᶠ i in U.u, (F.lift (c.x j)).rep i =
        W.teich (C (E.red i (c.x j))) * (F.normalized (c.x j)).rep i := by
      rw [← ev_eq_mk, mk_mule, mk_rep]
      exact (F.bt_normalized _ (c.x_ne j)).symm
    filter_upwards [coord_rep F' j, F.base_normalized (c.x_ne j), h] with i hx hb he
    rw [hx, map_mul, W.map_teich, he, show m i (C _) = _ from (m i).commutes _]
    refine congrArg (_ * ·) ?_
    ext l : 1
    rw [W.slot_map, slot_wind]
    split
    · dsimp only [m]
      rw [aeval_X]
      rfl
    · have : l = 0 := Fin.ext (by change l.val = 0; omega)
      rw [map_one, this]
      exact hb.symm

end Free

/-! ## Calculation of same-slot linear coefficients -/

open WittDifferential

private lemma local_rule {p : ℕ} [Fact p.Prime] [NeZero s] {R : Type} [CommRing R] [CharP R p]
    {x y : W p s (MvPolynomial (Slots s × J) R)}
    (hx : WEnergy (Ewt p) x) (hy : WEnergy (Ewt p) y)
    {a b : R} (ha : W.base x = C a) (hb : W.base y = C b)
    (l : Slots s) (j : J) :
    let d := fun w => MvPolynomial.coeff (Finsupp.single (l, j) 1) (W.slot w l.val)
    d (x + y) = d x + d y ∧
      d (x * y) = a ^ p ^ l.val.val * d y + b ^ p ^ l.val.val * d x := by
  classical
  intro d
  let S := (W.map (p := p) (s := s) (blind (R := R) (l, j)).subtype).range
  -- The lower slots have zero such linear coefficient; hence so does
  -- the residual contribution in `symbol_cut`.
  have mem {w : W p s (MvPolynomial (Slots s × J) R)} (h : WEnergy (Ewt p) w) :
      cut l.val w ∈ S := by
    apply (witt_mem _ _).mpr
    intro i
    change (if _ then _ else _) ∈ _
    split
    · rename_i hi
      by_contra ne
      have bound := h i _ (mem_support_iff.mpr ne)
      simp only [Finsupp.weight_single, one_smul] at bound
      exact bound.not_gt (strictMono_energy p hi)
    · exact zero_mem _
  have kill {w} (h : w ∈ S) : d w = 0 := (witt_mem _ _).mp h l.val
  have main := symbol_cut (Int.castRingHom _) l.val l.property ![x, y]
  constructor
  · have he : (cut l.val x + cut l.val y).slot l.val =
        (x + y).slot l.val - (x.slot l.val + y.slot l.val) := by
      have e := main (X 0 + X 1)
      simpa [pderiv_X, Fin.sum_univ_two] using e
    have h := kill (S.add_mem (mem hx) (mem hy))
    refine sub_eq_zero.mp ?_
    simpa [d, he] using h
  · have he : (cut l.val x * cut l.val y).slot l.val = (x * y).slot l.val -
        (C (b ^ p ^ l.val.val) * x.slot l.val + C (a ^ p ^ l.val.val) * y.slot l.val) := by
      have e := main (X 0 * X 1)
      simpa [pderiv_X, Fin.sum_univ_two, ha, hb, iterateFrobenius_def] using e
    have h := kill (S.mul_mem (mem hx) (mem hy))
    refine sub_eq_zero.mp ?_
    rw [add_comm]
    simpa only [d, he, coeff_sub, MvPolynomial.coeff_add,
      coeff_C_mul] using h

open KaehlerDifferential

private lemma identify {R : Type} [CommRing R] (c : Chart k G J)
    (q : G →+* R) [DecidableEq J] (j : J) (d : G → R)
    (hr : ∀ x y, d (x+y) = d x + d y ∧ d (x*y) = q x * d y + q y * d x)
    (hk : ∀ x, d (algebraMap k G x) = 0)
    (hc : ∀ r, d (c.x r) = if r = j then q (c.x r) else 0) (g : G) :
    d g = q ((c.b.coord j) (D k G g)) := by
  let := q.toAlgebra
  let := (q.comp (algebraMap k G)).toAlgebra
  have : IsScalarTower k G R := .of_algebraMap_eq' rfl
  let δ : Derivation k G R := Derivation.mk' {
    toFun := d
    map_add' := fun x y => (hr x y).1
    map_smul' := fun x y => by rw [Algebra.smul_def, (hr _ _).2, hk, mul_zero, add_zero]; rfl
  } fun x y => (hr x y).2
  suffices δ.liftKaehlerDifferential = (Algebra.linearMap G R).comp (c.b.coord j) by
    simpa only [Derivation.liftKaehlerDifferential_comp_D] using! DFunLike.congr_fun this (D k G g)
  apply c.b.ext
  intro r
  change _ = q ((c.b.coord j) (c.b r))
  nth_rw 1 [c.hb]
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  change q _ * d _ = _
  rw [hc]
  by_cases h : r = j
  · rw [ite_eq_left h, ← map_mul, inv_mul_cancel₀ (c.x_ne r)]
    simp [h]
  · simp [h]

variable [NeZero s]

private lemma linear (F : Free E ι c) (l : Slots s) (j : J) (g : G) :
    ∀ᶠ i in U.u, MvPolynomial.coeff (Finsupp.single (l, j) 1) (((F.lift g).rep i).slot l.val) =
      E.red i (c.b.coord j (D k G g)) ^ U.p i ^ l.val.val := by
  classical
  let q := (Ultrafield.map fun i => iterateFrobenius (E.G' i) (U.p i) l.val.val).comp E.incl
  have rep (x : G) : q x = mk (fun i => E.red i x ^ U.p i ^ l.val.val) := (map_rep _ _).symm
  rw [← mk_eq_mk, ← rep]
  refine identify c q j (fun x => mk (fun i =>
    MvPolynomial.coeff (Finsupp.single (l, j) 1) (((F.lift x).rep i).slot l.val))) ?_ ?_ ?_ g
  · intro x y
    rw [rep x, rep y, ← mk_adde, ← mk_mule, ← mk_mule, ← mk_adde,
      mk_eq_mk, mk_eq_mk, ← eventually_and, map_add, map_mul]
    filter_upwards [F.energy_lift x, F.energy_lift y, F.base x, F.base y,
      ev_add (F.lift x) (F.lift y), ev_mul (F.lift x) (F.lift y)] with i hx hy ha hb e e'
    rw [e, e']
    exact local_rule hx hy ha hb l j
  · intro a
    rw [Ultrafield.mk_eq_zero]
    filter_upwards [F.comm a] with i h
    rw [h, W.slot_map, IsScalarTower.algebraMap_apply _ (E.G' i)]
    exact (coeff_C ..).trans (ite_eq_right (Ne.symm (by simp)))
  · intro r
    rw [rep]
    rw [← mk_zeroe, ← apply_ite mk, mk_eq_mk]
    filter_upwards [coord_rep F r] with i e
    rw [e, W.slot_teich_mul, slot_wind, dite_eq_left l.property, ← map_pow, coeff_C_mul]
    by_cases h : r = j <;> simp [coeff_single_X, h]

theorem Free.sub_linear {b : Chart k G J} (F : Free E ι b) (c : Chart k G J)
    (l : Slots s) (r j : J) :
    ∀ᶠ i in U.u,
      MvPolynomial.coeff (Finsupp.single (l, j) 1) (F.sub c i (l, r)) =
      E.red i (b.b.repr (c.b r) j) ^ U.p i ^ l.val.val := by
  have e : b.b.repr (c.b r) j = (c.x r)⁻¹ * b.b.coord j (D k G (c.x r)) := by
    rw [c.hb, map_smul]
    rfl
  have h : ∀ᶠ i in U.u, E.red i (b.b.repr (c.b r) j) =
      E.red i ((c.x r)⁻¹) * E.red i (b.b.coord j (D k G (c.x r))) := by
    rw [← mk_eq_mk, mk_mule, E.mk_red, E.mk_red, E.mk_red, e, map_mul]
  filter_upwards [linear F l j (c.x r), F.rep_normalized (c.x r), h, red_inv E (c.x r)]
    with i hlin hrep hj hi
  simp only [Free.sub]
  rw [hrep, W.slot_teich_mul, ← map_pow, coeff_C_mul, hlin, hj, hi, mul_pow]

theorem Free.sub_bound {b : Chart k G J} (F : Free E ι b) (c : Chart k G J)
    (v : Slots s × J) :
    ∀ᶠ i in U.u, Deg (Ewt (U.p i)) (Ewt (U.p i) v) (F.sub c i v) :=
  (F.energy_normalized (c.x v.2)).mono fun _ hi => hi v.1.val

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_LeadingForm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Leading piece of the jet polynomial

For substitutions respecting energy, leading forms with respect to
the weights `energy - 1` transform just by the same-level linear
terms. More precisely, this gives the transformation rule at the
given top weight (thus giving the new leading form if nonzero).
These new weights refine the comparison against individual variables:
under the energy condition, each variable must go to a linear combination
of variables of its level plus lower-weight terms (see `classify`);
we don't need a refinement of a monomial order.

When as in our application the same-level linear terms involve Frobenius,
we further compose leading forms with variable-wise powers ("stretch"),
giving a transformation by plain linear substitution. This is the
polynomial-level calculation, not yet using any ultraproducts.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {J R : Type} {s p : ℕ} [CommRing R]

/-! ## Top at a weight bound -/

section
variable {σ : Type} {w : σ → ℝ} {d e : ℝ} {f g : MvPolynomial σ R}

private theorem piece_mul (hf : Deg w d f) (hg : Deg w e g) :
    piece w (d+e) (f*g) = piece w d f * piece w e g := by
  classical
  ext m
  rw [coeff_piece, coeff_mul, coeff_mul, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [coeff_piece, coeff_piece, ← Finset.HasAntidiagonal.mem_antidiagonal.mp ht, map_add]
  by_cases hf0 : MvPolynomial.coeff t.1 f = 0
  · simp [hf0]
  by_cases hg0 : MvPolynomial.coeff t.2 g = 0
  · simp [hg0]
  rcases (hf _ (mem_support_iff.mpr hf0)).eq_or_lt with h|h
  · simp [h, mul_ite]
  · rw [ite_eq_right h.ne, zero_mul, ite_eq_right (add_lt_add_of_lt_of_le h
      (hg _ (mem_support_iff.mpr hg0))).ne]

private lemma piece_X (i : σ) :
    piece w (w i) (X i : MvPolynomial σ R) = X i :=
  weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_X ..)

private lemma piece_C (a : R) :
    piece w d (C a) = if d = 0 then C a else 0 :=
  weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_C ..)

private theorem piece_sub (hf : Deg w d f) {x : σ → MvPolynomial σ R}
    (hx : ∀ i, Deg w (w i) (x i)) :
    piece w d (aeval x f) = aeval (fun i => piece w (w i) (x i)) (piece w d f) := by
  classical
  induction f using induction_on'' generalizing d with
  | C a =>
    rw [aeval_C, ← C_eq_algebraMap, piece_C]
    split
    · exact (aeval_C ..).symm
    · rw [map_zero]
  | monomial_add a b g ha hb ih hm =>
    have hd : Deg w d (monomial a b) := by
      refine Deg.monomial (hf _ (mem_support_iff.mpr ?_))
      rw [MvPolynomial.coeff_add, coeff_monomial, ite_eq_left rfl,
        notMem_support_iff.mp ha, add_zero]
      exact hb
    have hd' : Deg w d g := by simpa using hf.sub hd
    rw [map_add, map_add, hm hd, ih hd', map_add, map_add]
  | mul_X g i ih =>
    have hg : Deg w (d-w i) g := by
      intro m h
      have h' := hf (m + Finsupp.single i 1)
        (mem_support_iff.mpr (by rw [coeff_mul_X]; exact mem_support_iff.mp h))
      dsimp only at h'
      rw [map_add, Finsupp.weight_single, one_smul] at h'
      exact le_sub_iff_add_le.mpr h'
    rw [map_mul, aeval_X, ← sub_add_cancel d (w i), piece_mul (hg.aeval hx) (hx i),
      piece_mul hg (Deg.X le_rfl), piece_X, map_mul, aeval_X, ih hg]

end

/-! ## Variable-wise expansion -/

section
variable {σ : Type} (k : σ → ℕ)


private lemma stretch_X (i : σ) : stretch k (X i : MvPolynomial σ R) = X i ^ k i :=
  aeval_X ..

private lemma scale_apply (m : σ →₀ ℕ) (i : σ) : scale k m i = k i * m i := rfl

private lemma stretch_map :
    stretch (R := R) k = AddMonoidAlgebra.mapDomainAlgHom R R (scale k) := by
  ext i : 1
  rw [stretch_X, X_pow_eq_monomial]
  have : scale k (Finsupp.single i 1) = Finsupp.single i (k i) := by
    ext j
    by_cases hij : i = j <;> simp [scale_apply, hij]
  rw [← this]
  exact AddMonoidAlgebra.mapDomain_single.symm

private lemma coeff_stretch (hk : ∀ i, k i ≠ 0) (m : σ →₀ ℕ) (f : MvPolynomial σ R) :
    MvPolynomial.coeff (scale k m) (stretch k f) = MvPolynomial.coeff m f := by
  have inj : Function.Injective (scale k) := fun _ _ h =>
    Finsupp.ext fun i => mul_left_cancel₀ (hk i) (DFunLike.congr_fun h i)
  rw [stretch_map]
  exact Finsupp.mapDomain_apply inj (AddMonoidAlgebra.coeff f) m

private lemma coeff_stretch_zero {m : σ →₀ ℕ} (hm : m ∉ Set.range (scale k))
    (f : MvPolynomial σ R) : MvPolynomial.coeff m (stretch k f) = 0 := by
  rw [stretch_map]
  exact Finsupp.mapDomain_of_notMem_range (AddMonoidAlgebra.coeff f) _ hm

end

/-! ## Refining energy -/

local notation "Vars" => Slots s × J
local notation "Vl" => MvPolynomial (Slots s × J) R


variable [Fact p.Prime]

omit [Fact p.Prime] in
private lemma E_lower (v : Vars) : (kpow p v : ℝ) ≤ Ewt p v := by
  have : (1 : ℝ) ≤ v.1.val.val := by exact_mod_cast v.1.property
  unfold kpow Ewt
  rw [Nat.cast_pow]
  exact le_mul_of_one_le_left (by positivity) this

private lemma fine_pos (v : Vars) : 0 < fine p v := by
  have h : 1 < kpow p v := one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt v.1.property.ne'
  exact sub_pos.mpr (lt_of_lt_of_le (show (1 : ℝ) < _ by exact_mod_cast h) (E_lower v))

private lemma E_inj {v w : Vars} (h : Ewt p v = Ewt p w) : v.1 = w.1 := by
  exact Subtype.ext (Fin.ext ((strictMono_energy p).injective h))

private lemma classify {l : Slots s} {j : J} {m : Vars →₀ ℕ}
    (hm : Finsupp.weight (Ewt p) m ≤ Ewt p (l, j)) :
    Finsupp.weight (fine p) m < fine p (l, j) ∨ ∃ k : J, m = Finsupp.single (l, k) 1 := by
  by_cases hm0 : m.degree = 0
  · left; rw [(Finsupp.degree_eq_zero_iff _).mp hm0, map_zero]; exact fine_pos _
  rw [fine, weight_sub, weight_one, Pi.sub_apply, Pi.one_apply]
  rcases (Nat.one_le_iff_ne_zero.mpr hm0).lt_or_eq with hd | hd
  · exact Or.inl (add_lt_add_of_le_of_lt hm (neg_lt_neg (by exact_mod_cast hd)))
  rw [← hd, Nat.cast_one]
  rcases hm.lt_or_eq with h | h
  · exact Or.inl (by simpa using h)
  right
  have hlin : m ∈ Set.range (fun v => Finsupp.single v 1) := by
    rw [Finsupp.range_single_one]; exact hd.symm
  obtain ⟨⟨l', k⟩, rfl⟩ := hlin
  rw [Finsupp.weight_single, one_smul] at h
  have e : l' = l := E_inj h
  exact ⟨k, by rw [e]⟩

private lemma fine_deg {v : Vars} {f : Vl} (h : Deg (Ewt p) (Ewt p v) f) :
    Deg (fine p) (fine p v) f := by
  intro m hm
  rcases classify (h m hm) with he|⟨_, rfl⟩
  · exact he.le
  · rw [Finsupp.weight_single, one_smul]
    exact le_rfl

private lemma fine_piece [Fintype J] {l : Slots s} {j : J} {f : Vl}
    (h : Deg (Ewt p) (Ewt p (l, j)) f) :
    piece (fine p) (fine p (l, j)) f =
      ∑ k, C (MvPolynomial.coeff (Finsupp.single (l, k) 1) f) * X (l, k) := by
  classical
  ext m
  rw [coeff_piece, coeff_sum]
  simp only [coeff_C_mul]
  by_cases hm : ∃ k : J, m = Finsupp.single (l, k) 1
  · obtain ⟨k, rfl⟩ := hm
    rw [Finsupp.weight_single, one_smul, ite_eq_left (by rfl)]
    simp [coeff_single_X]
  rw [Finset.sum_eq_zero (fun k _ => by
    rw [coeff_X, ite_eq_right (fun e => hm ⟨k, e.symm⟩), mul_zero])]
  split
  · rename_i he
    exact notMem_support_iff.mp fun h' => ((classify (h m h')).resolve_right hm).ne he
  · rfl

/-! ## The symbol -/

private lemma kpow_ne (v : Vars) : kpow p v ≠ 0 :=
  pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero

theorem symbol_ne {f : Vl} (hf : f ≠ 0) : symbol p f ≠ 0 := by
  intro he
  apply (exists_bound (fine p) f).choose_spec.2 hf
  ext m
  unfold symbol at he
  rw [← coeff_stretch (kpow p) kpow_ne, he]
  simp

omit [Fact p.Prime] in
theorem symbol_degree {f : Vl} {n : ℕ} (hf : Deg (Ewt p) n f) :
    (symbol p f).totalDegree ≤ n := by
  unfold symbol stretch
  have hd (d : ℝ) : Deg (Ewt p) n (piece (fine p) d f) := by
    intro m hm
    refine hf m (mem_support_iff.mpr fun hzero => mem_support_iff.mp hm ?_)
    rw [coeff_piece, hzero, ite_self]
  refine (deg_one_nat_iff _).mp ((hd _).aeval fun v => ?_)
  have hX : Deg 1 1 (X v : Vl) := Deg.X le_rfl
  exact (hX.pow (kpow p v)).mono (by simpa using E_lower (p := p) v)

/-- The symbol has a transition property: in new coordinates, its coefficients
are still (zero or) coefficients of the given polynomial in those coordinates. -/
theorem symbol_transition [CharP R p] [Fintype J] {x : Vars → Vl}
    (hx : ∀ v, Deg (Ewt p) (Ewt p v) (x v))
    (A : J → J → R)
    (ha : ∀ l j k, MvPolynomial.coeff (Finsupp.single (l, k) 1) (x (l, j)) =
      A j k ^ p ^ l.val.val)
    (L : Vl →ₐ[R] Vl)
    (hL : ∀ l j, L (X (l, j)) = ∑ k, C (A j k) * X (l, k))
    (f : Vl) (m : Vars →₀ ℕ) :
    MvPolynomial.coeff m (L (symbol p f)) = 0 ∨
      ∃ m', MvPolynomial.coeff m (L (symbol p f)) = MvPolynomial.coeff m' (aeval x f) := by
  have comm : L.comp (stretch (kpow p)) =
      (stretch (kpow p)).comp (aeval (fun v => piece (fine p) (fine p v) (x v))) := by
    ext ⟨l, j⟩ : 1
    rw [AlgHom.comp_apply, AlgHom.comp_apply, stretch_X, map_pow, hL, aeval_X,
      fine_piece (hx (l, j)), kpow, sum_pow_char_pow, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, map_mul, stretch_X, ha]
    rw [← map_pow, show stretch _ (C _) = _ from (stretch _).commutes _]
    rfl
  rw [symbol, ← AlgHom.comp_apply, comm, AlgHom.comp_apply,
    ← piece_sub (exists_bound (fine p) f).choose_spec.1 (fun v => fine_deg (hx v))]
  by_cases hm : m ∈ Set.range (scale (kpow p))
  · obtain ⟨m', rfl⟩ := hm
    rw [coeff_stretch _ kpow_ne, coeff_piece]
    split
    · exact Or.inr ⟨m', rfl⟩
    · exact Or.inl rfl
  · exact Or.inl (coeff_stretch_zero _ hm _)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_SymbolExtraction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
open Filter hiding mk
open MvPolynomial OAI.NumberTheory.ABC.Witt
open Ultrafield (mk mk_rep mk_eq_mk)
variable {k G : Type} [Field k] [Field G] [Algebra k G] {U : UltraDatum k}
variable {J : Type} {s : ℕ} {E : ExtensionDatum U G}

open Module KaehlerDifferential
open scoped Kronecker

/-! ## Change of basis -/


local notation "Bss" => Basis J G Ω[G⁄k]

private lemma mat_apply (b e : Bss) (l l' : Slots s) (j r : J) :
    mat s b e (l, j) (l', r) = if l = l' then e.repr (b j) r else 0 := by
  rw [mat, Matrix.kronecker_apply, Matrix.one_apply]
  split
  · rw [one_mul]; rfl
  · rw [zero_mul]

private lemma mat_self [DecidableEq J] (b : Bss) : mat s b b = 1 := by
  rw [mat, Basis.toMatrix_self, Matrix.transpose_one, Matrix.one_kronecker_one]

variable [Fintype J]

private lemma mat_mul (b b' e : Bss) : mat s b b' * mat s b' e = mat s b e := by
  unfold mat
  rw [← Matrix.mul_kronecker_mul, one_mul, ← Matrix.transpose_mul, Basis.toMatrix_mul_toMatrix]

private lemma mat_unit [DecidableEq J] (b e : Bss) : IsUnit (mat s b e) :=
  ⟨⟨mat s b e, mat s e b, (mat_mul ..).trans (mat_self _), (mat_mul ..).trans (mat_self _)⟩, rfl⟩

private lemma lin_mat {R : Type} [CommRing R] (f : G → R) (hf : f 0 = 0)
    (b e : Bss) (l : Slots s) (j : J) :
    linSub ((mat s b e).map f) (X (l, j)) =
      ∑ r, C (f (e.repr (b j) r)) * X (l, r) := by
  rw [linSub_X, Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp [mat_apply]
  · intro l' _ hl
    simp [mat_apply, Ne.symm hl, hf]
  · simp

private lemma inBasis_eq (b e : Bss) :
    inBasis b e = linSub (mat s b e) := by
  ext ⟨l, j⟩ : 1
  rw [inBasis, aeval_X]
  exact (lin_mat id rfl b e l j).symm

private lemma lin_ne [DecidableEq J] (b e : Bss) {f : MvPolynomial (Slots s × J) G} (h : f ≠ 0) :
    linSub (mat s b e) f ≠ 0 := by
  intro he
  have hm := congrArg (linSub (mat s e b)) he
  rw [← AlgHom.comp_apply, ← linSub_mul, mat_mul, mat_self, linSub_one,
    AlgHom.id_apply, map_zero] at hm
  exact h hm

/-! ## Velocity polynomial family -/

variable [NeZero s]
variable {ι : k →+* WittUltraproduct U s U.k'} {c : Chart k G J}
variable {I : Type} [Fintype I]
variable (t : I → G) (pilot : ∀ i, WP I s (U.k' i))

omit [Fintype J] in
private lemma velocity_degree (F : Free E ι c) {d : U.I → ℝ}
    (hd : ∀ᶠ i in U.u, Deg (energy (U.p i)) (d i) (pilot i)) :
    ∀ᶠ i in U.u, Deg (Ewt (U.p i)) (d i) (velocity t pilot F i) := by
  filter_upwards [hd, eventually_all.mpr (fun a => F.energy_lift (t a))] with i hi h
  exact hi.waeval_energy h

omit [Fintype J] in
private lemma velocity_sub {b : Chart k G J} (F : Free E ι c) (H : Free E ι b) :
    ∀ᶠ i in U.u, aeval (H.sub c i) (velocity t pilot F i) = velocity t pilot H i := by
  filter_upwards [eventually_all.mpr (fun a => H.transition F (t a))] with i h
  exact (algHom_waeval
    ((aeval (R := E.G' i) (H.sub c i)).restrictScalars (U.k' i)) _ _).trans (waeval_congr h _)

private lemma velocity_transition {b : Chart k G J} (F : Free E ι c) (H : Free E ι b) :
    ∀ᶠ i in U.u, ∀ d,
      let R := linSub ((mat s c.b b.b).map (E.red i))
        (symbol (U.p i) (velocity t pilot F i))
      MvPolynomial.coeff d R = 0 ∨
        ∃ e, MvPolynomial.coeff d R = MvPolynomial.coeff e (velocity t pilot H i) := by
  have hz : ∀ᶠ i in U.u, E.red i 0 = 0 := by
    rw [← Ultrafield.mk_eq_zero, E.mk_red, map_zero]
  filter_upwards [velocity_sub t pilot F H, hz, eventually_all.mpr (H.sub_bound c),
    eventually_all.mpr (fun l => eventually_all.mpr (fun j =>
      eventually_all.mpr (H.sub_linear c l j)))] with i he hz hx ha d
  rw [← he]
  exact symbol_transition hx _ ha _ (lin_mat _ hz c.b b.b) _ d

private lemma symbol_cost {b : Chart k G J} (F : Free E ι c) (H : Free E ι b)
    {P : U.I → ℕ} {h : G} {q : ℕ}
    (hcost : E.CostAll b.R P (fun i => Set.range (fun d =>
      E.red i h ^ (q * P i) * MvPolynomial.coeff d (velocity t pilot H i)))) :
    E.CostAll b.R P (fun i => Set.range (fun d =>
      E.red i (h ^ q) ^ P i * MvPolynomial.coeff d (linSub ((mat s c.b b.b).map (E.red i))
        (symbol (U.p i) (velocity t pilot F i))))) := by
  have he : ∀ᶠ i in U.u, E.red i (h ^ q) = E.red i h ^ q := by
    rw [← mk_eq_mk, E.mk_red, map_pow, ← E.mk_red, ← map_pow]
    rfl
  obtain ⟨D, hD, n, hn⟩ := hcost
  refine ⟨D, hD, n, ?_⟩
  filter_upwards [hn, he, velocity_transition t pilot F H] with i hn he ht
  rintro _ ⟨d, rfl⟩
  dsimp only
  rcases ht d with hz | ⟨e, heq⟩
  · rw [hz, mul_zero]; exact zero_mem _
  · rw [heq, he, ← pow_mul]
    exact hn _ ⟨e, rfl⟩

/-! ## Extraction -/

private theorem witness (hE : E.GoodExtraction) {B : Type} [Fintype B]
    {chart : B → Chart k G J} (F : ∀ b, Free E ι (chart b)) :
    Witness (liftsOfFree F) := by
  classical
  intro I _ t pilot N q hq h P Q hd hne hcost e
  have eq : Q = fun b => velocity t pilot (F b) := by
    funext b i
    unfold velocity Q
    simp only [liftsOfFree_lift]
  rw [eq] at hne hcost
  obtain ⟨b₀, h₀⟩ := hne
  let e₀ := (chart b₀).b
  let R (i : U.I) := symbol (U.p i) (velocity t pilot (F b₀) i)
  have hR : ∀ᶠ i in U.u, R i ≠ 0 ∧ (R i).totalDegree ≤ N * P i := by
    filter_upwards [h₀, velocity_degree t pilot (F b₀) hd] with i hi hd'
    exact ⟨symbol_ne hi, symbol_degree hd'⟩
  obtain ⟨loss, hl⟩ := hE (Slots s × J) B (fun b => (chart b).R) (fun b => h b ^ q)
    (fun b => mat s e₀ (chart b).b) (fun _ => mat_unit ..) (s-1) N R hR
    (fun b => symbol_cost t pilot (F b₀) (F b) (hcost b))
  refine ⟨Finset.univ.biUnion loss, fun n => ?_⟩
  obtain ⟨f, hf, hdeg, hcoef⟩ := hl n
  have hle : n ≤ q*n := Nat.le_mul_of_pos_left n hq
  refine ⟨q*n, hle, linSub (mat s e₀ e) f, lin_ne _ _ hf,
    (totalDegree_linSub_le ..).trans (hdeg.trans ?_), ?_⟩
  · rw [mul_comm n]
    exact Nat.mul_le_mul_left _ hle
  · intro b d
    rw [inBasis_eq, ← AlgHom.comp_apply, ← linSub_mul, mat_mul, pow_mul]
    exact Submodule.span_mono (fun _ hx => Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_univ _, hx⟩) (hcoef b d)

/-- Witt lifts and the symbol extraction property. -/
theorem claim : Claim where
  scalar := scalar_lift _
  jets hι hE chart :=
    ⟨_, witness hE (fun b => Classical.choice (free_exists _ hι (chart b)))⟩

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_Increments
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moving the argument by a Witt increment

The one-parameter translation `move f a` is the polynomial f sampled at
`z + [t] a`, a polynomial in t and in the slots of z. We will use it with
coefficients in different ground rings.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
open OAI.NumberTheory.ABC.Witt

variable {σ k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable {p s : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private lemma cast_size (m : σ × Fin s →₀ ℕ) :
    (size p m : ℝ) = Finsupp.weight (wt p) m := by
  simp [size, wt, Finsupp.weight_apply, Finsupp.sum]

open MvPolynomial in
lemma low_of_move_eq_zero [IsDomain k] [Infinite k] (f : WP σ s k) (z : σ → W p s k) (d : ℕ)
    (h : ∀ a : σ → W p s k, ∀ j < d, waeval z ((move f a).coeff j) = 0) :
    Low (wt p) d (shift z f) := by
  classical
  intro m hm
  have hm : coeff m (shift z f) ≠ 0 := mem_support_iff.mp hm
  rw [← waeval_invDeriv_self] at hm
  rw [← cast_size, Nat.cast_le]
  by_contra! hlo
  have hmem : m ∈ invSupport p f := mem_invSupport_iff.mpr (fun hh => hm (by rw [hh, map_zero]))
  have hs : (∑ n ∈ invSupport p f, if size p n = size p m then
      monomial n (waeval z (invDeriv p n f)) else 0) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_sum, map_zero]
    let a : σ → W p s k := fun i => ⟨fun j => x (i, j)⟩
    rw [← h a _ hlo, move, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_monomial]
    split
    · rw [eval_monomial, map_smul, smul_eq_mul, waeval_monomial, map_one, one_mul, mul_comm]
    · rw [map_zero, map_zero]
  exact hm <| by
    simpa [coeff_sum_apply, ← Finset.sum_filter, hmem] using congrArg (coeff m) hs

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_MonomialCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Basic coefficient-cost API. -/

section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
variable {S S' : Finset R} {r s : ℝ} {x y : R}

lemma cost_one : cost k S 1 = Submodule.span k (insert 1 (S : Set R)) := by
  rw [cost_eq_pow zero_le_one, Nat.floor_one, pow_one]

lemma gen_mem_cost (hx : x ∈ S) : x ∈ cost k S 1 := by
  rw [cost_one]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ hx)

lemma algebraMap_mem_cost (hr : 0 ≤ r) (a : k) :
    algebraMap k R a ∈ cost k S r :=
  one_le_cost hr (Submodule.algebraMap_mem _)

lemma pow_mem_cost (hx : x ∈ cost k S r) (n : ℕ) : x ^ n ∈ cost k S (n * r) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_cost le_rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_cost ih hx

lemma prod_mem_cost {ι : Type*} {t : Finset ι} {w : ι → ℝ} {f : ι → R}
    (hf : ∀ i ∈ t, f i ∈ cost k S (w i)) : ∏ i ∈ t, f i ∈ cost k S (∑ i ∈ t, w i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_cost le_rfl
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_cost (hf _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_CoefficientSpaces
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.instFiniteSubtypeMvPolynomialMemSubmoduleSpace
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Comparing dimensions for coefficient spaces via multiplication tables.
This lets us restrict pilot coefficients to use *only* pilot coordinates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open MvPolynomial Jacobian.Count Module

variable {I K R : Type}

section
variable [Finite I]

lemma mem_frange (x : I → R) (r) : r ∈ frange x ↔ ∃ i, x i = r :=
  Set.Finite.mem_toFinset _

end

lemma card_frange [Fintype I] (x : I → R) : (frange x).card ≤ Fintype.card I := by
  classical
  rw [show frange x = Finset.univ.image x from Finset.ext fun r => by simp [mem_frange]]
  exact Finset.card_image_le


variable [Field K] [CommRing R] [Algebra K R]

variable {Λ T : Type} [CommRing Λ] [CommRing T]

namespace Table
variable {c : Λ →+* T} {s : Set T} {t : I → T}
variable (w : Table c s t) [Fintype I]


variable (φ : T →+* R) (k : Λ →+* K) (hk : φ.comp c = (algebraMap K R).comp k)

include k hk in
private lemma space_mul {x} (hx : x ∈ insert 1 s)
    {n : ℕ} {y} (hy : y ∈ w.space (K := K) φ n) :
    φ x * y ∈ w.space (K := K) φ (n+1) := by
  obtain ⟨a, rfl⟩ := hy
  change φ x * (_ * ∑ j, _ * _) ∈ _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  obtain ⟨P, hP, he⟩ := w.step x hx i
  let b j := eval₂Hom (φ.comp c) (φ ∘ t) (P j)
  have hb (j) : b j ∈ _root_.OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost K (frange (φ ∘ t)) w.C := by
    rw [cost_frange _ (Nat.cast_nonneg _), Nat.floor_natCast]
    refine ⟨map k (P j), le_trans ?_ (hP j), ?_⟩
    · exact Finset.sup_mono (support_map_subset k (P j))
    · rw [aeval_def, eval₂_map, ← hk]
      rfl
  refine ⟨fun j => ⟨(a i : R) * b j, ?_⟩, ?_⟩

  · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact mul_mem_cost (a i).2 (hb j)
  · change _ * ∑ j, ((a i : R) * b j) * _ = _
    simp only [mul_assoc, ← Finset.mul_sum, pow_succ]
    have hh : φ x * φ (w.v i) = φ w.z * ∑ j, b j * φ (w.v j) := by
      rw [← map_mul, he]
      simp only [map_mul, map_sum, map_eval₂Hom]
      rfl
    rw [mul_left_comm (φ x), mul_left_comm (φ x), hh, mul_left_comm (φ w.z)]

include k hk in
lemma ratio (s' : Finset R) (h : ↑s' ⊆ φ '' s) (n : ℕ) :
    finrank K (_root_.OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost K s' n) ≤
      Fintype.card w.J * finrank K (_root_.OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost K (frange (φ ∘ t)) (w.C*n : ℕ)) := by
  have incl : _root_.OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.cost K s' n ≤ w.space φ n := by
    rw [cost_eq_pow (Nat.cast_nonneg _), Nat.floor_natCast]
    induction n with
    | zero =>
      classical
      rw [pow_zero, Submodule.one_le]
      obtain ⟨i, hi⟩ := w.one
      refine ⟨fun j => ⟨if j = i then 1 else 0, ?_⟩, ?_⟩
      · split
        · exact one_mem_cost (by positivity)
        · exact Submodule.zero_mem _
      · simp [combine, ite_mul, hi]
    | succ n ih =>
      rw [pow_succ', Submodule.mul_le]
      intro x hx y hy
      suffices Submodule.span K (insert 1 (s' : Set R)) ≤
          (w.space φ (n+1)).comap (LinearMap.mulRight K y) from this hx
      rw [Submodule.span_le]
      intro z hz

      have h' : insert 1 (s' : Set R) ⊆ φ '' insert 1 s := by
        rw [Set.image_insert_eq, map_one]
        exact Set.insert_subset_insert h
      obtain ⟨x, hx, rfl⟩ := h' hz
      exact w.space_mul φ k hk hx (ih hy)
  unfold space at incl
  refine (Submodule.finrank_mono incl).trans (LinearMap.finrank_range_le _ |>.trans ?_)
  rw [finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.cast_mul]

end Table
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_NilpotentLifting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Simple equations over transcendence coordinates, and lifting them
uniquely across nilpotents.
-/

section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
variable {I : Type*}

namespace Simple

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

open MvPolynomial


lemma eval₂_elim (c : R →+* S) (t : I → S) (y : S) (P : MvPolynomial (Option I) R) :
    eval₂Hom c (Option.elim' y t) P =
      Polynomial.eval₂ (eval₂Hom c t) y (optionEquivLeft _ _ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, Polynomial.eval₂_add]
  | mul_X _ i h =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, h]
    cases i <;> simp

lemma equiv_pderiv_none (P : MvPolynomial (Option I) R) :
    optionEquivLeft _ _ (pderiv none P) = Polynomial.derivative (optionEquivLeft _ _ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X _ i h =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, Polynomial.derivative_mul, h]
    cases i <;> simp


lemma map_elim (φ : S →+* T) (c : R →+* S) (t : I → S) (y : S)
    (P : MvPolynomial (Option I) R) :
    φ (eval₂Hom c (Option.elim' y t) P) =
      eval₂Hom (φ.comp c) (Option.elim' (φ y) (φ ∘ t)) P := by
  rw [map_eval₂Hom, show (fun i => φ (Option.elim' y t i)) =
    Option.elim' (φ y) (φ ∘ t) by funext i; cases i <;> rfl]

lemma newton (c : R →+* S) (t : I → S) (P : MvPolynomial (Option I) R)
    (y : S) (hne : IsNilpotent (eval₂Hom c (Option.elim' y t) P))
    (hunit : IsUnit (eval₂Hom c (Option.elim' y t) (pderiv none P))) :
    ∃! y', IsNilpotent (y - y') ∧ eval₂Hom c (Option.elim' y' t) P = 0 := by
  simp only [eval₂_elim, equiv_pderiv_none] at hne hunit ⊢
  let := (eval₂Hom c t).toAlgebra
  exact Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero (P := optionEquivLeft _ _ P)
    (x := y) hne hunit


lemma lift_unique (φ : S →+* T) (surj : Function.Surjective φ)
    (nil : ∀ x, φ x = 0 → IsNilpotent x)
    (c : R →+* S) (t : I → S) (P : MvPolynomial (Option I) R)
    (y : T)
    (hy : eval₂Hom (φ.comp c) (Option.elim' y (φ ∘ t)) P = 0)
    (hunit : IsUnit (eval₂Hom (φ.comp c) (Option.elim' y (φ ∘ t)) (pderiv none P))) :
    ∃! y', φ y' = y ∧ eval₂Hom c (Option.elim' y' t) P = 0 := by
  have lift (x : S) (h : IsUnit (φ x)) : IsUnit x := by
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨z, rfl⟩ := surj b
    have := (nil (x*z-1) (by simp [hb])).isUnit_add_one
    rw [sub_add_cancel] at this
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨a, rfl⟩ := surj y
  obtain ⟨b, ⟨hn, he⟩, hu⟩ := newton c t P a
    (nil _ (by rw [map_elim, hy]))
    (lift _ (by rw [map_elim]; exact hunit))
  refine ⟨b, ⟨?_, he⟩, fun z ⟨hz, ez⟩ => hu z ⟨nil _ (by rw [map_sub, hz, sub_self]), ez⟩⟩
  exact (newton _ _ _ _ (by rw [hy]; exact IsNilpotent.zero) hunit).unique
    ⟨by rw [← map_sub]; exact hn.map φ, by rw [←map_elim, he, map_zero]⟩
    ⟨by rw [sub_self]; exact IsNilpotent.zero, hy⟩


end Simple

open Polynomial in
private lemma univariate {R F : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing F] [Algebra R F] (inj : Function.Injective (algebraMap R F))
    (y : F) (hy : IsAlgebraic R y) :
    ∃ P : Polynomial R, aeval y P = 0 ∧ aeval y (derivative P) ≠ 0 := by
  let s : Set (Polynomial R) := {p | p ≠ 0 ∧ aeval y p = 0}
  let H : WellFounded (fun a b : Polynomial R => a.degree < b.degree) :=
    InvImage.wf _root_.Polynomial.degree wellFounded_lt
  let P := H.min s hy
  obtain ⟨(hne : P ≠ 0), (he : aeval y P = 0)⟩ := H.min_mem s hy
  refine ⟨P, he, fun h => H.not_lt_min s (x := derivative P) ⟨?_, h⟩
    (degree_derivative_lt hne)⟩
  intro hzero
  apply hne
  rw [eq_C_of_derivative_eq_zero hzero] at he ⊢
  rw [aeval_C, ← map_zero (algebraMap R F)] at he
  rw [inj he, map_zero]


open MvPolynomial

/-- Over a field of characteristic zero, simple equation in an additional
variable, at any specified value of that variable. -/
lemma simple_equation {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero F]
    {t : I → F} (ht : IsTranscendenceBasis k t) (y : F) :
    ∃ P : MvPolynomial (Option I) k, aeval (Option.elim' y t) P = 0 ∧
      aeval (Option.elim' y t) (pderiv none P) ≠ 0 := by
  obtain ⟨q, hq⟩ := univariate (R := ↥(Algebra.adjoin k (Set.range t))) Subtype.val_injective
    y (ht.isAlgebraic.1 y)
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective ht.1.aevalEquiv.toAlgHom.toRingHom
    ht.1.aevalEquiv.surjective q
  obtain ⟨P, rfl⟩ := (optionEquivLeft k I).surjective q
  simp only [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map] at hq
  refine ⟨P, ?_⟩
  change eval₂Hom (algebraMap k F) _ P = 0 ∧ eval₂Hom (algebraMap k F) _ _ ≠ 0
  rw [Simple.eval₂_elim, Simple.eval₂_elim, Simple.equiv_pderiv_none]
  exact hq

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_ElementaryMatrices
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Spreading Gaussian elimination, for implicit-lemma applications. -/

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {I K T R : Type} [Fintype I] [DecidableEq I] [Field K] [CommRing T] [CommRing R]

/-- Any model in which we have a certain finite set of coefficients supports
a decomposition into elementary factors. -/
theorem factor_spread (M : Matrix I I K) (h : M.det ≠ 0) :
    ∃ (S : Finset K) (l : ℕ), ∀ {T : Type} [CommRing T]
      (ι : T →+* K) (_ : Function.Injective ι) (s : Set T) (_ : ↑S ⊆ ι '' s),
      ∃ ls : List (Matrix I I T), ls.length = l ∧ ι.mapMatrix ls.prod = M ∧
        ∀ G ∈ ls, Elementary s G := by
  classical
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ M h
  · intro d hd
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hd
    refine ⟨Finset.univ.image d ∪ Finset.univ.image (fun i => (d i)⁻¹), 1, ?_⟩
    intro T _ ι hι s hs
    choose x hx ex using fun i => show d i ∈ ι '' s from hs (by simp)
    choose y hy ey using fun i => show (d i)⁻¹ ∈ ι '' s from hs (by simp)
    have eq i : x i * y i = 1 := hι (by
      rw [map_mul, ex, ey, map_one, mul_inv_cancel₀ (hd i (Finset.mem_univ _))])
    refine ⟨[Matrix.diagonal x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero ι)]
      simp only [ex]
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inl ⟨fun i => Units.mkOfMulEqOne _ _ (eq i), rfl, fun i => ⟨hx i, hy i⟩⟩
  · intro t
    refine ⟨{t.c}, 1, ?_⟩
    intro T _ ι _ s hs
    obtain ⟨x, hx, e⟩ := hs (Finset.mem_singleton_self _)
    refine ⟨[Matrix.transvection t.i t.j x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, map_transvection, e]; rfl
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inr ⟨_, _, _, t.hij, rfl, hx⟩
  · intro A B _ _ ihA ihB
    obtain ⟨SA, lA, ha⟩ := ihA
    obtain ⟨SB, lB, hb⟩ := ihB
    refine ⟨SA ∪ SB, lA + lB, ?_⟩
    intro T _ ι hι s hs
    rw [Finset.coe_union, Set.union_subset_iff] at hs
    obtain ⟨as, la, ea, ha⟩ := ha ι hι s hs.1
    obtain ⟨bs, lb, eb, hb⟩ := hb ι hι s hs.2
    exact ⟨as ++ bs, by rw [List.length_append, la, lb],
      by rw [List.prod_append, map_mul, ea, eb],
      fun _ h' => (List.mem_append.mp h').elim (ha _) (hb _)⟩

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_ImplicitEquations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero' _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Using `ImplicitWittTransition` for simple equations on the target. Input is
spread over a finitely generated ring (coefficients in Λ; functions in T).
We produce a path satisfying a specialization statement.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open OAI.NumberTheory.ABC.Witt Jacobian Jacobian.Count MvPolynomial

variable {Λ T I : Type} [CommRing Λ] [CommRing T] [Fintype I] [DecidableEq I]


variable {c : Λ →+* T} {s : Set T} {t y g : I → T} {j : T}
variable {p m : ℕ} [Fact p.Prime]


variable {R K : Type} [CommRing R] [Field K]

namespace Wire

variable (w : Wire c s t y g j)


private lemma unique [CharP R p] (φ : T →+* R) (k : Λ →+* W p (m+1) R)
    (hk : W.base.comp k = φ.comp c) (u : I → W p (m+1) R)
    (hu : W.base ∘ u = φ ∘ t) :
    ∃! v, w.Solves φ k u v := by
  have H (i : I) : ∃! z, W.base z = φ (y i) ∧
      eval₂Hom k (Option.elim' z u) (w.P i) = 0 := by
    apply Simple.lift_unique W.base (fun x => ⟨_, W.base_teich x⟩)
      (fun x hx => ⟨_, W.pow_s_eq_zero hx⟩)
    · rw [hk, hu, ← Simple.map_elim, w.eq_zero, map_zero]
    · rw [hk, hu, ← Simple.map_elim]
      exact (isUnit_iff_exists_inv'.mpr ⟨_, w.d_none i⟩).map φ
  choose v hv using H
  exact ⟨v, ⟨fun i => (hv i).1.1, fun i => (hv i).1.2⟩,
    fun z hz => funext fun i => (hv i).2 _ ⟨hz.1 i, hz.2 i⟩⟩


private lemma specialize {φ : T →+* R} {k : Λ →+* W p (m+1) R}
    {u v : I → W p (m+1) R} (hv : w.Solves φ k u v)
    {A : Type} [CommRing A] [CharP A p]
    (h : R →+* A) (r : T →+* W p (m+1) A)
    (hφ : h.comp φ = W.base.comp r)
    (hk : (W.map h).comp k = r.comp c)
    (hu : W.map h ∘ u = r ∘ t) :
    W.map h ∘ v = r ∘ y := by
  apply (w.unique (W.base.comp r) (r.comp c) rfl (r ∘ t) rfl).unique
  · constructor
    · intro i
      rw [← hφ, RingHom.comp_apply, ← hv.1, Function.comp_apply, W.base_apply, W.slot_map,
        W.base_apply]
    · intro i
      rw [← hk, ← hu, Function.comp_apply, ← Simple.map_elim, hv.2, map_zero]
  · refine ⟨fun _ => rfl, fun i => ?_⟩
    rw [Function.comp_apply, ← Simple.map_elim, w.eq_zero, map_zero]

/-! Padding for the implicit lemma. -/

variable [Algebra K R]


/-- The path certified by one log frame. -/
lemma path (lemma_imp : ImplicitWittTransition) [CharP K p] [Nontrivial R]
    (φ : T →+* R) (k : Λ →+* W p (m+1) K)
    (hk : ((algebraMap K R).comp W.base).comp k = φ.comp c)
    (b : ℝ) (hb : 1 ≤ b) (hdeg : ∀ i, ((w.P i).totalDegree : ℝ) ≤ b)
    (s' : Finset R) (h : ∀ x ∈ s, φ x ∈ s') (D : ℕ) :
    ∃ ls : List (Module.End R (PosPoly I m R)),
      ls.length ≤ w.ls.length + 1 ∧
      (∀ l ∈ ls, Move K s' p D (moveCost b) l) ∧
      ∀ (f) {A : Type} [CommRing A] [Algebra K A] (H : R →ₐ[K] A)
        (r : T →+* W p (m+1) A),
        (∀ x, H (φ x) = W.base (r x)) →
        (∀ a, W.map (algebraMap K A) (k a) = r (c a)) →
        W.base (r j) ^ D *
            eval₂Hom H.toRingHom (fun (i, n) => (r (t i)).slot n.succ) (ls.prod f) =
          eval₂Hom H.toRingHom (fun (i, n) =>
            (W.teich (W.base (r (g i))) * r (y i)).slot n.succ) f := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := CharP.of_ringHom_of_ne_zero (algebraMap K R) p hp
  let u : I → W p (m+1) (PosPoly I m R) :=
    fun i => ⟨Fin.cases (C (φ (t i))) (fun n => X (i, n))⟩
  have uz (i : I) : W.base (u i) = C (φ (t i)) := by simp [u, W.base_apply]
  have us (i : I) (n : Fin m) : (u i).slot n.succ = X (i, n) := by simp [u]
  have : CharP (PosPoly I m R) p := CharP.of_ringHom_of_ne_zero (C.comp (algebraMap K R)) p hp
  obtain ⟨v, hv⟩ := (w.unique (C.comp φ) ((W.map (C.comp (algebraMap K R))).comp k) (by
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, W.base_apply, W.slot_map]
    exact congrArg C (DFunLike.congr_fun hk a)) u (funext uz)).exists
  obtain ⟨ls, hl, hm, he⟩ := w.gate lemma_imp φ k hk u v uz us hv b hb hdeg s'
    (fun x hx => cost_mono hb (gen_mem_cost (h x hx))) D
  refine ⟨ls, hl, hm, ?_⟩
  intro f A _ _ H r hr hc
  rcases subsingleton_or_nontrivial A with hs|hnt
  · exact Subsingleton.elim _ _
  have := CharP.of_ringHom_of_ne_zero (algebraMap K A) p hp
  let sp : PosPoly I m R →+* A :=
    eval₂Hom H.toRingHom (fun (i, n) => (r (t i)).slot n.succ)
  have spC (x : R) : sp (C x) = H x := eval₂Hom_C ..

  have sv (i) : W.map sp (v i) = r (y i) := by
    refine congrFun (w.specialize hv sp r ?_ ?_ ?_) i
    · apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, spC, hr]
    · apply RingHom.ext
      intro a
      apply W.ext; intro n
      simp only [RingHom.comp_apply, ← hc, W.slot_map, spC, AlgHom.commutes]
    · funext i
      apply W.ext; intro n
      rw [Function.comp_apply, Function.comp_apply, W.slot_map]
      cases n using Fin.cases with
      | zero => rw [← W.base_apply, uz, spC, hr, W.base_apply]
      | succ n => rw [us]; exact eval₂Hom_X' ..
  change _ * sp _ = _
  rw [← hr j, ← map_pow, ← spC, ← map_mul]
  specialize he f
  rw [← RingHom.map_det, w.det] at he
  rw [← he]
  rw [aeval_def, eval₂_comp_left, show sp.comp (algebraMap R _) = H.toRingHom from
    RingHom.ext spC]
  apply congrArg (fun z => eval₂ H.toRingHom z f)
  funext ⟨i, n⟩
  dsimp only [Function.comp_apply]
  rw [map_mul, spC, map_pow, hr, W.slot_teich_mul, ← W.slot_map, sv, Fin.val_succ]

end Wire
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_FiberBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero' _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Path count applied at all positive-characteristic fibers. There is no
additional good-reduction requirement left here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open MvPolynomial Jacobian Jacobian.Count OAI.NumberTheory.ABC.Witt

variable {σ I : Type}

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]


variable {Λ T A : Type} [CommRing Λ] [CommRing T] [Fintype I]
variable {p m : ℕ} [Fact p.Prime]


open scoped TensorProduct in
private lemma universal (c : Λ →+* T) (k : Λ →+* W p (m+1) K) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (φ : T →+* R),
      ((algebraMap K R).comp W.base).comp k = φ.comp c ∧
      ∀ {S : Type} [CommRing S] [Algebra K S] (r : T →+* W p (m+1) S),
        (∀ x, W.map (algebraMap K S) (k x) = r (c x)) →
        ∃ H : R →ₐ[K] S, ∀ x, H (φ x) = W.base (r x) := by
  let := c.toAlgebra
  let := (W.base.comp k).toAlgebra
  let f : T →ₐ[Λ] K ⊗[Λ] T := Algebra.TensorProduct.includeRight
  refine ⟨_, inferInstance, inferInstance, f.toRingHom, RingHom.ext fun x => ?_, ?_⟩
  · exact (IsScalarTower.algebraMap_apply Λ K _ x).symm.trans (f.commutes x).symm
  · intro S _ _ r hr
    let := ((algebraMap K S).comp (algebraMap Λ K)).toAlgebra
    have : IsScalarTower Λ K S := IsScalarTower.of_algebraMap_eq' rfl
    have hc (x : Λ) : W.base (r (c x)) = algebraMap Λ S x := by
      rw [← hr, W.base_apply, W.slot_map]
      rfl
    let g : T →ₐ[Λ] S := { W.base.comp r with commutes' := hc }
    refine ⟨Algebra.TensorProduct.lift (Algebra.ofId K S) g (fun _ _ => Commute.all ..), ?_⟩
    intro x
    change _ = g x
    simp [f]


omit [Fact p.Prime] in
private lemma cost {Q : MvPolynomial (Mixed σ I m) K} {B D : ℕ} {δ : ℝ}
    (hδ : B * δ ≤ 1) (hb : Deg baseW (δ * D) Q)
    (hs : Deg (slotW p) (2 * Fintype.card I * D) Q)
    (d) (hd : d ∈ Q.support) :
    B * Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0)) d ≤ D ∧
    Finsupp.weight (Sum.elim (fun _ => 0) (fun r => p ^ r.2.val)) d ≤ (2*Fintype.card I+1)*D := by
  have cast (v : Mixed σ I m → ℕ) (w : Mixed σ I m → ℝ) (h : ∀ i, (v i : ℝ) = w i) :
      (Finsupp.weight v d : ℝ) = Finsupp.weight w d := by
    simp [Finsupp.weight_apply, Finsupp.sum, h]
  constructor
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, cast _ baseW (by rintro (_|_) <;> simp [baseW])]
    refine (mul_le_mul_of_nonneg_left (hb d hd) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hδ
  · refine le_trans ?_ (Nat.mul_le_mul_right D (Nat.le_succ _))
    apply (Nat.cast_le (α := ℝ)).mp
    rw [cast _ (slotW p) (by rintro (_|_) <;> simp [slotW, wt])]
    push_cast
    exact hs d hd


variable [Fintype σ] [DecidableEq I] [Fintype A]

open Filter in
lemma uniform (count : LongJets') (imp : ImplicitWittTransition)
    (c : Λ →+* T) (gen : σ → T) (t : I → σ) (y g : A → I → T) (j : A → T)
    (tab : Table c (Set.range gen) (gen ∘ t))
    (w : ∀ a, Wire c (Set.range gen) (gen ∘ t) (y a) (g a) (j a))
    (B : ℕ) :
    ∃ m, 0 < m ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
        (k : Λ →+* W p (m+1) K),
        ∃ P Q, Fiber c gen (gen ∘ t) y g j k B (n*p^m) P Q := by
  obtain ⟨δ, hδ, hδ', hδB⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ B * δ ≤ 1 :=
    ⟨(B+1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by simp),
      by rw [← div_eq_mul_inv, div_le_one (by positivity)]; simp⟩
  obtain ⟨b, hb, hdeg⟩ : ∃ b : ℝ, 1 ≤ b ∧ ∀ a i, (((w a).P i).totalDegree : ℝ) ≤ b := by
    obtain ⟨b, hb⟩ := Finite.exists_le (fun (a, i) => (((w a).P i).totalDegree : ℝ))
    exact ⟨max 1 b, le_max_left .., fun a i => (hb (a, i)).trans (le_max_right ..)⟩

  obtain ⟨L, hLσ, hLA, hLt, hLC, hlen⟩ :
      ∃ L, Fintype.card σ ≤ L ∧ Fintype.card A ≤ L ∧
        Fintype.card tab.J ≤ L+1 ∧ tab.C ≤ L+1 ∧
        ∀ a, (w a).ls.length + 1 ≤ L := by
    obtain ⟨l, h⟩ := Finite.exists_le (fun a => (w a).ls.length + 1)
    exact ⟨Fintype.card σ + Fintype.card A + Fintype.card tab.J + tab.C + l,
      by omega, by omega, by omega, by omega, fun a => (h a).trans (Nat.le_add_left ..)⟩
  have hb' := zero_le_one.trans hb
  obtain ⟨m₀, hm₀⟩ := count I L (moveCost b) (by unfold moveCost; positivity) δ hδ
  obtain ⟨m, hmpos, hm⟩ : ∃ m, 0 < m ∧ m₀ ≤ m := ⟨_, Nat.succ_pos _, Nat.le_succ _⟩
  obtain ⟨n₀, hscale⟩ := hm₀ m hm
  refine ⟨m, hmpos, ?_⟩
  clear hm₀
  filter_upwards [eventually_ge_atTop n₀] with n hn
  intro K _ p _ _ k
  obtain ⟨R, _, _, φ, hk, univ⟩ := universal c k
  rcases subsingleton_or_nontrivial R with hs|hnt
  · refine ⟨1, fun _ => 0, one_ne_zero, Deg.one (by positivity), by simp, ?_⟩
    intro S _ _ r hr a
    obtain ⟨H, _⟩ := univ r hr
    have := H.toRingHom.codomain_trivial
    exact Subsingleton.elim _ _

  let D := n*p^m
  specialize hscale n p hn (Fact.out : p.Prime).pos
  rw [show (n : ℝ) * (p : ℝ)^m = (D : ℝ) by simp [D]] at hscale
  choose ls hl hm he using fun a => (w a).path imp φ k hk b hb (hdeg a)
    (frange (φ ∘ gen)) (by rintro _ ⟨x, rfl⟩; rw [mem_frange]; exact ⟨x, rfl⟩) D
  obtain ⟨f, hne, hf, h⟩ := hscale K (frange (φ ∘ gen)) ((card_frange _).trans hLσ)
    (frange (φ ∘ gen ∘ t))
    (by intro x; rw [mem_frange, mem_frange]; rintro ⟨i, rfl⟩; exact ⟨t i, rfl⟩)
    ⟨tab.C, hLC, fun n =>
      (tab.ratio φ (W.base.comp k) hk.symm _ (by rw [coe_frange, Set.range_comp]) n).trans
        (Nat.mul_le_mul_right _ hLt)⟩
    hLA ls (fun a => (hl a).trans (hlen a)) hm
  choose G hG hG' using h
  obtain ⟨P, hP, hdeg, eP⟩ := pilot (Nat.cast_nonneg _) hδ.le hδ' _ hne hf
  choose Q hb hs eQ using fun a => mixed (Nat.cast_nonneg _) hδ.le hδ' _ (hG a)
  refine ⟨P, Q, hP, ?_, fun a => cost hδB (hb a) (hs a), ?_⟩
  · change Deg _ (↑(_ * D)) _
    push_cast
    exact hdeg
  · intro S _ _ r hr a
    obtain ⟨H, hH⟩ := univ r hr
    rw [waeval, eP H _ (fun i => (hH _).symm),
        eQ a H, ← hG' a]
    · exact he a (G a) H r hH hr
    · exact funext fun x => (hH _).symm

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_Projection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ExtensionDatum.mk_red
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Passing the Witt high-index projection to arbitrary extension domains,
and then through the ultraproduct. -/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open scoped Classical

variable {I k : Type} [Field k]

private lemma project_extend [IsAlgClosed k] [Finite I] {p s : ℕ} [Fact p.Prime] [NeZero s]
    {f : WP I s k} {q : MvPolynomial I k} {N : ℕ}
    (h : ∀ z : I → W p s k, Low (wt p) N (shift z f) →
      eval (fun i => W.base (z i)) q = 0)
    {R : Type} [CommRing R] [IsDomain R] [Algebra k R] (z : I → W p s R)
    (hz : aeval (fun i => W.base (z i)) q ≠ 0) :
    ∃ a : I → W p s k, ∃ d : ℕ, d < N ∧ waeval z ((move f a).coeff d) ≠ 0 := by
  by_contra! he
  suffices rename (fun i => (i, 0)) q ∈ RingHom.ker (waeval z) by
    rw [RingHom.mem_ker, waeval, aeval_rename] at this
    exact hz this
  rw [← (RingHom.ker_isPrime _).radical, ← vanishingIdeal_zeroLocus_eq_radical (K := k)]
  refine mem_vanishingIdeal_iff.mpr fun x hx => ?_
  let y : I → W p s k := fun i => ⟨fun j => x (i, j)⟩
  rw [aeval_rename, aeval_eq_eval]
  apply h y
  refine low_of_move_eq_zero _ _ _ fun a d hd => ?_
  have : waeval y = (aeval x : WP I s k →ₐ[k] k) := by
    simp [waeval, y]
  rw [this]
  exact hx _ (RingHom.mem_ker.mpr (he a d hd))

private lemma descendRelation {G L H J : Type} [Field G] [Field L] [Field H]
    [Algebra k G] [Algebra k L] [Algebra L H] [Fintype J]
    (e : G →+* H)
    (he : ∀ x, e (algebraMap k G x) = algebraMap L H (algebraMap k L x))
    (he' : ∀ (β : Type) (y : β → G), LinearIndependent k y → LinearIndependent L (e ∘ y))
    (f : L →ₗ[k] k) (x : J → G) (c : J → L)
    (h : ∑ j, c j • e (x j) = 0) :
    ∑ j, f (c j) • x j = 0 := by
  let S := Submodule.span k (Set.range x)
  let : Module.Finite k S := Module.Finite.span_of_finite k (Set.finite_range x)
  let b := Module.Free.chooseBasis k S
  let a j := b.repr ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hx j : x j = ∑ i, (a j i) • (b i : G) := by
    simpa only [map_sum, map_smul] using!
      congrArg S.subtype (b.sum_repr ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩).symm
  have hs (r : k) (x : G) : e (r • x) = algebraMap k L r • e x := by
    simp only [Algebra.smul_def, map_mul, he]
  simp_rw [hx, map_sum, hs, Finset.smul_sum, ← smul_assoc,
    smul_eq_mul, mul_comm (c _), ← Algebra.smul_def] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.sum_smul] at h
  have hs' := he' _ _ (b.linearIndependent.map' S.subtype S.ker_subtype)
  have hs'' : ∀ i, ∑ j, a j i • c j = 0 :=
    Fintype.linearIndependent_iff.mp hs' (fun i => ∑ j, a j i • c j) h
  simp_rw [hx, Finset.smul_sum, ← smul_assoc, smul_eq_mul, mul_comm (f _),
    ← smul_eq_mul, ← map_smul f]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← map_sum f, hs'', map_zero, zero_smul]
  rw [Finset.sum_const_zero]

variable {U : UltraDatum k}

-- A bounded-degree ultraproduct exclusion polynomial has finitely many coefficients.
-- Contract along a linear functional nonzero on one of them; any relation it
-- tests persists under contraction by linear disjointness (descendRelation).

private lemma contractPoly [Finite I] {q : ∀ i, MvPolynomial I (U.k' i)} {d : ℕ}
    (h : ∀ᶠ i in U.u, q i ≠ 0 ∧ (q i).totalDegree ≤ d) :
    ∃ q₀ : MvPolynomial I k, q₀ ≠ 0 ∧
      ∀ (G : Type) [Field G] [Algebra k G] (E : ExtensionDatum U G),
        E.Independent → ∀ x : I → G, aeval x q₀ ≠ 0 →
          ∀ᶠ i in U.u, aeval (E.red i ∘ x) (q i) ≠ 0 := by
  let := U.incl.toAlgebra
  let M := (Finsupp.finite_of_degree_le (σ := I) d).toFinset
  have hrep : ∀ᶠ i in U.u, q i = ∑ j : M, monomial (j : I →₀ ℕ) (coeff j (q i)) := by
    filter_upwards [h] with i hi
    rw [← Finset.attach_eq_univ, Finset.sum_attach M (fun s => monomial s (coeff s (q i)))]
    exact (as_sum _).trans (Finset.sum_subset
      (fun s hs => Set.Finite.mem_toFinset _ |>.mpr <| (le_totalDegree hs).trans hi.2)
      (fun s _ hs => by simp [notMem_support_iff.mp hs]))
  let c (j : ↥M) := Ultrafield.mk (u := U.u) (fun i => coeff j (q i))
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! he
    simp only [c, Ultrafield.mk_eq_zero, ← eventually_all] at he
    obtain ⟨i, hi, hre, hzero⟩ := (h.and (hrep.and he)).exists
    exact hi.1 (by simpa [hzero] using hre)
  obtain ⟨f, hf⟩ : ∃ f : Ultrafield U.u U.k' →ₗ[k] k, f (c j) ≠ 0 := by
    let b := Module.Free.chooseBasis k (Ultrafield U.u U.k')
    by_contra! he
    exact hj <| b.repr.injective (by ext l; simpa only [map_zero, Finsupp.coe_zero,
      Pi.zero_apply, ← Module.Basis.coord_apply] using! he (b.coord l))
  refine ⟨∑ j : M, monomial (j : I →₀ ℕ) (f (c j)), ?_, ?_⟩
  · intro he
    apply hf
    simpa [coeff_sum, coeff_monomial, Subtype.val_inj] using
      congrArg (coeff j.val) he
  intro G _ _ E hind x hx
  by_contra! hz
  apply hx
  let := (Ultrafield.map (u := U.u) (fun i => algebraMap (U.k' i) (E.G' i))).toAlgebra
  simp only [map_sum, aeval_monomial, ← Algebra.smul_def]
  refine descendRelation (k := k) E.incl E.commutes hind f _ c ?_
  have he (i : I) : E.incl (x i) = Ultrafield.mk (fun j => E.red j (x i)) :=
    (Ultrafield.mk_rep _).symm
  simp only [Algebra.smul_def, c, RingHom.algebraMap_toAlgebra, Ultrafield.map_mk,
    Finsupp.prod, map_prod, map_pow, he]
  simp only [← map_pow, ← map_prod, ← map_mul, ← map_sum, Ultrafield.mk_eq_zero]
  filter_upwards [hz, hrep] with i hi hr
  rw [hr] at hi
  simpa only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply,
    map_sum, aeval_monomial, Finsupp.prod, Function.comp_apply] using hi

lemma evChoose {α : Type*} {β : α → Type*} [∀ i, Nonempty (β i)] {l : Filter α}
    {P : ∀ i, β i → Prop} (h : ∀ᶠ i in l, ∃ x, P i x) :
    ∃ f : ∀ i, β i, ∀ᶠ i in l, P i (f i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

lemma exists_indexException (hproj : OAI.NumberTheory.ABC.Zero.Projection) [Fintype I]
    {m C : ℕ} {P : ∀ i, WP I (m+1) (U.k' i)}
    (hn : ∀ᶠ i in U.u, P i ≠ 0)
    (hd : ∀ᶠ i in U.u, Deg (wt (U.p i)) (↑(C * U.p i ^ m)) (P i)) :
    Nonempty (IndexException U m P) := by
  obtain ⟨q', hq⟩ := evChoose
    ((((U.large.eventually (hproj (m+1) I C)).and (hn.and hd))).mono
      fun i h => h.1 (P i) h.2.1 (by simpa using h.2.2))
  obtain ⟨q, hne, hav⟩ := contractPoly (hq.mono fun _ h => ⟨h.1, h.2.1⟩)
  refine ⟨⟨q, hne, q', fun E hind => hav _ E hind, ?_⟩⟩
  filter_upwards [hq] with i hi
  intro R _ _ _ z
  exact project_extend (fun z hz => hi.2.2 z (by simpa using hz)) z

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_SpreadingOut
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Spreading: choose data over finitely generated rings so that all identities
can be transferred simply by applying ring homomorphisms. The list of
functions in the certificate is chosen here and will not change as jet
length and scale vary.

* `spread_table` secures `Table` by enlarging the list in F (closing
  for the multiplication table with a common denominator cleared)
  and then taking the list of scalars in k sufficiently large.
* `spread_frame` secures `Wire` whenever both lists are sufficiently
  large. This spreads simple equations and their derivative data,
  as well as Gaussian elimination (`Jacobian.factor_spread`).
* `prepare` combines these by eventuality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open Filter hiding map
open MvPolynomial KaehlerDifferential

variable {I k F A : Type} [Fintype I] [Field k] [Field F] [Algebra k F]

private lemma contains {J V : Type} [Finite J] (v : J → V) :
    ∀ᶠ S : Finset V in atTop, ∀ i, v i ∈ S := by
  classical
  rw [eventually_all]
  exact fun i => (eventually_ge_atTop {v i}).mono fun _ h => h (by simp)


private lemma spread_poly {J : Type} (P : MvPolynomial J k) :
    ∀ᶠ D : Finset k in atTop, ∀ {Λ : Type} [CommRing Λ] (ρ : Λ →+* k),
      ↑D ⊆ Set.range ρ → ∃ Q, map ρ Q = P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop ({a} : Finset k)] with D hd Λ _ ρ h
    obtain ⟨x, rfl⟩ := h (hd (Finset.mem_singleton_self a))
    exact ⟨C x, map_C ..⟩
  | add _ _ ha hb =>
    filter_upwards [ha, hb] with D ha hb Λ _ ρ h
    obtain ⟨a, rfl⟩ := ha ρ h
    obtain ⟨b, rfl⟩ := hb ρ h
    exact ⟨_, map_add _ a b⟩
  | mul_X _ i ha =>
    filter_upwards [ha] with D ha Λ _ ρ h
    obtain ⟨a, rfl⟩ := ha ρ h
    exact ⟨a * X i, by rw [map_mul, map_X]⟩

private lemma descend {Λ T J : Type} [CommRing Λ] [CommRing T]
    (ρ : Λ →+* k) (φ : T →+* F) (c : Λ →+* T)
    (hc : φ.comp c = (algebraMap k F).comp ρ)
    (x : J → T) (p : MvPolynomial J Λ) :
    φ (eval₂Hom c x p) = aeval (φ ∘ x) (map ρ p) := by
  rw [map_eval₂Hom, hc, aeval_def, eval₂_map]
  rfl

/-! Multiplication table. -/


/-- Enlarge to a list spanning a finite algebra. -/
private lemma span_algebra [Algebra.IsAlgebraic k F] (S : Finset F) :
    ∃ V : Finset F, S ⊆ V ∧ 1 ∈ V ∧ ∀ i j : ↥V, ∃ c : ↥V → k,
      (i : F) * (j : F) = ∑ l, algebraMap k F (c l) * (l : F) := by
  classical
  let B := Algebra.adjoin k (S : Set F)
  obtain ⟨u, hu⟩ : B.toSubmodule.FG :=
    fg_adjoin_of_finite S.finite_toSet (fun x _ => Algebra.IsIntegral.isIntegral x)
  let V := insert 1 (S ∪ u)
  refine ⟨V, fun _ hi => Finset.mem_insert_of_mem (Finset.mem_union_left _ hi),
       Finset.mem_insert_self .., fun i j => ?_⟩
  have hv : ↑V ⊆ (B : Set F) := by
    rw [Finset.coe_insert, Finset.coe_union]
    refine Set.insert_subset (B.one_mem) (Set.union_subset Algebra.subset_adjoin ?_)
    exact Submodule.span_le.mp hu.le
  have hp : (i : F) * (j : F) ∈ Submodule.span k (Set.range (Subtype.val : ↥V → F)) := by
    have incl : (u : Set F) ⊆ V :=
      fun _ hi => Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)
    rw [Subtype.range_val]
    apply Submodule.span_mono incl
    rw [hu]
    exact B.mul_mem (hv i.2) (hv j.2)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
  exact ⟨c, by simpa [Algebra.smul_def] using hc.symm⟩


omit [Fintype I] in
open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma common_denom {J : Type} [Finite J] (t : I → F)
    (u : J → IntermediateField.adjoin k (Set.range t)) :
    ∃ z : F, ∀ i, ∃ P : MvPolynomial I k, (u i : F) = z * aeval t P := by
  let B := Algebra.adjoin k (Set.range t)
  let K := IntermediateField.adjoin k (Set.range t)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ↥B) u
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv'.mp
    (IsLocalization.map_units (S := ↥K) (M := nonZeroDivisors ↥B) d)

  refine ⟨z, fun i => ?_⟩
  obtain ⟨x, hx⟩ := hd i
  rw [Algebra.smul_def] at hx
  have hm : (x : F) ∈ (aeval (R := k) t).range := by
    rw [aeval_range]
    exact x.2
  obtain ⟨P, hP⟩ := hm
  refine ⟨P, ?_⟩
  change aeval t P = _ at hP
  rw [hP]
  change (u i : F) = ((z * algebraMap B K x : K) : F)
  rw [hx, ← mul_assoc, hz, one_mul]


omit [Fintype I] in
private lemma field_table {t : I → F} (ht : IsTranscendenceBasis k t) (S₀ : Finset F) :
    ∃ S, S₀ ⊆ S ∧ ∃ z ∈ S, ∃ V : Finset F, V ⊆ S ∧ 1 ∈ V ∧
    ∀ x : ↥S, ∀ i : ↥V, ∃ P : ↥V → MvPolynomial I k,
      (x : F) * (i : F) = z * ∑ j, aeval t (P j) * (j : F) := by
  classical
  have := ht.isAlgebraic_field
  obtain ⟨V, hV, h1, h⟩ := span_algebra (k := ↥(IntermediateField.adjoin k (Set.range t))) S₀
  choose u hu using h
  obtain ⟨z, hz⟩ := common_denom t (fun (x, i, j) => u x i j)
  let S := insert z V
  refine ⟨S, hV.trans (Finset.subset_insert ..), z, Finset.mem_insert_self ..,
    V, Finset.subset_insert .., h1, ?_⟩
  rintro ⟨x, hx⟩ i
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact ⟨(fun j => if j = i then 1 else 0), by simp [apply_ite, ite_mul]⟩
  let a : ↥V := ⟨x, h⟩
  choose P hP using fun j => hz (a, i, j)
  refine ⟨P, (hu a i).trans ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← hP]; rfl

omit [Fintype I] in
private lemma spread_table {t : I → F} (ht : IsTranscendenceBasis k t) (S₀ : Finset F) :
    ∃ S : Finset F, S₀ ⊆ S ∧ ∀ᶠ D : Finset k in atTop,
      ∀ {Λ T : Type} [CommRing Λ] [CommRing T]
        (ρ : Λ →+* k) (φ : T →+* F) (c : Λ →+* T) (s : Set T) (t' : I → T),
        φ.comp c = (algebraMap k F).comp ρ →
        ↑D ⊆ Set.range ρ → φ '' s = S → Function.Injective φ → φ ∘ t' = t →
          Nonempty (Table c s t') := by
  classical
  obtain ⟨S, hS, z, hz, V, hV, h1, h⟩ := field_table ht S₀
  choose P hP using h
  refine ⟨S, hS, ?_⟩
  filter_upwards [eventually_all.mpr fun x => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => spread_poly (P x i j)] with D hD
  intro Λ T _ _ ρ φ c s t' hc hd hs inj ht'
  choose Q hQ using fun x i j => hD x i j ρ hd
  choose v _ hv using fun i : ↥V => hs.ge (hV i.2)
  obtain ⟨z', _, hz'⟩ : z ∈ φ '' s := hs.symm ▸ hz

  obtain ⟨C, hC⟩ := Finite.exists_le (fun (x, i, j) => (Q x i j).totalDegree)
  refine ⟨{ J := ↥V
            v := v
            one := ⟨⟨1, h1⟩, inj ((hv _).trans (map_one φ).symm)⟩
            z := z'
            C := C
            step := ?_ }⟩
  intro x hx i
  have mem : φ x ∈ S := by
    rcases hx with rfl | h
    · rw [map_one]; exact hV h1
    · exact hs.le ⟨x, h, rfl⟩
  let a : ↥S := ⟨φ x, mem⟩
  refine ⟨Q a i, fun j => hC (a, i, j), inj ?_⟩
  simp only [map_mul, map_sum, hz', hv, descend ρ φ c hc, hQ, ht']
  exact hP a i

/-! Preparing a frame. -/

variable [DecidableEq I]

private lemma two_term (U : TargetData k F I A) (x : F) (i : I)
    (P : MvPolynomial (Option I) k) :
    let e := aeval (R := k) (Option.elim' x U.t)
    U.b.coord i (D k F (e P)) =
      e (pderiv (some i) P) + e (pderiv none P) * U.b.coord i (D k F x) := by
  dsimp only
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ hp hq => simp only [map_add, hp, hq] <;> ring
  | mul_X _ j hp =>
    simp only [map_mul, Derivation.leibniz, map_add, map_smul, smul_eq_mul, hp, aeval_X]
    cases j with
    | none => simp <;> ring
    | some r =>
      rcases eq_or_ne r i with rfl|h <;>
        simp [← U.hb, *] <;> ring


private lemma spread_frame [CharZero F] (U : TargetData k F I A)
    (ht : IsTranscendenceBasis k U.t) (a : A) :
    ∀ᶠ S : Finset F in atTop, ∀ᶠ D : Finset k in atTop,
      ∀ {Λ T : Type} [CommRing Λ] [CommRing T]
        (ρ : Λ →+* k) (φ : T →+* F) (c : Λ →+* T) (s : Set T)
        (t y g : I → T) (j : T),
        φ.comp c = (algebraMap k F).comp ρ →
        ↑D ⊆ Set.range ρ → φ '' s = S → Function.Injective φ →
        φ ∘ t = U.t → φ ∘ y = U.f a → (∀ i, φ (g i) = (U.f a i)⁻¹) → φ j = U.jac a →
          Nonempty (Wire c s t y g j) := by
  classical
  choose P eq ne using fun i => simple_equation ht (U.f a i)
  let l i := (aeval (Option.elim' (U.f a i) U.t) (pderiv none (P i)))⁻¹
  let b i r := U.b.coord r (D k F (U.f a i))
  let M := Matrix.of fun i r => b i r / U.f a i
  obtain ⟨f, _, fact⟩ := Jacobian.factor_spread M (U.hne a)
  filter_upwards [eventually_ge_atTop f, contains U.t, contains (U.f a),
    contains (fun i => (U.f a i)⁻¹), contains l, contains (Function.uncurry b),
    contains (Function.uncurry (M⁻¹ : Matrix I I F))] with S hfactor htS hyS hgS hlS hbS hnS
  filter_upwards [eventually_all.mpr fun i => spread_poly (P i)] with d hd
  intro Λ T _ _ ρ φ c s t y g j hc hρ hs inj ht hy hg hj

  choose Q eQ using fun i => hd i ρ hρ
  choose L hL eL using fun i => hs.ge (hlS i)
  choose B hB eB using fun i r => hs.ge (hbS (i, r))
  choose N hN eN using fun i r => hs.ge (hnS (i, r))
  change ∀ i r, φ (B i r) = b i r at eB
  obtain ⟨ls, -, eM, hls⟩ := fact φ inj s (fun _ hx => hs.ge (hfactor hx))
  have pt (i) : φ ∘ Option.elim' (y i) t = Option.elim' (U.f a i) U.t := by
    funext r; cases r with
    | none => exact congrFun hy i
    | some r => exact congrFun ht r
  refine ⟨{
    P := Q
    eq_zero := ?_
    L := L
    d_none := ?_
    B := B
    d_some := ?_
    M := ls.prod
    entry := ?_
    det := ?_
    N := Matrix.of N
    right_inv := ?_
    ls := ls
    prod := rfl
    small := hls
    contains := ?_
    mat_mem := fun i r => ⟨hB i r, hN i r⟩
  }⟩
  · intro i
    apply inj
    rw [descend ρ φ c hc, pt, eQ, eq, map_zero]
  · intro i
    apply inj
    rw [map_mul, eL, descend ρ φ c hc, pt, ← pderiv_map, eQ, map_one]
    exact inv_mul_cancel₀ (ne i)
  · intro i r
    apply inj
    rw [map_mul, eL, descend ρ φ c hc, pt, ← pderiv_map, eQ, map_neg, eB]
    have h := two_term U (U.f a i) r (P i)
    dsimp only at h
    rw [eq, map_zero, map_zero] at h
    rw [eq_neg_of_add_eq_zero_left h.symm, mul_neg, ← mul_assoc,
      show l i * _ = 1 from inv_mul_cancel₀ (ne i), one_mul]
  · intro i r
    apply inj
    rw [map_mul, hg, eB]
    change φ.mapMatrix ls.prod i r = _
    rw [eM]
    exact div_eq_inv_mul ..
  · apply inj
    rw [RingHom.map_det, eM, hj]
    rfl
  · have hN' : φ.mapMatrix (Matrix.of N) = M⁻¹ := Matrix.ext fun i r => eN i r
    have e : φ.mapMatrix (ls.prod * Matrix.of N) = φ.mapMatrix 1 := by
      rw [map_mul, map_one, eM, hN']
      exact Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (U.hne a))
    exact Matrix.ext fun i r => inj (congrArg (fun m => m i r) e)
  · have sub {x : T} (h : φ x ∈ S) : x ∈ s := by
      obtain ⟨x', hx', e⟩ := hs.ge h
      exact inj e ▸ hx'
    intro i
    have ht' : φ (t i) = _ := congrFun ht i
    have hy' : φ (y i) = _ := congrFun hy i
    exact ⟨sub (ht'.symm ▸ htS i), sub (hy'.symm ▸ hyS i),
      sub ((hg i).symm ▸ hgS i), hL i⟩

/-! Assembly. -/

private lemma models (S : Finset F) (d : Finset k) :
    ∃ (Λ : Subalgebra ℤ k) (T : Subalgebra ℤ F) (c : Λ →+* T) (gen : ↥S → T),
      Algebra.FiniteType ℤ Λ ∧ Algebra.FiniteType ℤ T ∧
      (T : Set F) ⊆ Algebra.adjoin k (S : Set F) ∧
      (∀ x, (c x : F) = algebraMap k F x) ∧
      (∀ x, (gen x : F) = x) ∧ (d : Set k) ⊆ Set.range (Subtype.val : Λ → k) := by
  let i := IsScalarTower.toAlgHom ℤ k F
  let Λ := Algebra.adjoin ℤ (d : Set k)
  let T := Algebra.adjoin ℤ ((S : Set F) ∪ i '' d)
  have h : Λ ≤ T.comap i := Algebra.adjoin_le (fun x hx =>
    Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
  refine ⟨Λ, T, ((i.comp Λ.val).codRestrict T (fun x => h x.2)).toRingHom,
    fun x => ⟨x, Algebra.subset_adjoin (Or.inl x.2)⟩,
    Algebra.FiniteType.adjoin_of_finite d.finite_toSet,
    Algebra.FiniteType.adjoin_of_finite (S.finite_toSet.union (d.finite_toSet.image i)),
    ?_, fun _ => rfl, fun _ => rfl, fun x hx => ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩⟩
  change T ≤ (Algebra.adjoin k (S : Set F)).restrictScalars ℤ
  apply Algebra.adjoin_le
  change _ ⊆ (Algebra.adjoin k (S : Set F) : Set F)
  rintro x (hx | ⟨y, _, rfl⟩)
  · exact Algebra.subset_adjoin hx
  · exact Subalgebra.algebraMap_mem (Algebra.adjoin k (S : Set F)) y

/-- The spread data needed for all lengths and scales. -/
lemma prepare [CharZero k] [Fintype A] (U : TargetData k F I A) :
    ∃ (S : Finset F), Covers U S ∧
    ∃ (Λ : Subalgebra ℤ k) (T : Subalgebra ℤ F) (c : Λ →+* T) (gen : ↥S → T)
      (t : I → ↥S) (y g : A → I → ↥S) (j : A → ↥S),
      Algebra.FiniteType ℤ Λ ∧ Algebra.FiniteType ℤ T ∧
      (T : Set F) ⊆ Algebra.adjoin k (S : Set F) ∧
      (∀ x, (c x : F) = algebraMap k F x) ∧
      (∀ x, (gen x : F) = x) ∧
      (∀ i, (t i : F) = U.t i) ∧ (∀ a i, (y a i : F) = U.f a i) ∧
      (∀ a i, (g a i : F) = (U.f a i)⁻¹) ∧ (∀ a, (j a : F) = U.jac a) ∧
      Nonempty (Table c (Set.range gen) (gen ∘ t)) ∧
      ∀ a, Nonempty (Wire c (Set.range gen) (gen ∘ t) (gen ∘ y a) (gen ∘ g a) (gen (j a))) := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have ht : IsTranscendenceBasis k U.t := by
    rw [OAI.NumberTheory.Transcendence.Fields.tb_iff_li_span, ← show ⇑U.b = D k F ∘ U.t from funext U.hb]
    exact ⟨U.b.linearIndependent, U.b.span_eq⟩
  have hc : ∀ᶠ S : Finset F in atTop, Covers U S := by
    filter_upwards [contains U.t, contains (Function.uncurry U.f),
      contains (fun (a, i) => (U.f a i)⁻¹), contains U.jac, contains (fun a => (U.jac a)⁻¹)]
      with S h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, fun a i => h₂ (a, i), fun a i => h₃ (a, i), h₄, h₅⟩
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    (hc.and (eventually_all.mpr (spread_frame U ht)))
  obtain ⟨S, le, hT⟩ := spread_table ht S₀
  obtain ⟨hc, he⟩ := hS₀ S le
  obtain ⟨d, hT, he⟩ := (hT.and (eventually_all.mpr he)).exists
  obtain ⟨Λ, T, c, gen, hΛ, hTf, hsub, hc', hg, hd⟩ := models S d
  refine ⟨S, hc, Λ, T, c, gen, fun i => ⟨_, hc.pilot i⟩, fun a i => ⟨_, hc.chart a i⟩,
    fun a i => ⟨_, hc.inv a i⟩, fun a => ⟨_, hc.jac a⟩, hΛ, hTf, hsub, hc', hg,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩

  let ρ := Λ.val.toRingHom
  let φ := T.val.toRingHom
  have heq : φ.comp c = (algebraMap k F).comp ρ := RingHom.ext hc'
  have hs : φ '' Set.range gen = S := by
    rw [← Set.range_comp, show φ ∘ gen = Subtype.val from funext hg, Subtype.range_val]
  constructor
  · exact hT ρ φ _ _ _ heq hd hs Subtype.val_injective (funext fun _ => hg _)
  · intro a
    exact he a ρ φ _ _ _ _ _ _ heq hd hs Subtype.val_injective (funext fun _ => hg _)
      (funext fun _ => hg _) (fun _ => hg _) (hg _)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_TwistCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ExtensionDatum.mk_red
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Negative twist certificate with index exception
-/

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial TwistCertificate


/-- Finite-type maps to the ultraproduct are internal on any
specified finite list. -/
private lemma internal {ι T J : Type} [CommRing T] (hT : Algebra.FiniteType ℤ T)
    {u : Ultrafilter ι} {R : ι → Type} [∀ i, CommRing (R i)]
    (φ : T →+* Ultrafield u R) [Finite J] (x : J → T)
    (y : J → ∀ i, R i) (hy : ∀ j, Ultrafield.mk (y j) = φ (x j)) :
    ∀ᶠ i in u, ∃ r : T →+* R i, ∀ j, r (x j) = y j i := by
  obtain ⟨s, f, h⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial).mp
    hT
  let q := f.toRingHom
  let g := eval₂Hom (algebraMap ℤ _) (fun j => (φ (q (X j))).rep)
  have eq : Ultrafield.mk.comp g = φ.comp q := by
    refine ringHom_ext' (Subsingleton.elim ..) (fun j => ?_)
    simp [g]
  obtain ⟨k, hk⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance (RingHom.ker q)
  choose p hp using fun j => h (x j)

  have hzero : ∀ᶠ i in u, ∀ a ∈ k, g a i = 0 := by
    refine (eventually_all_finset _).mpr fun a ha =>
      Ultrafield.mk_eq_zero.mp ((DFunLike.congr_fun eq a).trans ?_)
    have : q a = 0 := hk.le (Ideal.subset_span ha)
    rw [RingHom.comp_apply, this, map_zero]
  have hlabel : ∀ᶠ i in u, ∀ j, g (p j) i = y j i := by
    refine eventually_all.mpr fun j =>
      Ultrafield.mk_eq_mk.mp ((DFunLike.congr_fun eq _).trans ?_)
    rw [hy, ← hp]
    rfl
  filter_upwards [hzero, hlabel] with i hi he
  let r := (Pi.evalRingHom R i).comp g
  have hk' : RingHom.ker q ≤ RingHom.ker r := by
    rw [← hk, Ideal.span_le]
    exact fun a ha => hi a ha
  refine ⟨q.liftOfSurjective h ⟨r, hk'⟩, fun j => ?_⟩
  rw [← hp]
  exact (DFunLike.congr_fun (q.liftOfSurjective_comp h ⟨r, hk'⟩) _).trans (he j)

private lemma ext_on {T R : Type} [CommRing T] [CommRing R]
    (φ ψ : T →+* R) (s : Finset T) (hs : Algebra.adjoin ℤ (s : Set T) = ⊤)
    (eq : ∀ x : ↥s, φ x = ψ x) (x) : φ x = ψ x := by
  have h : φ.toIntAlgHom = ψ.toIntAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hs (fun y hy => eq ⟨y, hy⟩)
  exact DFunLike.congr_fun h x


theorem certTheorem (count : Jacobian.Count.LongJets') (imp : Jacobian.ImplicitWittTransition)
    (proj : OAI.NumberTheory.ABC.Zero.Projection) : TwistCertificateTheorem := by
  intro k F I A _ _ _ _ _ _ _ _ _ _ X
  obtain ⟨S, hS, Λ, T, c, gen, t, y, g, j, hΛ, hT, hsub, hc, hgen, ht, hy, hg, hj, ⟨tab⟩, w⟩ :=
    prepare X
  refine ⟨S, hS, fun B => ?_⟩
  obtain ⟨m, hpos, h⟩ := uniform count imp c gen t _ _ _ tab
    (fun a => Classical.choice (w a)) B
  refine ⟨m, hpos, ?_⟩
  filter_upwards [h] with n hn
  intro U κ
  obtain ⟨d, hd⟩ := hΛ.out
  have hs := internal hΛ (κ.comp Λ.val.toRingHom) (fun x : ↥d => x.val)
    (fun x => (κ x.val).rep) (fun x => Ultrafield.mk_rep _)

  have ev : ∀ᶠ i in U.u, ∃ P Q k',
      Fiber c gen (gen ∘ t) (fun a => gen ∘ y a) (fun a => gen ∘ g a)
        (fun a => gen (j a)) (k' : Λ →+* W (U.p i) (m+1) (U.k' i)) B (n * U.p i ^ m) P Q ∧
      ∀ x : ↥d, k' x.val = (κ x.val).rep i := by
    filter_upwards [hs] with i hi
    obtain ⟨k', hk⟩ := hi
    obtain ⟨P, Q, e⟩ := hn k'
    exact ⟨P, Q, k', e, hk⟩
  obtain ⟨P, ev⟩ := evChoose ev
  obtain ⟨Q, ev⟩ := evChoose ev
  clear h hn hs w tab
  let C := (2 * Fintype.card I + 1) * n
  have hdeg : ∀ᶠ i in U.u, Deg (wt (U.p i)) (↑(C * U.p i ^ m)) (P i) := by
    filter_upwards [ev] with i hi
    dsimp only [C]
    rw [mul_assoc]
    exact hi.choose_spec.1.degree
  obtain ⟨ex⟩ := exists_indexException proj (ev.mono fun _ h => h.choose_spec.1.ne) hdeg
  refine ⟨⟨P, ex, Q, C, hdeg, ?_, ?_⟩⟩
  · filter_upwards [ev] with i hi
    dsimp only [C]
    rw [mul_assoc (2 * Fintype.card I + 1)]
    exact hi.choose_spec.1.cost
  intro R _ _ r S' hS' φ hcomm hr

  have sub : T ≤ S'.restrictScalars ℤ := fun _ hx => Algebra.adjoin_le hS' (hsub hx)
  let incl : T →+* S' := (Subalgebra.inclusion sub).toRingHom
  let l (i) := W.map (p := U.p i) (s := m+1) (algebraMap (U.k' i) (R i))
  have ev' := internal hT (φ.comp incl)
    (Sum.elim gen (fun x : ↥d => c x.val))
    (Sum.elim (fun x i => r i x) (fun x i => l i ((κ x.val).rep i))) (by
      rintro (x|x)
      · change Ultrafield.mk (fun i => r i x) = φ (incl (gen x))
        have hval : (incl (gen x) : F) = x := hgen _
        rw [← hr, hval]
      · have eq : incl (c x.val) = algebraMap _ S' (x.val : k) := Subtype.ext (hc _)
        change Ultrafield.mk (fun i => l i ((κ x.val).rep i)) = φ (incl (c x.val))
        rw [eq, hcomm, ← Ultrafield.map_mk, Ultrafield.mk_rep])
  filter_upwards [ev, ev'] with i hi hi' a
  obtain ⟨k', hf, hk⟩ := hi
  obtain ⟨r', hr'⟩ := hi'
  have agree : ∀ x, l i (k' x) = r' (c x) :=
    ext_on ((l i).comp k') (r'.comp c) d hd (fun x => by
      rw [RingHom.comp_apply, hk]
      exact (hr' (.inr x)).symm)
  have gen_agree (x : ↥S) : r' (gen x) = r i x := hr' (.inl x)
  simpa only [Function.comp_def, gen_agree, ht, hy, hg, hj]
    using hf.identity r' agree a

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_Matrices
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear

variable {n : ℕ}

/-! ## Upper block and block diagonal group -/

variable {α : Type} [LinearOrder α]

section

variable {R S : Type} [CommRing R] [CommRing S] {w : Fin n → α} {g : Gn n R}

lemma diag_mem_levi (u : Fin n → Rˣ) : Gn.diag u ∈ levi R w :=
  mem_levi.mpr fun _ _ h => diagonal_apply_ne _ (ne_of_apply_ne _ h)

lemma map_mem_par (h : g ∈ par R w) (f : R →+* S) : Gn.map f g ∈ par S w :=
  BlockTriangular.map f h

lemma map_mem_levi (h : g ∈ levi R w) (f : R →+* S) : Gn.map f g ∈ levi S w :=
  ⟨map_mem_par h.1 f, map_mem_par h.2 f⟩

lemma N_le_par (hw : Monotone w) : Gn.N n R ≤ par R w := by
  intro g hg
  refine mem_par.mpr fun i j hij => ?_
  have h := hw.reflect_lt hij
  exact ((Gn.mem_N g).mp hg h.le).trans (Matrix.one_apply_ne h.ne')

end

/-! ## Lifting invertible matrices -/

lemma mem_range_gn_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (g : Gn n S) :
    g ∈ (Gn.map f).range ↔
      (∀ i j, g i j ∈ Set.range f) ∧ (∀ i j, g⁻¹ i j ∈ Set.range f) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← map_inv]
    exact ⟨fun i j => ⟨_, rfl⟩, fun i j => ⟨_, rfl⟩⟩
  · rintro ⟨h, h'⟩
    choose x hx using h
    choose y hy using h'
    have X : (of x).map f = g.val := Matrix.ext hx
    have Y : (of y).map f = g⁻¹.val := Matrix.ext hy
    have XY : of x * of y = 1 := map_injective hf (by simp [X, Y])
    have YX : of y * of x = 1 := map_injective hf (by simp [X, Y])
    exact ⟨⟨_, _, XY, YX⟩, Units.ext X⟩

variable {K : Type} [Field K]

lemma mem_glInt {O : ValuationSubring K} {g : Gn n K} :
    g ∈ glInt n O ↔ (∀ i j, g i j ∈ O) ∧ (∀ i j, g⁻¹ i j ∈ O) := by
  simpa [glInt] using mem_range_gn_map O.subtype Subtype.val_injective g

lemma tinv_mem_glInt {O : ValuationSubring K} {g : Gn n K} (h : g ∈ glInt n O) :
    Gn.tinv g ∈ glInt n O := by
  rw [mem_glInt] at *
  exact ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩

lemma perm_mem_glInt (O : ValuationSubring K) (p : Equiv.Perm (Fin n)) :
    Gn.perm K p ∈ glInt n O := by
  have a (q : Equiv.Perm (Fin n)) (i j) : Gn.perm K q i j ∈ O := by
    rw [Gn.perm_apply]
    split <;> simp
  rw [mem_glInt, ← map_inv]
  exact ⟨a _, a _⟩

open Elimination

private lemma left_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ r, A r j ≠ 0 → O.valuation (A r j) ≤ O.valuation (A i j)) :
    left A i j ∈ glInt n O := by
  have h1 (a b : Fin n) : (1 : Mat n n K) a b ∈ O := by simp [one_apply]; split <;> simp
  have h2 (a b) : op i (fun r => A r j / A i j) a b ∈ O := by
    rw [op_apply]
    split
    · by_cases h' : A a j = 0
      · simp [h']
      rw [← O.valuation_le_one_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h0))]
      exact h _ h'
    · simp
  rw [mem_glInt, val_left, val_left_inv]
  exact ⟨fun a b => O.sub_mem (h1 ..) (h2 ..), fun a b => add_mem (h1 ..) (h2 ..)⟩

private lemma right_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ c, A i c ≠ 0 → O.valuation (A i c) ≤ O.valuation (A i j)) :
    right A i j ∈ glInt n O :=
  tinv_mem_glInt ((glInt n O).inv_mem (left_mem_glInt O (A := Aᵀ) (i := j) (j := i) h0 h))

lemma iwasawa (O : ValuationSubring K) (g : Gn n K) :
    ∃ x ∈ par K id, ∃ y ∈ glInt n O, g = x * y := by
  have piv : Pivotable (Gn.N n K) (glInt n O) :=
    pivotable_N (fun A i j => O.valuation (A i j)) (fun _ _ _ => right_mem_glInt O)
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := piv.decomp g
  exact ⟨_, (par K id).mul_mem (N_le_par monotone_id hx) (diag_mem_levi u).1,
    _, (glInt n O).mul_mem (perm_mem_glInt O p) hy, mul_assoc ..⟩

private lemma elim_mem_levi {w : Fin n → α} {g : Gn n K} (h : g ∈ levi K w)
    {i j : Fin n} (hij : g i j ≠ 0) :
    left g.val i j ∈ levi K w ∧ right g.val i j ∈ levi K w := by
  rw [mem_levi] at h
  have e : w i = w j := by_contra fun hn => hij (h hn)
  constructor <;> refine mem_levi.mpr fun a b hne => ?_
  · rw [val_left, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), op_apply]
    split
    · rename_i hb
      have ha : w a ≠ w j := by simpa [hb.1, e] using hne
      rw [h ha, zero_div, sub_zero]
    · exact sub_zero _
  · rw [val_right, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), transpose_apply, op_apply]
    split
    · rename_i ha
      have hb : w i ≠ w b := by simpa [ha.1, e] using hne
      rw [h hb, zero_div, sub_zero]
    · exact sub_zero _

private lemma reduced_inside (G H : Subgroup (Gn n K)) (hHG : H ≤ G)
    (piv : ∀ A ∈ G, (∃ i j, Bad A.val i j) →
      ∃ i j, Bad A.val i j ∧ left A.val i j ∈ H ∧ right A.val i j ∈ H)
    {g : Gn n K} (hg : g ∈ G) :
    ∃ x ∈ H, ∃ y ∈ H, Reduced (x * g * y).val := by
  let s (B : Mat n n K) : Set (Fin n × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ H, t = s (x * g * y).val}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, H.one_mem, rfl⟩
  let B := x * g * y
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := piv B (G.mul_mem (G.mul_mem (hHG hx) hg) (hHG hy))
    ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B.val i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, H.mul_mem hy hR, by simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B.val i j) ⊆ s B.val :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))

lemma cartan {w : Fin n → α} (O : ValuationSubring K)
    {g : Gn n K} (h : g ∈ levi K w) :
    ∃ x ∈ levi K w ⊓ glInt n O, ∃ y ∈ levi K w ⊓ glInt n O,
      ∃ u, g = x * Gn.diag u * y := by
  let G := levi K w
  let H := G ⊓ glInt n O
  obtain ⟨x, hx, y, hy, r⟩ := reduced_inside G H inf_le_left (by
    intro A hA bad
    obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => O.valuation (A i j)) bad
    have l := elim_mem_levi hA hij.ne
    exact ⟨i, j, hij, ⟨l.1, left_mem_glInt _ hij.ne hL⟩, ⟨l.2, right_mem_glInt _ hij.ne hR⟩⟩) h
  obtain ⟨u, p, e⟩ := r.monomial
  have hP : Gn.perm K p ∈ G := (G.mul_mem_cancel_left (diag_mem_levi u)).mp
    (e ▸ G.mul_mem (G.mul_mem hx.1 h) hy.1)
  exact ⟨_, H.inv_mem hx, _, H.mul_mem ⟨hP, perm_mem_glInt ..⟩ (H.inv_mem hy), u, by
    rw [mul_assoc, ← mul_assoc (Gn.diag _), ← e, mul_inv_cancel_right, inv_mul_cancel_left]⟩

/-! ## Bases torsor -/

section

variable {E : Type} [AddCommGroup E] [Module K E]

lemma changeMatrix_mul (a b c : Basis (Fin n) K E) :
    changeMatrix a b * changeMatrix b c = changeMatrix a c :=
  Units.ext (Basis.toMatrix_mul_toMatrix ..)

lemma changeMatrix_surj (e : Basis (Fin n) K E) (g : Gn n K) :
    ∃ b, changeMatrix e b = g := by
  let A := g.val
  have h : IsUnit A.det := g.isUnit.map Matrix.detMonoidHom
  refine ⟨e.map (Matrix.toLinearEquiv e A h), Units.ext ?_⟩
  change e.toMatrix _ = A
  refine Eq.trans ?_ (LinearMap.toMatrix_toLin e e A)
  ext i j
  rw [Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply]
  rfl

lemma triangulate (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O) := by
  obtain ⟨x, hx, y, hy, he⟩ := iwasawa O (changeMatrix e b)
  obtain ⟨c, rfl⟩ := changeMatrix_surj e x
  obtain rfl : changeMatrix c b = y :=
    mul_left_cancel ((changeMatrix_mul e c b).trans he)
  rw [mem_glInt] at hy
  exact ⟨c, fun _ _ h => mem_par.mp hx h, fun j k => hy.1 k j, fun j k => hy.2 k j⟩

end

/-! ## Normalizing a flag representative -/

lemma flag_normal_form {w : Fin n → α} (hw : Monotone w) (g : Gn n K) :
    ∃ x ∈ Gn.N n K, ∃ p, ∃ y ∈ par K w,
      g = x * Gn.perm K p * y := by
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := Gn.bruhat g
  let v : Fin n → Kˣ := u ∘ p
  have e : Gn.diag u * Gn.perm K p = Gn.perm K p * Gn.diag v := by
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, Gn.val_diag, Gn.val_diag, diagonal_mul, mul_diagonal,
      Gn.perm_apply]
    split
    · subst i
      rw [mul_one, one_mul]
      rfl
    · rw [mul_zero, zero_mul]
  refine ⟨x, hx, p, _, (par K w).mul_mem (diag_mem_levi v).1 (N_le_par hw hy), ?_⟩
  rw [mul_assoc x _ (Gn.perm K p), e, ← mul_assoc x _ (Gn.diag v), mul_assoc]

/-! ## Character on a Levi subgroup -/

section

variable {R S : Type} [CommRing R] [CommRing S]

lemma charOne_diag (w : Fin n → ℕ) (u : Fin n → Rˣ) :
    charOne w (Gn.diag u).val = ∏ i, (u i).val ^ w i := by
  simp [charOne_of_upper w (blockTriangular_diagonal _)]

lemma charOne_transpose (w : Fin n → ℕ) (A : Mat n n R) :
    charOne w Aᵀ = charOne w A := by
  unfold charOne
  exact Finset.prod_congr rfl fun k _ => congrArg (· ^ k) (det_transpose (atWeight w A k))

lemma map_charOne (f : R →+* S) (w : Fin n → ℕ) (A : Mat n n R) :
    f (charOne w A) = charOne w (A.map f) := by
  simp only [charOne, map_prod, map_pow, RingHom.map_det]
  rfl

end

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_TensorCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tensor coordinate calculations

Preliminaries for the tensor certificate proof.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear OAI.NumberTheory.Transcendence.MatrixApprox

variable {ι : Type}

variable {n : ι → ℕ}

variable {R S : Type} [CommRing R] [CommRing S]

lemma permG_apply (p : Perms n) (i : ι) : permG R p i = Gn.perm R (p i) := rfl

lemma trG_val (g : GLs n R) (i : ι) : (trG g i).val = (g i).valᵀ := rfl

section
variable {α : Type} [LinearOrder α]

variable {w : Cell n → α} {g : GLs n R}

lemma Levi_le_Par : Levi R w ≤ Par R w := fun _ h i => (h i).1

lemma diagG_mem_Levi (u : Cell n → Rˣ) : diagG u ∈ Levi R w :=
  fun _ => diag_mem_levi _

lemma trG_mem_Levi (hg : g ∈ Levi R w) : trG g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => mem_levi.mp (hg i) h.symm

lemma mapG_mem_Par (hg : g ∈ Par R w) (f : R →+* S) :
    mapG f g ∈ Par S w := fun i => map_mem_par (hg i) f

lemma mapG_mem_Levi (hg : g ∈ Levi R w) (f : R →+* S) :
    mapG f g ∈ Levi S w := fun i => map_mem_levi (hg i) f

lemma mem_Levi_of_mapG (f : R →+* S) (hf : Function.Injective f)
    (hg : mapG f g ∈ Levi S w) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => hf ((mem_levi.mp (hg i) h).trans (map_zero f).symm)

end

variable [Fintype ι]

/-! ## Weights -/

lemma wt_perm {A : Type} [AddCommMonoid A] (w : Cell n → A) (p : Perms n) (j : Tup n) :
    wt (w ∘ permCell p) j = wt w (permTup p j) := rfl

lemma dotProduct_mark (w : Weight n) (j : Tup n) :
    w ⬝ᵥ mark j = wt w j := by
  simp [dotProduct, wt, Fintype.sum_sigma, mark, count]

/-! ## Character -/

section
variable {w : Cell n → ℕ} {g : GLs n R}

lemma character_isUnit (hg : g ∈ Levi R w) : IsUnit (character w g) := by
  rw [isUnit_iff_exists_inv]
  exact ⟨_, by rw [← character_mul hg g⁻¹, mul_inv_cancel, character_one]⟩

lemma map_character (f : R →+* S) (w : Cell n → ℕ) (g : GLs n R) :
    f (character w g) = character w (mapG f g) := by
  simp only [character, map_prod, map_charOne]
  rfl

lemma character_trG (w : Cell n → ℕ) (g : GLs n R) :
    character w (trG g) = character w g := by
  simp [character, trG_val, charOne_transpose]

lemma character_diagG (w : Cell n → ℕ) (u : Cell n → Rˣ) :
    character w (diagG u) = ∏ a, (u a).val ^ w a := by
  simp only [character, diagG, charOne_diag, Fintype.prod_sigma]
  rfl

end

/-! ## Group action on tensors -/

lemma kron_apply (g : GLs n R) (j k : Tup n) :
    kron g j k = ∏ i, g i (j i) (k i) := rfl

lemma kron_mapG (f : R →+* S) (g : GLs n R) :
    kron (mapG f g) = (kron g).map f :=
  piKronecker_map (mats g) f

lemma kron_Par_ne {A : Type} [LinearOrder A] {w : Cell n → A} {g : GLs n R}
    (hg : g ∈ Par R w) {j k : Tup n} (h : kron g j k ≠ 0) (i : ι) :
    w ⟨i, j i⟩ ≤ w ⟨i, k i⟩ :=
  le_of_not_gt fun hn => h (Finset.prod_eq_zero (Finset.mem_univ i) (mem_par.mp (hg i) hn))

lemma wt_le_Par {w : Weight n} {g : GLs n R} (hg : g ∈ Par R w)
    {j k : Tup n} (h : kron g j k ≠ 0) :
    wt w j ≤ wt w k := Finset.sum_le_sum fun i _ => kron_Par_ne hg h i

lemma kron_diagG (u : Cell n → Rˣ) :
    kron (diagG u) = diagonal (wtProd (fun a => (u a).val)) :=
  piKronecker_diagonal (slot (fun a => (u a).val))

lemma kron_one : kron (1 : GLs n R) = 1 := piKronecker_one

section

variable [DecidableEq ι]

lemma kron_mul (g h : GLs n R) : kron (g * h) = kron g * kron h :=
  piKronecker_mul (mats g) (mats h)

lemma act_one (x : Tup n → R) : act x 1 = x := by simp [act, kron_one]

lemma act_mul (x : Tup n → R) (g h : GLs n R) :
    act x (g * h) = act (act x g) h := by rw [act, act, act, kron_mul, vecMul_vecMul]

lemma act_ne {x : Tup n → R} (hx : x ≠ 0) (g : GLs n R) : act x g ≠ 0 := by
  intro hn
  apply hx
  rw [← act_one x, ← mul_inv_cancel g, act_mul, hn, act, zero_vecMul]

lemma comp_act (f : R →+* S) (x : Tup n → R) (g : GLs n R) :
    f ∘ act x g = act (f ∘ x) (mapG f g) := by
  funext j
  simp only [Function.comp_apply, act, kron_mapG, RingHom.map_vecMul]

lemma act_diagG (x : Tup n → R) (u : Cell n → Rˣ) (j : Tup n) :
    act x (diagG u) j = x j * wtProd (fun a => (u a).val) j := by
  rw [act, kron_diagG, vecMul_diagonal]

lemma act_smul (c : R) (x : Tup n → R) (g : GLs n R) :
    act (c • x) g = c • act x g := smul_vecMul ..

lemma act_permG (x : Tup n → R) (p : Perms n) (k : Tup n) :
    act x (permG R p) k = x (permTup p k) := by
  rw [act_apply]
  have (j : Tup n) : kron (permG R p) j k = if j = permTup p k then 1 else 0 := by
    simp only [kron_apply, permG_apply, Gn.perm_apply, Fintype.prod_ite_zero,
      Finset.prod_const_one, funext_iff]
    rfl
  simp [this]

lemma lower_act_Par {w : Weight n} {x : Tup n → R} {r : ℚ} {g : GLs n R}
    (hg : g ∈ Par R w)
    (h : ∀ j, x j ≠ 0 → r ≤ wt w j)
    (k : Tup n) (hne : act x g k ≠ 0) : r ≤ wt w k := by
  rw [act_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact (h j (left_ne_zero_of_mul hj)).trans (wt_le_Par hg (right_ne_zero_of_mul hj))

end

/-! ## Coordinate-free bridge -/

section

variable {K : Type} [Field K] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable (e : ∀ i, Basis (Fin (n i)) K (E i))

lemma coords_ne {t : MultilinearMap K E K} (ht : t ≠ 0) : coords e t ≠ 0 :=
  fun h => ht (Basis.ext_multilinear e (fun j => congrFun h j))

end

/-! ## Tensor powers -/

open OAI.NumberTheory.Transcendence.TPower

section
variable {J A : Type} [CommMonoid A]

lemma monos_vecMul [Fintype J] (m : ℕ) (x : J → R) (B : Matrix J J R) :
    monos m (x ᵥ* B) = monos m x ᵥ* tmat (Fin m) B :=
  (piKronecker_vecMul (fun _ => x) (fun _ => B)).symm

end

variable {m : ℕ}

omit [Fintype ι] in
lemma counts_sum (w : Word n m) (i : ι) : ∑ j, counts w ⟨i, j⟩ = m := by
  unfold counts
  rw [Finset.sum_comm]
  simp [count]

omit [Fintype ι] in
lemma counts_cast (w : Word n m) :
    (fun a => (counts w a : ℚ)) = ∑ l, mark (w l) := by
  funext a
  rw [counts, Nat.cast_sum, Finset.sum_apply]
  rfl

lemma tmat_kron_diagG (d : Cell n → Rˣ) (m : ℕ) :
    tmat (Fin m) (kron (diagG d)) = diagonal (fun w => ∏ a, (d a).val ^ counts w a) := by
  rw [kron_diagG, tmat_diagonal]
  exact congrArg diagonal (funext (monos_wtProd _))

lemma monos_act [DecidableEq ι] (m : ℕ) (x : Tup n → R) (g : GLs n R) :
    monos m (act x g) = monos m x ᵥ* tmat (Fin m) (kron g) :=
  monos_vecMul ..

/-! ## Passing to associated graded -/

section

variable {v : Weight n} {g g' : GLs n R}

lemma kron_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {j k : Tup n} (hle : wt v k ≤ wt v j) :
    kron g j k = kron g' j k := by
  by_cases h : ∀ i, v ⟨i, j i⟩ ≤ v ⟨i, k i⟩
  · have eqs := (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp
      (le_antisymm (Finset.sum_le_sum fun i _ => h i) hle)
    exact Finset.prod_congr rfl fun i hi => he i _ _ (eqs i hi)
  · have aux {g} (hg : g ∈ Par R v) : kron g j k = 0 :=
      by_contra fun hn => h (kron_Par_ne hg hn)
    rw [aux hg, aux hg']

variable [DecidableEq ι] {x : Tup n → R}

lemma act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {k : Tup n} (hle : ∀ j, x j ≠ 0 → wt v k ≤ wt v j) :
    act x g k = act x g' k := by
  rw [act_apply, act_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : x j = 0
  · simp [h]
  rw [kron_congr_blocks hg hg' he (hle j h)]

lemma monos_act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    (hle : ∀ j, x j ≠ 0 → v ⬝ᵥ v ≤ wt v j)
    {w : Word n m} (hw : ∀ a, (counts w a : ℚ) = m * v a) :
    monos m (act x g) w = monos m (act x g') w := by
  by_cases h : ∀ l, v ⬝ᵥ v ≤ wt v (w l)
  · have hc : ∑ l, mark (w l) = (m : ℚ) • v :=
      (counts_cast w).symm.trans (funext hw)
    have eq : ∑ _l : Fin m, v ⬝ᵥ v = ∑ l, wt v (w l) := by
      simp [← dotProduct_mark, ← dotProduct_sum, hc, dotProduct_smul]
    have eqs := (Finset.sum_eq_sum_iff_of_le (fun l _ => h l)).mp eq
    exact Finset.prod_congr rfl fun l hl => act_congr_blocks hg hg' he fun j hj =>
      (eqs l hl).ge.trans (hle j hj)
  · obtain ⟨l, hl⟩ := not_forall.mp h
    have aux {g} (hg : g ∈ Par R v) : monos m (act x g) w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by_contra fun hn =>
        hl (lower_act_Par hg hle (w l) hn))
    rw [aux hg, aux hg']

end

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_StatePolytope
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational nearest point on a state polytope

A nonempty finite family of rational vectors has a rational convex combination
closest to zero. We first use the ordinary Euclidean projection theorem and
then transfer complementary slackness to ℚ. This gives a weight optimization
lemma for tensors in fixed coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Module Filter Topology
open scoped RealInnerProductSpace

theorem positive_retraction {I : Type} [Finite I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, 0 ≤ f (x i) := by
  let b := Free.chooseBasis ℚ ℝ
  choose s hs using fun j =>
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_strictMono.monotone (b j)
  let f (n : ℕ) : ℝ →ₗ[ℚ] ℚ := b.constr ℚ fun j => s j n
  have lim (y : ℝ) : Tendsto (fun n => (f n y : ℝ)) atTop (𝓝 y) := by
    nth_rw 2 [← b.linearCombination_repr y]
    simp only [f, Basis.constr_apply, Finsupp.linearCombination_apply, Finsupp.sum, Rat.cast_sum,
      smul_eq_mul, Rat.cast_mul, Rat.smul_def]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hs j).2.2
  have pos (y : ℝ) (hy : 0 < y) : ∀ᶠ n in atTop, 0 < f n y := by
    simpa using (lim y).eventually (lt_mem_nhds hy)
  have nn : ∀ᶠ n in atTop, ∀ i, 0 ≤ f n (x i) := by
    rw [eventually_all]
    intro i
    rcases (hx i).eq_or_lt with h|h
    · simp [← h]
    exact (pos _ h).mono fun _ h' => h'.le
  obtain ⟨n, hn, h⟩ := ((pos 1 one_pos).and nn).exists
  exact ⟨(f n 1)⁻¹ • f n, inv_mul_cancel₀ hn.ne', fun i =>
    mul_nonneg (inv_nonneg.mpr hn.le) (h i)⟩

section

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]

lemma nearest_real (v : I → J → ℝ) :
    ∃ y : J → ℝ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  classical
  let u (i : I) : EuclideanSpace ℝ J := WithLp.toLp 2 (v i)
  have sub := subset_convexHull ℝ (Set.range u)
  have conv := convex_convexHull ℝ (Set.range u)
  obtain ⟨x, hx, h⟩ := exists_norm_eq_iInf_of_complete_convex
    ((Set.range_nonempty u).mono sub)
    ((Set.finite_range u).isCompact_convexHull ℝ).isComplete conv 0
  refine ⟨x.ofLp, fun i => ?_, ?_⟩
  · have hi := (norm_eq_iInf_iff_real_inner_le_zero conv hx).mp h (u i) (sub ⟨i, rfl⟩)
    rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, sub_nonneg,
      ← real_inner_comm x (u i)] at hi
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
    exact hi
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, nn, total, e⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ total] at e
  refine ⟨fun i => if i ∈ s then w i else 0,
    fun i => by by_cases hi : i ∈ s <;> simp [hi, nn], ?_, ?_⟩
  · simp [total]
  · rw [← e]
    simp [ite_smul, u]

/-- Nearest point in a rational convex hull. -/
theorem nearest_rat (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  let u (i : I) (j : J) : ℝ := v i j
  obtain ⟨x, hx, w, nn, total, e⟩ := nearest_real u
  obtain ⟨f, f1, pos⟩ := positive_retraction
    (Sum.elim w (fun i => x ⬝ᵥ u i - x ⬝ᵥ x))
    (fun i => by cases i with | inl i => exact nn i | inr i => exact sub_nonneg.mpr (hx i))
  have mul (a : ℝ) (q : ℚ) : f (a * q) = f a * q := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  let y := f ∘ x
  have ftotal : ∑ i, f (w i) = 1 := by rw [← map_sum, total, f1]
  have fy : ∑ i, f (w i) • v i = y := by
    funext j
    simp [y, ← e, u, mul, Finset.sum_apply]
  refine ⟨y, ?_, f ∘ w, fun i => pos (.inl i), ftotal, fy⟩
  have dot (i : I) : y ⬝ᵥ v i = f (x ⬝ᵥ u i) := by simp [y, u, dotProduct, mul]
  -- Complementary slackness: for each i with nonzero weight, the bound is tight.
  have hxs : ∑ i, w i * (x ⬝ᵥ x) = ∑ i, w i * (x ⬝ᵥ u i) := by
    rw [← Finset.sum_mul, total, one_mul]
    simpa [dotProduct_sum, dotProduct_smul] using congrArg (x ⬝ᵥ ·) e.symm
  have each := (Finset.sum_eq_sum_iff_of_le
    (fun i _ => mul_le_mul_of_nonneg_left (hx i) (nn i))).mp hxs
  have yy : y ⬝ᵥ y = f (x ⬝ᵥ x) := calc
    _ = ∑ i, f (w i) * (y ⬝ᵥ v i) := by
      simpa [dotProduct_sum, dotProduct_smul] using congrArg (y ⬝ᵥ ·) fy.symm
    _ = ∑ i, f (w i) * f (x ⬝ᵥ x) := Finset.sum_congr rfl fun i hi => by
      by_cases wi : w i = 0
      · simp [wi]
      rw [dot, mul_left_cancel₀ wi (each i hi)]
    _ = _ := by rw [← Finset.sum_mul, ftotal, one_mul]
  intro i
  rw [yy, dot, ← sub_nonneg, ← map_sub]
  exact pos (.inr i)

end

section

-- Cf. Transcendence.rat_vec_multiple; here avoid unrelated imports.
lemma integer_multiple {I : Type} [Fintype I] (x : I → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℤ, ∀ i, (c i : ℚ) = m * x i := by
  classical
  let d i := (x i).den
  refine ⟨∏ i, d i, Finset.prod_pos (fun _ _ => Rat.den_pos _),
    (fun i => ((Finset.univ.erase i).prod d : ℕ) * (x i).num), fun i => ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num,
    ← Finset.prod_erase_mul _ d (Finset.mem_univ i), Nat.cast_mul, mul_assoc]

lemma natural_multiple {I : Type} [Fintype I] {x : I → ℚ} (hx : ∀ i, 0 ≤ x i) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℕ, ∀ i, (c i : ℚ) = m * x i := by
  obtain ⟨m, hm, c, e⟩ := integer_multiple x
  refine ⟨m, hm, fun i => (c i).toNat, fun i => ?_⟩
  have nn : 0 ≤ (c i : ℚ) := (e i).symm ▸ mul_nonneg (by positivity) (hx i)
  rw [← e i]
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ c i by exact_mod_cast nn)

lemma nearest_uniform {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ a : Fin m → I, ∑ l, v (a l) = (m : ℚ) • y := by
  obtain ⟨y, hy, w, nn, total, e⟩ := nearest_rat v
  obtain ⟨m, hm, c, hc⟩ := natural_multiple nn
  have h : ∑ i, (c i : ℚ) = m := by simp [hc, ← Finset.mul_sum, total]
  have hm' : ∑ i, c i = m := by exact_mod_cast h
  let f : (Σ i, Fin (c i)) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hm'])
  refine ⟨y, hy, m, hm, fun l => (f.symm l).fst, ?_⟩
  rw [← f.sum_comp, Fintype.sum_sigma, ← e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← hc i, Nat.cast_smul_eq_nsmul]
  simp

/-! ## Scaling weights -/

variable {ι : Type} {n : ι → ℕ}

namespace Scale

variable {w : Weight n} {m : ℕ} {c : Cell n → ℕ} (h : Scale w m c)
include h

lemma le_iff {a b} : c a ≤ c b ↔ w a ≤ w b := by
  rw [← Nat.cast_le (α := ℚ), h.cast, h.cast,
    mul_le_mul_iff_right₀ (by exact_mod_cast h.pos)]

lemma eq_iff {a b} : c a = c b ↔ w a = w b := by
  rw [le_antisymm_iff, h.le_iff, h.le_iff, ← le_antisymm_iff]

lemma increasing (hw : Increasing w) : Increasing c :=
  fun i _ _ h' => h.le_iff.mpr (hw i h')

lemma mul_swap {m' : ℕ} {c' : Cell n → ℕ} (h' : Scale w m' c') (a : Cell n) :
    m' * c a = m * c' a := by
  rw [← Nat.cast_inj (R := ℚ), Nat.cast_mul, Nat.cast_mul, h.cast, h'.cast,
    mul_left_comm]

lemma levi_to_weight {R : Type} [CommRing R] {g : GLs n R}
    (hg : g ∈ Levi R c) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ ne => mem_levi.mp (hg i) (h.eq_iff.not.mpr ne)

end Scale

/-! ## Best weight in fixed coordinates -/

variable [Fintype ι]

lemma score_perm (w : Weight n) (p : Perms n) :
    score (w ∘ permCell p) = score w :=
  Equiv.sum_comp (permCell p) fun a => w a * w a

variable {s : Set (Tup n)} {v w : Weight n}

lemma best_weight (hs : s.Nonempty) : ∃ w, Feasible s w ∧ Centered s w := by
  classical
  have : Nonempty s := hs.to_subtype
  obtain ⟨w, hw, m, hm, a, ha⟩ := nearest_uniform fun j : s => mark j.val
  let b : Word n m := fun l => a l
  exact ⟨w, fun j hj => (hw ⟨j, hj⟩).trans_eq (dotProduct_mark w j),
    m, b, fun l => (a l).prop, hm, congrFun ((counts_cast b).trans ha)⟩

lemma Feasible.le_dotProduct (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ v ⬝ᵥ w := by
  obtain ⟨m, a, ha, h⟩ := hw
  have he : ∑ l, mark (a l) = (m : ℚ) • w :=
    (counts_cast a).symm.trans (funext h.cast)
  have := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hv (a l) (ha l))
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℚ) by exact_mod_cast h.pos)
  simpa [← dotProduct_mark, ← dotProduct_sum, he, dotProduct_smul] using this

lemma Feasible.eq_centered (hv : Feasible s v) (hw : Centered s w)
    (h : score w ≤ score v) : v = w := by
  have h' := hv.le_dotProduct hw
  unfold score at h h'
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v]
  linarith

lemma Feasible.le_centered (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ score w := by
  by_contra! hn
  exact hn.ne' (congrArg score (hv.eq_centered hw hn.le))

lemma Feasible.centered (hw : Feasible s w) (hs : s.Nonempty)
    (h : ∀ v, Feasible s v → score v ≤ score w) : Centered s w := by
  obtain ⟨v, hv, hc⟩ := best_weight hs
  exact (hw.eq_centered hc (h v hv)).symm ▸ hc

lemma exists_max_feasible (S : Set (Set (Tup n))) (hS : S.Nonempty)
    (hne : ∀ s ∈ S, Set.Nonempty s) :
    ∃ s ∈ S, ∃ w, Feasible s w ∧
      ∀ t ∈ S, ∀ v, Feasible t v → score v ≤ score w := by
  have : Nonempty S := hS.to_subtype
  choose b f c using fun s : S => best_weight (hne s.val s.prop)
  obtain ⟨s, hs⟩ := Finite.exists_max (fun s => score (b s))
  exact ⟨s, s.prop, b s, f s, fun t ht _ h => (h.le_centered (c ⟨t, ht⟩)).trans (hs _)⟩

/-! ## Tensors -/

variable {R S : Type} [CommRing R] [CommRing S] {x : Tup n → R}

open Function (support)

lemma Feasible.comp (h : Feasible (support x) w) (f : R →+* S) :
    Feasible (support (f ∘ x)) w :=
  fun j hj => h j (fun h0 => hj ((congrArg f h0).trans (map_zero f)))

lemma Feasible.of_comp (f : R →+* S) (hf : Function.Injective f)
    (h : Feasible (support (f ∘ x)) w) : Feasible (support x) w :=
  fun j hj => h j (fun h0 => hj (hf (h0.trans (map_zero f).symm)))

variable [DecidableEq ι]

lemma Feasible.act_Par (h : Feasible (support x) w)
    {g : GLs n R} (hg : g ∈ Par R w) :
    Feasible (support (act x g)) w :=
  lower_act_Par hg h

lemma Feasible.permute (h : Feasible (support x) w) (p : Perms n) :
    Feasible (support (act x (permG R p))) (w ∘ permCell p) := by
  intro j hj
  rw [score_perm, wt_perm]
  apply h
  change x _ ≠ 0
  rwa [← act_permG x]

end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_OptimalWeight
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Optimal weight

We optimize over all bases, geometrically. There are only finitely many
possible supports; we already know how to optimize in fixed coordinates.
As at a fixed support, the optimizer is essentially unique (Kempf):
using a common basis adapted to both flags, furnished by Bruhat decomposition,
we return to fixed coordinates. In particular we can descend the optimizer
to the ground field by a trace argument.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Matrix
open Function (support)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K L : Type} [Field K] [Field L]

variable {x : Tup n → K} {w : Weight n}

lemma Bound.comp {r : ℚ} (h : Bound x r) (f : K →+* L) :
    Bound (f ∘ x) r :=
  fun _ _ f' => h _ (f'.comp f)

lemma Bound.after_act {r : ℚ} (h : Bound x r) (g : GLs n K) :
    Bound (act x g) r := by
  intro L _ f g' w hw
  rw [comp_act, ← act_mul] at hw
  exact h _ _ _ _ hw

omit [Fintype ι] [DecidableEq ι] in
lemma comp_ne (hx : x ≠ 0) (f : K →+* L) : f ∘ x ≠ 0 :=
  fun h => hx (funext fun j => (map_eq_zero f).mp (congrFun h j))

namespace Optimal

lemma comp (h : Optimal x w) (f : K →+* L) :
    Optimal (f ∘ x) w :=
  ⟨comp_ne h.ne f, h.feasible.comp f, h.bound.comp f⟩

lemma act_Par (h : Optimal x w) {g : GLs n K} (hg : g ∈ Par K w) :
    Optimal (act x g) w :=
  ⟨act_ne h.ne _, h.feasible.act_Par hg, h.bound.after_act _⟩

lemma centered (h : Optimal x w) : Centered (support x) w := by
  apply h.feasible.centered (Function.support_nonempty_iff.mpr h.ne)
  intro v hv
  apply h.bound _ (RingHom.id K) 1
  rw [act_one]
  exact hv

lemma permute (h : Optimal x w) (p : Perms n) :
    Optimal (act x (permG K p)) (w ∘ permCell p) :=
  ⟨act_ne h.ne _, h.feasible.permute p,
    by rw [score_perm]; exact h.bound.after_act _⟩

end Optimal

omit [Fintype ι] [DecidableEq ι] in
lemma flag_decomp (hw : Increasing w) (g : GLs n K) :
    ∃ a : GLs n K, (∀ i, a i ∈ Gn.N _ K) ∧
      ∃ p, ∃ b ∈ Par K w, g = a * permG K p * b := by
  choose a ha p b hb e using fun i => flag_normal_form (hw i) (g i)
  exact ⟨a, ha, p, b, hb, funext e⟩

lemma undo_Par {g b : GLs n K} (hb : b ∈ Par K w)
    (h : Feasible (support (act x (g * b))) w) :
    Feasible (support (act x g)) w := by
  have := h.act_Par ((Par K w).inv_mem hb)
  rwa [← act_mul, mul_inv_cancel_right] at this

/-- Uniqueness of optimal flag (in the form needed here). -/
lemma Optimal.unique (h : Optimal x w) (hw : Increasing w) {g : GLs n K}
    (h' : Feasible (support (act x g)) w) : g ∈ Par K w := by
  obtain ⟨a, ha, p, b, hb, rfl⟩ := flag_decomp hw g
  have hpa : a ∈ Par K w := fun i => N_le_par (hw i) (ha i)
  have hop := (h.act_Par hpa).permute p
  rw [← act_mul] at hop
  have he := (undo_Par hb h').eq_centered hop.centered (score_perm w p).le
  refine (Par K w).mul_mem ((Par K w).mul_mem hpa ?_) hb
  refine fun i => mem_par.mpr fun j k hjk => ?_
  rw [permG_apply, Gn.perm_apply, ite_eq_right]
  rintro rfl
  exact hjk.ne (congrFun he ⟨i, k⟩)

lemma optimal_sum {I : Type} [Fintype I] [Nonempty I]
    (hw : Increasing w) (a : I → GLs n K)
    (ha : ∀ j, Optimal (act x (a j)) w) {g : GLs n K}
    (he : ∀ i, (g i).val = ∑ j, (a j i).val) :
    Optimal (act x g) w := by
  inhabit I
  have rel (j : I) : (a default)⁻¹ * a j ∈ Par K w := by
    apply (ha default).unique hw
    rw [← act_mul, mul_inv_cancel_left]
    exact (ha j).feasible
  rw [← mul_inv_cancel_left (a default) g, act_mul]
  apply (ha default).act_Par
  refine fun i => mem_par.mpr fun k l hkl => ?_
  rw [Pi.mul_apply, Units.val_mul, he, Matrix.mul_sum, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ => mem_par.mp (rel j i) hkl

/-! ## Finite-extension witness -/

lemma comp_act_alg {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (g : GLs n R) :
    f.toRingHom ∘ act (algebraMap K R ∘ x) g =
    act (algebraMap K S ∘ x) (mapG f.toRingHom g) := by
  have : f.toRingHom ∘ (algebraMap K R ∘ x) = algebraMap K S ∘ x :=
    funext fun _ => f.commutes _
  rw [comp_act, this]

omit [DecidableEq ι] in
lemma finite_model [Algebra K L] (g : GLs n L) :
    ∃ A : Subalgebra K L, Algebra.FiniteType K A ∧
      ∃ a : GLs n A, mapG A.val.toRingHom a = g := by
  let entries (g : GLs n L) (t : Σ i, Fin (n i) × Fin (n i)) := g t.1 t.2.1 t.2.2
  let A := Algebra.adjoin K (Set.range (entries g) ∪ Set.range (entries g⁻¹))
  refine ⟨A, A.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩), ?_⟩
  choose a ha using fun i =>
    (mem_range_gn_map A.val.toRingHom Subtype.val_injective (g i)).mpr
      ⟨fun j k => ⟨⟨_, Algebra.subset_adjoin (.inl ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩,
       fun j k => ⟨⟨_, Algebra.subset_adjoin (.inr ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩⟩
  exact ⟨a, funext ha⟩

lemma finite_witness (f : K →+* L) (g : GLs n L)
    (h : Feasible (support (act (f ∘ x) g)) w) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let := f.toAlgebra
  obtain ⟨A, hA, a, rfl⟩ := finite_model (K := K) g
  have ha : Feasible (support (act (algebraMap K A ∘ x) a)) w := by
    apply Feasible.of_comp A.val.toRingHom Subtype.val_injective
    rw [comp_act_alg]
    exact h
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ K M
  refine ⟨A ⧸ M, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing K _, mapG q.toRingHom a, ?_⟩
  rw [← comp_act_alg]
  exact ha.comp _

lemma exists_bound_witness (hx : x ≠ 0) :
    ∃ w : Weight n, Increasing w ∧ Bound x (score w) ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let S : Set (Set (Tup n)) :=
    {s | ∃ (L : Type) (_ : Field L) (f : K →+* L) (g : GLs n L), support (act (f ∘ x) g) = s}
  obtain ⟨_, ⟨L, _, f, g, rfl⟩, w, hw, hmax⟩ := exists_max_feasible S
    ⟨_, K, inferInstance, RingHom.id K, 1, rfl⟩ (by
      rintro _ ⟨L, _, f, g, rfl⟩
      exact Function.support_nonempty_iff.mpr (act_ne (comp_ne hx f) g))
  let p : Perms n := fun i => Tuple.sort (slot w i)
  have hop := hw.permute p
  rw [← act_mul] at hop
  refine ⟨w ∘ permCell p, fun i => Tuple.monotone_sort (slot w i), ?_,
    finite_witness f _ hop⟩
  rw [score_perm]
  exact fun L' _ f' g' => hmax _ ⟨L', _, f', g', rfl⟩

/-! ## Descent -/

variable [CharZero K] {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]

/-- Taking trace of an echelon representative leaves it invertible. -/
lemma descent_sum (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    {m : ℕ} {a : Gn m E} (ha : a ∈ Gn.N m E) (p : Equiv.Perm (Fin m)) :
    ∃ g : Gn m K, (Gn.map (algebraMap K L) g).val =
      ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom (a * Gn.perm E p)).val := by
  let B := a.val.map (Algebra.trace K E)
  rw [Gn.mem_N] at ha
  have ht : B.BlockTriangular id := by
    intro i j (h : j < i)
    simp [B, ha h.le, Matrix.one_apply_ne h.ne']
  have hu : IsUnit B := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular ht, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    rw [show B i i = Algebra.trace K E (a i i) from rfl, ha le_rfl, Matrix.one_apply_eq,
      ← map_one (algebraMap K E), Algebra.trace_algebraMap, nsmul_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let b := hu.unit
  have e : (Gn.map (algebraMap K L) b).val = ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom a).val := by
    ext i j
    rw [Matrix.sum_apply]
    exact trace_eq_sum_embeddings L (x := a i j)
  exact ⟨b * Gn.perm K p, by simp only [map_mul, Gn.map_perm, Units.val_mul, e, Matrix.sum_mul]⟩

lemma descent_optimal (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (hx : x ≠ 0) (hw : Increasing w) (hb : Bound x (score w))
    (g : GLs n E)
    (h : Feasible (support (act (algebraMap K E ∘ x) g)) w) :
    ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨a, ha, p, b, hbp, rfl⟩ := flag_decomp hw g
  let c := a * permG E p
  have hc : Optimal (act (algebraMap K E ∘ x) c) w :=
    ⟨act_ne (comp_ne hx _) _, undo_Par hbp h, (hb.comp _).after_act _⟩
  have conjugate (σ : E →ₐ[K] L) :
      Optimal (act (algebraMap K L ∘ x) (mapG σ.toRingHom c)) w := by
    rw [← comp_act_alg]
    exact hc.comp _
  choose g hg using fun i => descent_sum (K := K) L (ha i) (p i)
  refine ⟨g, act_ne hx _, ?_, hb.after_act _⟩
  apply Feasible.of_comp (algebraMap K L) (algebraMap K L).injective
  rw [comp_act]
  have : Nonempty (E →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  exact (optimal_sum hw _ conjugate hg).feasible

theorem exists_optimal (hx : x ≠ 0) :
    ∃ w, Increasing w ∧ ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨w, hw, hb, E, _, _, _, g, hg⟩ := exists_bound_witness hx
  exact ⟨w, hw, descent_optimal (AlgebraicClosure K) hx hw hb g hg⟩

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_Separation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor invariant separates from zero

Consider the orbit of a row vector (over a characteristic zero field)
under a transpose-stable monoid of rational matrices.
Suppose no valuative degeneration of the orbit to zero exists:
consider the algebra of all functions on the monoid, over the field;
under an algebra homomorphism from it to a valued field extending
the trivially valued field, the orbit coordinates can't all map into
the maximal ideal of the valuation ring.
Then an invariant rational functional applied to some positive tensor
power of the vector is nonzero.

We first use the valuative characterization of closure, in an elementary
form. This gives a positive-degree tensor-power expression, a priori
inhomogeneous and non-invariant, that evaluates identically one on the orbit.
A variant of Reynolds averaging finishes the argument. Here is how this
latter part works:

* Work in the function space on the monoid with values in the field.
  Call a rational subspace good if shift-stable and avoiding the constant
  one.
* Consider one positive-degree term, i.e. a rational tensor coefficient
  vector evaluated on the orbit (and scaled by some fixed scalar).
  Suppose invariant tensors contribute the zero function. Then (`enlarge`)
  adjoining all those functions (varying the coefficient vector while
  fixing the degree and scalar) to any good subspace leaves a good
  subspace. Otherwise consider the vectors giving the function one modulo
  the subspace. The orthogonally distinguished point of this affine space
  is invariant: matrices act on this affine space, and by transpose
  stability also preserve orthogonality to its direction.
* This would imply any finite sum of such terms can be absorbed by a good
  subspace, impossible since one is such a sum.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix OAI.NumberTheory.Transcendence.TPower

/-! ## Valuative closure -/

variable {K R I : Type} [Field K] [CommRing R]

lemma valuation_center {A : Type} [CommRing A] (f : A →+* R)
    (hf : Function.Injective f) (p : Ideal A) [p.IsPrime] :
    ∃ (L : Type) (_ : Field L) (φ : R →+* L) (O : ValuationSubring L),
      (∀ x, φ (f x) ∈ O) ∧ ∀ x ∈ p, O.valuation (φ (f x)) < 1 := by
  obtain ⟨q, -, _, hle⟩ := p.exists_ideal_comap_le_prime (f := f) ⊥ (by
    intro x (h : f x = 0)
    rw [(map_eq_zero_iff f hf).mp h]; exact p.zero_mem)
  let φ := algebraMap R q.ResidueField
  have hu (x : p.primeCompl) : IsUnit ((φ.comp f) x.val) :=
    isUnit_iff_ne_zero.mpr fun h =>
      x.prop (hle (show f x.val ∈ q from Ideal.algebraMap_residueField_eq_zero.mp h))
  let B := Localization.AtPrime p
  let g : B →+* q.ResidueField := IsLocalization.lift hu
  obtain ⟨O, h, hlocal⟩ := IsLocalRing.exists_factor_valuationRing g
  have eq (x : A) : g (algebraMap A B x) = φ (f x) := IsLocalization.lift_eq hu x
  refine ⟨_, _, φ, O, fun x => by rw [← eq]; exact h _, ?_⟩
  intro x hx
  rw [← eq]
  have hx' := (IsLocalization.AtPrime.to_map_mem_maximal_iff B p x).mpr hx
  apply (O.valuation_lt_one_iff ⟨_, h _⟩).mp
  exact fun u => hx' (hlocal.1 _ u)

section

variable (K) [Algebra K R]

variable {K}

lemma positiveSpan_mul {y : I → R} {a : R} (ha : a ∈ Algebra.adjoin K (Set.range y)) :
    ∀ b ∈ positiveSpan K y, a * b ∈ positiveSpan K y := by
  let W := positiveSpan K y
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    intro b hb
    induction hb using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, -, w, rfl⟩ := h
      exact Submodule.subset_span ⟨m + 1, Nat.succ_pos _, Fin.cons i w,
        by simp [monos_apply, Fin.prod_univ_succ]⟩
    | zero => rw [mul_zero]; exact W.zero_mem
    | add _ _ _ _ h h' => rw [mul_add]; exact W.add_mem h h'
    | smul _ _ _ h => rw [mul_smul_comm]; exact W.smul_mem _ h
  | algebraMap => intro b hb; rw [← Algebra.smul_def]; exact W.smul_mem _ hb
  | add x z _ _ h k => intro b hb; rw [add_mul]; exact W.add_mem (h b hb) (k b hb)
  | mul x z _ _ h k => intro b hb; rw [mul_assoc]; exact h _ (k b hb)

lemma one_mem_positiveSpan {y : I → R} (h : NoZeroLimit K y) :
    1 ∈ positiveSpan K y := by
  by_contra hn
  let A := Algebra.adjoin K (Set.range y)
  let W := positiveSpan K y
  let q : Ideal A :=
    { carrier := {r | r.val ∈ W}
      add_mem' := fun ha hb => W.add_mem ha hb
      zero_mem' := W.zero_mem
      smul_mem' := fun a _ hb => positiveSpan_mul a.prop _ hb }
  have : 1 ∉ q := hn
  obtain ⟨p, hp, hle⟩ := q.exists_le_maximal (fun eq => this (eq.symm ▸ Submodule.mem_top))
  obtain ⟨L, _, φ, O, mem, lt⟩ := valuation_center A.val.toRingHom Subtype.val_injective p
  refine h L φ O (fun x => mem (algebraMap K A x)) fun i =>
    lt ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ (hle ?_)
  exact (show y i ∈ W from Submodule.subset_span
    ⟨1, one_pos, fun _ => i, by simp [monos_apply]⟩)

end

/-! ## Reynolds averaging -/

lemma orthogonal_choice [Fintype I] (V : Submodule ℚ (I → ℚ)) (a : I → ℚ) :
    ∃ b : I → ℚ, a - b ∈ V ∧ ∀ x ∈ V, x ⬝ᵥ b = 0 := by
  let B : LinearMap.BilinForm ℚ (I → ℚ) := dotProductBilin ℚ ℚ
  have h : IsCompl V (B.orthogonal V) := by
    have reflB : B.IsRefl := by
      intro x y h
      exact (dotProduct_comm y x).trans h
    apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint reflB).mpr
    exact Submodule.disjoint_def.mpr fun x hx h' =>
      dotProduct_self_eq_zero.mp (LinearMap.BilinForm.mem_orthogonal_iff.mp h' x hx)
  have : a ∈ V ⊔ B.orthogonal V := by rw [h.sup_eq_top]; trivial
  obtain ⟨x, hx, b, hb, rfl⟩ := Submodule.mem_sup.mp this
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hb
  exact ⟨b, by simpa, hb⟩

variable [CharZero K] {G : Type} [Monoid G]

lemma enlarge [Fintype I] (A : G → Matrix I I ℚ)
    (trans : ∀ g, ∃ h, A h = (A g)ᵀ)
    (L : (I → ℚ) →ₗ[ℚ] (G → K))
    (equiv : ∀ g x, shift g (L x) = L (A g *ᵥ x))
    (vanish : ∀ x, (∀ g, A g *ᵥ x = x) → L x = 0)
    {W : Submodule ℚ (G → K)} (h : Good W) :
    Good (W ⊔ LinearMap.range L) where
  stable := by
    intro g f hf
    obtain ⟨u, hu, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add, equiv]
    exact Submodule.mem_sup.mpr ⟨_, h.stable g u hu, _, ⟨_, rfl⟩, rfl⟩
  avoids := by
    intro hn
    obtain ⟨f, hf, _, ⟨a, rfl⟩, he⟩ := Submodule.mem_sup.mp hn
    let V := W.comap L
    obtain ⟨b, hb, orth⟩ := orthogonal_choice V a
    have hb' : 1 - L b ∈ W := by
      rw [← he, add_sub_assoc, ← map_sub]
      exact W.add_mem hf hb
    have fixed (g : G) : A g *ᵥ b = b := by
      have hb'' : 1 - L (A g *ᵥ b) ∈ W := by
        have z := h.stable g _ hb'
        rw [map_sub, equiv] at z
        exact z
      let d := A g *ᵥ b - b
      have hd : d ∈ V := by
        change L (_ - _) ∈ W
        rw [map_sub]
        simpa using W.sub_mem hb' hb''
      obtain ⟨g', hg'⟩ := trans g
      have hd' : d ᵥ* A g ∈ V := by
        rw [← mulVec_transpose, ← hg']
        change L _ ∈ W
        rw [← equiv]
        exact h.stable _ _ hd
      apply sub_eq_zero.mp
      apply dotProduct_self_eq_zero.mp
      change d ⬝ᵥ (_ - _) = 0
      rw [dotProduct_sub, dotProduct_mulVec, orth d hd, orth _ hd', sub_zero]
    rw [vanish b fixed, sub_zero] at hb'
    exact h.avoids hb'

variable [Fintype I]

omit [Monoid G] in
lemma expr_single (y : G → I → K) (m : ℕ) (c : K) [DecidableEq I] (w : Fin m → I) :
    expr y m c (Pi.single w 1) = c • monos m (Function.swap y) w := by
  have : Rat.castHom K ∘ Pi.single w 1 = Pi.single w 1 := by
    funext x
    by_cases h : x = w <;> simp [h]
  funext g
  change c * (_ ⬝ᵥ _) = c * _
  rw [this, dotProduct_single, mul_one, monos_apply, monos_apply, Finset.prod_apply]

lemma expr_shift (y : G → I → K) (A : G → Matrix I I ℚ)
    (hy : ∀ g h, y (g * h) = y g ᵥ* (A h).map (Rat.castHom K))
    (m : ℕ) (c : K) (h : G) (a : (Fin m → I) → ℚ) :
    shift h (expr y m c a) = expr y m c (tmat (Fin m) (A h) *ᵥ a) := by
  let f := Rat.castHom K
  let B := tmat (Fin m) (A h)
  have : f ∘ (B *ᵥ a) = B.map f *ᵥ (f ∘ a) := funext (f.map_mulVec B a)
  funext g
  change c * (monos m (y (g * h)) ⬝ᵥ _) = c * (_ ⬝ᵥ (f ∘ (B *ᵥ a)))
  rw [hy, monos_vecMul, tmat_map, this, dotProduct_mulVec]

lemma one_not_absorbable : 1 ∉ absorbable K G := by
  have h : Good (⊥ : Submodule ℚ (G → K)) := ⟨by simp, by simp⟩
  intro hn
  obtain ⟨V, -, hv, u⟩ := hn 1 ⊥ h
  rw [one_smul] at u
  exact hv.avoids u

theorem exists_invariant (A : G → Matrix I I ℚ)
    (trans : ∀ g, ∃ h, A h = (A g)ᵀ)
    (y : G → I → K)
    (hy : ∀ g h, y (g * h) = y g ᵥ* (A h).map (Rat.castHom K))
    (hlim : NoZeroLimit K (Function.swap y)) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : (Fin m → I) → ℚ,
      (∀ g, tmat (Fin m) (A g) *ᵥ a = a) ∧
      monos m (y 1) ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  classical
  by_contra! hn
  suffices positiveSpan K (Function.swap y) ≤ absorbable K G from
    one_not_absorbable (this (one_mem_positiveSpan hlim))
  apply Submodule.span_le.mpr
  rintro _ ⟨m, hm, w, rfl⟩ c W hW
  refine ⟨W ⊔ (expr y m c).range, le_sup_left, ?_,
    Submodule.mem_sup_right ⟨_, expr_single y m c w⟩⟩
  refine enlarge _ ?_ _ (expr_shift y A hy m c) ?_ hW
  · intro g
    obtain ⟨h, e⟩ := trans g
    exact ⟨h, (congrArg _ e).trans (tmat_transpose ..)⟩
  · intro x hx
    funext g
    rw [← one_mul g]
    change shift g (expr y m c x) 1 = 0
    rw [expr_shift y A hy, hx]
    exact mul_eq_zero_of_right c (hn m hm x hx)

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_LeviInvariant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating invariant at optimal weight

Apply the separation criterion to a twist of the action of the Levi.
To test the valuative condition, use Cartan decomposition; the obstruction
to tending to zero under diagonal matrices will be convex hull membership
of the scaled twisting character in the residue field tensor's state
polytope, as ensured by optimality.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Matrix
open OAI.NumberTheory.Transcendence.TPower

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {d : ℕ} {p : Cell n → ℕ}

section Valuation

variable {L : Type} [Field L] (O : ValuationSubring L)

omit [Fintype ι] in
lemma lift_integral (g : GLs n L) (hg : g ∈ Levi L p)
    (hi : ∀ i, g i ∈ glInt _ O) :
    ∃ a ∈ Levi O p, mapG O.subtype a = g := by
  choose a ha using hi
  have h : mapG O.subtype a = g := funext ha
  exact ⟨a, mem_Levi_of_mapG O.subtype Subtype.val_injective (h.symm ▸ hg), h⟩

omit [Fintype ι] in
lemma cartan_Levi (g : GLs n L) (hg : g ∈ Levi L p) :
    ∃ a ∈ Levi O p, ∃ b ∈ Levi O p, ∃ u,
      g = mapG O.subtype a * diagG u * mapG O.subtype b := by
  choose h hh k hk u e using fun i => cartan O (hg i)
  obtain ⟨a, ha, ea⟩ := lift_integral O (p := p) h (fun i => (hh i).1) (fun i => (hh i).2)
  obtain ⟨b, hb, eb⟩ := lift_integral O (p := p) k (fun i => (hk i).1) (fun i => (hk i).2)
  exact ⟨a, ha, b, hb, fun z => u z.1 z.2, by rw [ea, eb]; exact funext e⟩

lemma val_char {a : GLs n O} (ha : a ∈ Levi O p) :
    O.valuation (character p (mapG O.subtype a)) = 1 := by
  rw [← map_character]
  exact (O.valuation_eq_one_iff _).mp (character_isUnit ha)

variable {w : Weight n}

lemma weighted_word {m : ℕ} (hp : Scale w d p)
    {z : Word n m} (hz : Scale w m (counts z)) (c : L) (u : Cell n → Lˣ) :
    (∏ l, (c * wtProd (fun a => (u a).val) (z l))) ^ d =
      (c ^ d * character p (diagG u)) ^ m := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← monos_apply, monos_wtProd, character_diagG, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm m d, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul', ← pow_mul', hz.mul_swap hp]

variable [DecidableEq ι]

lemma act_integral_small (x : Tup n → L) (hx : ∀ j, O.valuation (x j) < 1)
    (a : GLs n O) (k : Tup n) :
    O.valuation (act x (mapG O.subtype a) k) < 1 := by
  rw [act_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [map_mul, kron_mapG, Matrix.map_apply]
  have : O.valuation (O.subtype (kron a j k)) ≤ 1 := (O.valuation_le_one_iff _).mpr (kron a j k).2
  exact lt_of_le_of_lt (mul_le_of_le_one_right' this) (hx j)

lemma diag_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Centered (Function.support (IsLocalRing.residue O ∘ x)) w)
    (u : Cell n → Lˣ) (c : L)
    (hc : O.valuation (c ^ d * character p (diagG u)) = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) (diagG u) j) < 1 := by
  intro hn
  obtain ⟨m, z, hs, hz⟩ := hx
  have lt (l : Fin m) : O.valuation (c * wtProd (fun a => (u a).val) (z l)) < 1 := by
    have e : O.valuation (O.subtype (x (z l))) = 1 :=
      (O.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hs l))
    have := hn (z l)
    rwa [act_diagG, Function.comp_apply, mul_left_comm, map_mul, e, one_mul] at this
  have hlt : O.valuation ((c ^ d * character p (diagG u)) ^ m) < 1 := by
    rw [← weighted_word hp hz, map_pow, map_prod]
    refine pow_lt_one₀ zero_le ?_ hp.pos.ne'
    let l : Fin m := ⟨0, hz.pos⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right'
      (Finset.prod_le_one' (fun i _ => (lt i).le))) (lt l)
  rw [map_pow, hc, one_pow] at hlt
  exact lt_irrefl _ hlt

lemma levi_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Optimal (IsLocalRing.residue O ∘ x) w)
    {g : GLs n L} (hg : g ∈ Levi L p) (c : L)
    (hc : c ^ d * character p g = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) g j) < 1 := by
  intro hn
  obtain ⟨a, ha, b, hb, u, rfl⟩ := cartan_Levi O g hg
  have hc' : O.valuation (c ^ d * character p (diagG u)) = 1 := by
    have := congrArg O.valuation hc
    rwa [mul_assoc (mapG _ a), character_mul (mapG_mem_Levi ha O.subtype),
      character_mul (diagG_mem_Levi u), map_mul, map_mul, map_mul,
      val_char O ha, val_char O hb, one_mul, mul_one, map_one, ← map_mul] at this
  have hxa : Optimal (IsLocalRing.residue O ∘ act x a) w := by
    rw [comp_act]
    exact hx.act_Par (mapG_mem_Par (Levi_le_Par (hp.levi_to_weight ha)) _)
  apply diag_nonsmall O hp (act x a) hxa.centered u c hc'
  intro j
  rw [comp_act]
  have ht := act_integral_small O (c • act (O.subtype ∘ x)
    (mapG O.subtype a * diagG u * mapG O.subtype b)) hn b⁻¹ j
  rw [act_smul, ← act_mul, map_inv, mul_inv_cancel_right, act_mul] at ht
  exact ht

end Valuation

variable {K : Type} [Field K] {w : Weight n}

lemma noZeroLimit_twist [DecidableEq ι] {R : Type} [CommRing R] [Algebra K R]
    (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w)
    {g : GLs n R} (hg : g ∈ Levi R p) (c : R) (hc : c ^ d * character p g = 1) :
    NoZeroLimit K (c • act (algebraMap K R ∘ x) g) := by
  intro L _ φ O mem lt
  let f : K →+* O := (φ.comp (algebraMap K R)).codRestrict O mem
  apply levi_nonsmall O hp (f ∘ x) (hx.comp ((IsLocalRing.residue O).comp f))
    (mapG_mem_Levi hg φ) (φ c)
    (by rw [← map_character, ← map_pow, ← map_mul, hc, map_one])
  intro j
  have := lt j
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← Function.comp_apply (f := φ) (g := act _ _),
    comp_act] at this
  exact this

lemma noZeroLimit_family [DecidableEq ι] (hp : Scale w d p) {x : Tup n → K}
    (hx : Optimal x w)
    {I : Type} (g : I → GLs n K) (hg : ∀ i, g i ∈ Levi K p)
    (c : I → K) (hc : ∀ i, (c i) ^ d * character p (g i) = 1) :
    NoZeroLimit K (Function.swap (fun i => c i • act x (g i))) := by
  let e (i : I) := Pi.evalRingHom (fun _ => K) i
  let unpack (k : ℕ) : Gn k (I → K) ≃* (I → Gn k K) :=
    (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv).trans MulEquiv.piUnits
  let G : GLs n (I → K) := fun j => (unpack _).symm (fun i => g i j)
  have hG : G ∈ Levi (I → K) p := fun j => mem_levi.mpr fun _ _ h =>
    funext fun i => mem_levi.mp (hg i j) h
  have hchar : c ^ d * character p G = 1 := by
    funext i
    change e i (_ * _) = 1
    rw [map_mul, map_pow, map_character]
    exact hc i
  have he : Function.swap (fun i => c i • act x (g i)) =
      c • act (algebraMap K (I → K) ∘ x) G := by
    funext j i
    change c i * _ = c i * _
    exact congrArg (c i * ·) (congrFun (comp_act (e i) (algebraMap K (I → K) ∘ x) G).symm j)
  rw [he]
  exact noZeroLimit_twist hp hx hG c hchar

/-! ## Rational points of twisted Levi -/

variable [DecidableEq ι]

lemma exists_fixed [CharZero K] (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℚ,
      Fixed d p a ∧ monos m x ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  let A (z : twists d p) := z.val.1 • kron z.val.2
  let f := Rat.castHom K
  let c (z : twists d p) := f z.val.1
  let g (z : twists d p) := mapG f z.val.2
  let y (z : twists d p) := c z • act x (g z)
  have trans (z : twists d p) : ∃ u, A u = (A z)ᵀ := by
    have ht : (z.val.1, trG z.val.2) ∈ twists d p :=
      ⟨trG_mem_Levi z.prop.1, by simpa only [character_trG] using z.prop.2⟩
    exact ⟨⟨_, ht⟩, rfl⟩
  have equiv (z u : twists d p) : y (z * u) = y z ᵥ* (A u).map f := by
    have e : (A u).map f = c u • kron (g u) := by
      unfold g
      rw [kron_mapG]
      ext
      exact map_mul f _ _
    rw [e, vecMul_smul]
    change f (_ * _) • act x (mapG f (_ * _)) = c u • act (c z • act x (g z)) (g u)
    rw [map_mul, map_mul, act_mul, act_smul, mul_comm, mul_smul]
  have hlim : NoZeroLimit K (Function.swap y) := by
    apply noZeroLimit_family hp hx g (fun z => mapG_mem_Levi z.prop.1 f) c
    intro z
    unfold c g
    rw [← map_character, ← map_pow, ← map_mul, z.prop.2, map_one]
  have ey : y 1 = x := by
    change f 1 • act x (mapG f 1) = x
    rw [map_one, map_one, act_one, one_smul]
  obtain ⟨m, hm, a, ha, hne⟩ := exists_invariant A trans y equiv hlim
  rw [ey] at hne
  exact ⟨m, hm, a, fun c g h k => ha ⟨(c, g), h, k⟩, hne⟩

theorem exists_fixed_int [CharZero K] (hp : Scale w d p)
    {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℤ,
      Fixed d p (ivec ℚ a) ∧ monos m x ⬝ᵥ ivec K a ≠ 0 := by
  obtain ⟨m, hm, b, hb, hne⟩ := exists_fixed hp hx
  obtain ⟨D, hD, a, e⟩ := integer_multiple b
  have eK : ivec K a = (D : K) • (Rat.castHom K ∘ b) := by
    funext i
    simpa [ivec] using congrArg (Rat.castHom K) (e i)
  refine ⟨m, hm, a, ?_, ?_⟩
  · rw [show ivec ℚ a = (D : ℚ) • b from funext e]
    intro c g hg hc
    rw [mulVec_smul, hb c g hg hc]
  · rw [eK, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hne

/-- Test invariance on diagonal matrices to constrain the counts
of each word in the support. -/
lemma Fixed.scale_counts (hp : Scale w d p)
    {m : ℕ} (hm : 0 < m) {a : Word n m → ℚ} (ha : Fixed d p a)
    {z : Word n m} (hz : a z ≠ 0) :
    Scale w m (counts z) := by
  refine ⟨hm, fun i => ?_⟩
  let c : ℚ := 2 ^ p i
  let u (j : Cell n) : ℚˣ := if j = i then Units.mk0 (2 ^ d) (by positivity) else 1
  have eu (f : Cell n → ℕ) : ∏ j, (u j).val ^ f j = ((2 : ℚ) ^ d) ^ f i := by
    simp [u, apply_ite Units.val, ite_pow]
  have hu : (c⁻¹) ^ d * character p (diagG u) = 1 := by
    rw [character_diagG, eu]
    unfold c
    rw [inv_pow, pow_right_comm, inv_mul_cancel₀ (by positivity)]
  have eq := congrFun (ha c⁻¹ (diagG u) (diagG_mem_Levi u) hu) z
  rw [tmat_smul, Fintype.card_fin, tmat_kron_diagG, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_diagonal, eu, inv_pow, inv_mul_eq_iff_eq_mul₀ (by unfold c; positivity)] at eq
  unfold c at eq
  rw [← pow_mul, ← pow_mul] at eq
  have h := (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective (mul_right_cancel₀ hz eq)
  have := congrArg (Nat.cast (R := ℚ)) h
  rw [Nat.cast_mul, Nat.cast_mul, hp.cast, mul_assoc, mul_comm (w i)] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.pos.ne') this

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_TensorCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tensor certificate

We prove `tensorPrinciple` using separation and the Levi invariant.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Module Matrix
open OAI.NumberTheory.Transcendence.TPower

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : Weight n} {m d : ℕ} {p : Cell n → ℕ}
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

/-! ## Polynomial extension of invariance -/

section
variable [DecidableEq ι] {a : Word n m → ℤ}

lemma map_transport (f : R →+* S) (a : Word n m → ℤ) (g : GLs n R) (z : Word n m) :
    f (transport a g z) = transport a (mapG f g) z := by
  unfold transport
  have h : f ∘ ivec R a = ivec S a := funext fun z => map_intCast f (a z)
  rw [RingHom.map_mulVec, h, kron_mapG, tmat_map]

lemma Fixed.interpolate (ha : Fixed d p (ivec ℚ a))
    {J : Type} (f : MvPolynomial J ℚ →+* S) (g : GLs n (MvPolynomial J ℚ))
    (hg : g ∈ Levi _ p) (hc : character p g = 1) :
    transport a (mapG f g) = ivec S a := by
  funext z
  have : transport a g z = (a z : MvPolynomial J ℚ) := by
    apply MvPolynomial.funext
    intro x
    let e := MvPolynomial.eval x
    have h := ha 1 _ (mapG_mem_Levi hg e) (by rw [← map_character, hc]; simp)
    rw [one_smul] at h
    rw [map_transport, map_intCast]
    exact congrFun h z
  rw [← map_transport, this, map_intCast]
  rfl

end

/-! ## Upper triangular change of basis -/

omit [Fintype ι] in
lemma Tri.par {g : GLs n R} (hg : Tri g) (hw : Increasing w) :
    g ∈ Par R w :=
  fun i => mem_par.mpr fun _ _ h => mem_par.mp (hg i) ((hw i).reflect_lt h)

omit [Fintype ι] in
lemma Tri.unit {g : GLs n K} (hg : Tri g) (a : Cell n) :
    IsUnit (diagVals g a) := by
  have h := (g a.1).isUnit
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular (hg a.1), IsUnit.prod_iff] at h
  exact h _ (Finset.mem_univ a.2)

lemma generic_unipotent (p : Cell n → ℕ) :
    ∃ g ∈ Levi (MvPolynomial (Entries n) ℚ) p, character p g = 1 ∧
      ∀ i j k, slot p i j = slot p i k →
        g i j k = if j < k then MvPolynomial.X ⟨i, j, k⟩ else (1 : Mat (n i) (n i) _) j k := by
  let A : Matrices n (MvPolynomial (Entries n) ℚ) := fun i => of fun j k =>
    if j < k ∧ slot p i j = slot p i k then MvPolynomial.X ⟨i, j, k⟩
    else (1 : Mat (n i) (n i) _) j k
  have fits (i) : (Pattern.full _).Fits (A i) :=
    fun _ _ h => ite_eq_right fun h' => h h'.1
  let g := fun i => Matrix.GeneralLinearGroup.mk'' (A i) (by rw [(fits i).det]; exact isUnit_one)
  refine ⟨g, ?_, Finset.prod_eq_one ?_, ?_⟩
  · refine fun i => mem_levi.mpr fun j k h => ?_
    change A i j k = 0
    simp [A, h, ne_of_apply_ne _ h]
  · intro i _
    have upper : (A i).BlockTriangular id :=
      N_le_par monotone_id (show g i ∈ Gn.N _ _ from fits i)
    change charOne (slot p i) (A i) = 1
    simp [charOne_of_upper _ upper, (fits i).diag]
  · intro i j k h
    change A i j k = _
    simp [A, h]

variable [DecidableEq ι] {a : Word n m → ℤ}

/-- Replace upper triangular g, keeping its same-weight blocks, by a
Levi factor fixing a times a diagonal. -/
lemma Fixed.replace [CharZero K] (hp : Scale w d p) (ha : Fixed d p (ivec ℚ a))
    {g : GLs n K} (hg : Tri g) :
    ∃ h ∈ Levi K w, transport a h = ivec K a ∧
      ∃ u : Cell n → Kˣ, (∀ i, (u i).val = diagVals g i) ∧
        ∀ i j k, slot w i j = slot w i k → g i j k = (h * diagG u) i j k := by
  let u := fun i => (hg.unit i).unit
  obtain ⟨b, hb, hc, he⟩ := generic_unipotent p
  let f := MvPolynomial.eval₂Hom (Rat.castHom K)
    (fun z : Entries n => g z.1 z.2.1 z.2.2 / (u ⟨z.1, z.2.2⟩).val)
  refine ⟨mapG f b, mapG_mem_Levi (hp.levi_to_weight hb) f, ha.interpolate f b hb hc,
    u, fun _ => rfl, fun i j k hjk => ?_⟩
  rw [Pi.mul_apply, Units.val_mul, diagG, Gn.val_diag, mul_diagonal]
  change g i j k = f (b i j k) * (u ⟨i, k⟩).val
  rw [he i j k (hp.eq_iff.mpr hjk)]
  rcases lt_trichotomy j k with h|rfl|h
  · simp [h, f]
  · rw [ite_eq_right (lt_irrefl _), one_apply_eq, map_one, one_mul]
    rfl
  · rw [ite_eq_right h.not_gt, one_apply_ne h.ne', map_zero, zero_mul]
    exact mem_par.mp (hg i) h

variable {c : Cell n → ℕ}

lemma contract_act (x : Tup n → R) (g : GLs n R) :
    contract a (act x g) = monos m x ⬝ᵥ transport a g := by
  rw [contract, transport, monos_act, dotProduct_mulVec]

lemma contract_diagG (hc : WithCounts a c) (x : Tup n → R) (u : Cell n → Rˣ) :
    contract a (act x (diagG u)) = contract a x * ∏ i, (u i).val ^ c i := by
  rw [contract_act, transport, tmat_kron_diagG, contract, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mulVec_diagonal]
  by_cases hz : a z = 0
  · simp [ivec, hz]
  rw [hc z hz, mul_comm _ (ivec R a z), mul_assoc]

lemma Fixed.equivariant [CharZero K] (hp : Scale w d p) (ha : Fixed d p (ivec ℚ a))
    (hm : 0 < m) (hc : WithCounts a c)
    (hw : Increasing w) {x : Tup n → K} (hx : Feasible (Function.support x) w)
    {g : GLs n K} (hg : Tri g) :
    contract a (act x g) = contract a x * ∏ i, diagVals g i ^ c i := by
  obtain ⟨h, hh, htr, u, hu, he⟩ := ha.replace hp hg
  have hpar := Levi_le_Par ((Levi K w).mul_mem hh (diagG_mem_Levi u))
  trans contract a (act x (h * diagG u))
  · unfold contract dotProduct
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : a z = 0
    · simp [ivec, hz]
    have hscale := ha.scale_counts hp hm (show ivec ℚ a z ≠ 0 by simpa [ivec])
    rw [monos_act_congr_blocks (hg.par hw) hpar he hx hscale.cast]
  rw [act_mul, contract_diagG hc, contract_act, htr]
  simp [hu, contract]

lemma goodContract_exists [CharZero K] (hw : Increasing w)
    {x : Tup n → K} (hx : Optimal x w) : Nonempty (GoodContract x) := by
  obtain ⟨d, _, _, hp⟩ := hx.centered
  obtain ⟨m, hm, a, ha, hne⟩ := exists_fixed_int hp hx
  have scale (z : Word n m) (hz : a z ≠ 0) : Scale w m (counts z) :=
    ha.scale_counts hp hm (by simpa [ivec])
  obtain ⟨z, hz⟩ : ∃ z, a z ≠ 0 := by
    by_contra! hn
    exact hne (by simp [dotProduct, ivec, hn])
  have hc : WithCounts a (counts z) := fun b hb =>
    funext fun i =>
      Nat.cast_injective (R := ℚ) (((scale b hb).cast i).trans ((scale z hz).cast i).symm)
  exact ⟨⟨m, hm, a, counts z, hc, (scale z hz).increasing hw, counts_sum z, hne,
    fun _ => ha.equivariant hp hm hc hw hx.feasible⟩⟩

/-! ## Valuative estimates -/

/-! ## Conclusion -/

variable {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {t : MultilinearMap K E K} (e : ∀ i, Basis (Fin (n i)) K (E i))

theorem tensorPrinciple : TensorPrinciple where
  exists_cert := by
    intro K ι _ _ _ E _ _ _ n hdim t ht
    classical
    let e := fun i => Module.finBasisOfFinrankEq K (E i) (hdim i)
    obtain ⟨w, hw, g, h⟩ := exists_optimal (coords_ne e ht)
    choose f hf using fun i => changeMatrix_surj (e i) (g i)
    rw [← funext hf, act_coords] at h
    obtain ⟨b⟩ := goodContract_exists hw h
    exact ⟨b.cert f⟩
  triangulate := triangulate

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_BoxComparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.instFiniteSubtypeMemSubmoduleProductsLeOfFinite _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.instFiniteSubtypeMemSubmoduleProductsOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.instFiniteSubtypeMvPolynomialMemSubmoduleSpace
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coefficient boxes and their slow dimension growth. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

variable {k}

variable {S : Finset R} {m n : ℕ}

lemma one_le_pencil (x : R) : 1 ≤ pencil k x :=
  Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))

lemma one_le_prod_pencil : 1 ≤ ∏ x ∈ S, pencil k x :=
  Finset.one_le_prod' fun _ _ => one_le_pencil _

lemma one_le_box : 1 ≤ box k S n :=
  one_le_pow_of_one_le' one_le_prod_pencil _

lemma box_mono (h : m ≤ n) : box k S m ≤ box k S n :=
  pow_le_pow_right' one_le_prod_pencil h

lemma box_mul : box k S m * box k S n = box k S (m + n) :=
  (pow_add _ _ _).symm

lemma cost_le_box (r : ℝ) : cost k S r ≤ box k S ⌊r⌋₊ := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cost_eq_bot hr]; exact bot_le
  rw [cost_eq_pow hr]
  apply pow_le_pow_left'
  rw [Submodule.span_le]
  rintro x (rfl | hx)
  · exact Submodule.one_le.mp one_le_prod_pencil
  · have le : pencil k x ≤ ∏ y ∈ S, pencil k y :=
      Finset.single_le_prod' (fun _ _ => one_le_pencil _) hx
    exact le (Submodule.subset_span (by simp))

lemma box_le_cost : box k S n ≤ cost k S (S.card * (n : ℝ)) := by
  rw [cost_eq_pow (by positivity), ← Nat.cast_mul, Nat.floor_natCast, pow_mul]
  apply pow_le_pow_left'
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro x hx
  apply Submodule.span_mono
  exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr hx)

instance instFiniteSubtypeMemSubmoduleBox : Module.Finite k (box k S n) :=
  Submodule.finiteDimensional_of_le box_le_cost

lemma pencil_fg (x : R) : (pencil k x).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)

lemma pencil_mul (x : R) (V : Submodule k R) :
    pencil k x * V = V ⊔ V.map (LinearMap.mulLeft k x) := by
  rw [pencil, Submodule.span_insert, ← Submodule.one_eq_span, Submodule.sup_mul,
    one_mul, Submodule.span_singleton_mul]
  rfl

lemma concavity {U V : Submodule k R} [Module.Finite k V] (f : R →ₗ[k] R)
    (h : U ≤ V) (hf : U.map f ≤ V) :
    finrank k ↥(V ⊔ V.map f) + finrank k U ≤ 2 * finrank k V := by
  obtain ⟨Q, hQ⟩ := U.exists_isCompl
  let C := Q ⊓ V
  have h1 : U ⊔ C = V := by rw [← sup_inf_assoc_of_le Q h, hQ.sup_eq_top, top_inf_eq]
  have h2 : U ⊓ C = ⊥ := (hQ.disjoint.mono_right inf_le_left).eq_bot
  have h3 : V ⊔ V.map f = V ⊔ C.map f := by
    nth_rw 2 [← h1]
    rw [Submodule.map_sup, ← sup_assoc, sup_eq_left.mpr hf]
  rw [h3]
  have := Submodule.finiteDimensional_of_le h
  have := Submodule.finiteDimensional_of_le (show C ≤ V from inf_le_right)
  have h4 : finrank k V = finrank k U + finrank k C := by
    have e := U.finrank_sup_add_finrank_inf_eq C
    rw [h1, h2] at e
    simpa using e
  have h5 := V.finrank_sup_add_finrank_inf_eq (C.map f)
  have h6 := Submodule.finrank_map_le f C
  omega

lemma concave_ratio (a : ℕ → ℝ) (hz : a 1 ≤ 2 * a 0)
    (ha : ∀ i : ℕ, a (i+2) + a i ≤ 2 * a (i+1)) (hmn : m ≤ n) :
    a n ≤ ((n+1 : ℝ)/(m+1 : ℝ)) * a m := by
  have step (i : ℕ) : a (i+1) * (i+1) ≤ a i * ((i+1) + 1) := by
    induction i with
    | zero => push_cast; linear_combination hz
    | succ i ih =>
      push_cast
      linear_combination ((i : ℝ) + 2) * ha i + ih
  have anti : Antitone (fun i : ℕ => a i / (i+1 : ℝ)) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    exact step _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (a m)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp (anti hmn)

lemma pencil_ratio (x : R) (V : Submodule k R) (hV : V.FG) (hmn : m ≤ n) :
    (finrank k ↥(pencil k x ^ n * V) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) * finrank k ↥(pencil k x ^ m * V) := by
  let W := fun i => pencil k x ^ i * V
  let f := LinearMap.mulLeft k x
  have (i : ℕ) : Module.Finite k (W i) :=
    Module.Finite.iff_fg.mpr (((pencil_fg x).pow _).mul hV)
  have succ (i : ℕ) : W (i+1) = W i ⊔ (W i).map f := by
    unfold W
    rw [pow_succ', mul_assoc, pencil_mul]
  refine concave_ratio (fun i => finrank k (W i)) ?_ ?_ hmn
  · rw [succ 0]
    have e := concavity (V := W 0) f (U := ⊥) bot_le (by simp)
    exact_mod_cast (Nat.le_add_right _ _).trans e
  · intro i
    rw [succ (i+1)]
    have w : W i ⊔ (W i).map f ≤ W (i+1) := (succ _).ge
    exact_mod_cast concavity f (sup_le_iff.mp w).1 (sup_le_iff.mp w).2

lemma box_ratio_mul (hmn : m ≤ n) (V : Submodule k R) (hV : V.FG) :
    (finrank k ↥(box k S n * V) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) ^ S.card * finrank k ↥(box k S m * V) := by
  classical
  induction S using Finset.induction_on generalizing V with
  | empty =>
    unfold box
    rw [Finset.prod_empty, one_pow, one_pow, Finset.card_empty, pow_zero, one_mul, one_mul]
  | @insert x S hx ih =>
    have e (i : ℕ) :
        box k (insert x S) i * V = pencil k x ^ i * (box k S i * V) := by
      unfold box
      rw [Finset.prod_insert hx, mul_pow, mul_assoc]
    rw [e, e, Finset.card_insert_of_notMem hx, pow_succ', mul_assoc]
    have h : (box k S n).FG := Module.Finite.iff_fg.mp inferInstance
    apply (pencil_ratio x _ (h.mul hV) hmn).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_left_comm (pencil _ _ ^ _) (box k S n),
      mul_left_comm (pencil _ _ ^ _) (box k S m)]
    exact ih _ (((pencil_fg x).pow m).mul hV)

lemma box_ratio (hmn : m ≤ n) :
    (finrank k (box k S n) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) ^ S.card * finrank k (box k S m) := by
  have h : (1 : Submodule k R).FG := by
    rw [Submodule.one_eq_span]
    exact Submodule.fg_span (Set.finite_singleton _)
  have e := box_ratio_mul (S := S) hmn _ h
  rw [mul_one, mul_one] at e
  exact e

lemma box_mono_gens {S' : Finset R} (h : S' ⊆ S) : box k S' n ≤ box k S n := by
  apply pow_le_pow_left'
  exact Finset.prod_le_prod_of_subset_of_one_le' h (fun _ _ _ => one_le_pencil _)

lemma cost_le_box_nat : cost k S n ≤ box k S n := by
  apply le_trans (cost_le_box _)
  rw [Nat.floor_natCast]

lemma box_compare {L : ℕ} (hS : S.card ≤ L)
    {S' : Finset R} (hS' : S'.card ≤ L)
    (hc : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ))) :
    finrank k (box k S n) ≤ (L + 1) ^ (2*L + 1) * finrank k (box k S' n) := by
  obtain ⟨c, hcl, hc⟩ := hc
  let r := (L + 1) * n
  have hr : n ≤ (L + 1) * r := by
    unfold r; rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h1 : box k S n ≤ cost k S r := by
    apply le_trans box_le_cost
    apply cost_mono
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right n (hS.trans (Nat.le_succ _)))
  apply le_trans (Submodule.finrank_mono h1)
  apply le_trans (hc r)
  rw [pow_succ', mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Submodule.finrank_mono cost_le_box_nat)
  apply le_trans (Submodule.finrank_mono (box_mono (Nat.mul_le_mul_right _ hcl)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply le_trans (box_ratio hr)
  gcongr
  rw [pow_mul]
  have hl : 1 ≤ ((L : ℝ) + 1)^2 := one_le_pow₀ (by simp)
  apply le_trans _ (pow_le_pow_right₀ hl hS')
  gcongr
  rw [div_le_iff₀ (by positivity)]
  unfold r; push_cast
  linear_combination hl

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_CoefficientSpaces
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Linear algebra for approximate-invariance path gluing and coefficient spaces. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]

section Path

variable {V : Type} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
variable {A B : Submodule k V} [Module.Finite k B]

lemma path_one (hAB : A ≤ B)
    (l : List (Module.End R V))
    (hl : ∀ t ∈ l, Function.Injective t ∧ Set.MapsTo t A B) :
    ∃ C : Submodule k V, C ≤ A ∧
      finrank k A ≤ finrank k C + l.length * (finrank k B - finrank k A) ∧
      ∀ x ∈ C, ∃ y ∈ A, l.prod y = x := by
  induction l with
  | nil => exact ⟨A, le_rfl, Nat.le_add_right _ _, fun x hx => ⟨x, hx, rfl⟩⟩
  | cons t l ih =>
    obtain ⟨C, hCA, hr, hx⟩ := ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu))
    obtain ⟨hinj, hm⟩ := hl t (List.mem_cons_self ..)
    let f := t.restrictScalars k
    let D := C.map f
    have hDB : D ≤ B := by
      rintro _ ⟨x, hxC, rfl⟩
      exact hm (hCA hxC)
    refine ⟨A ⊓ D, inf_le_left, ?_, ?_⟩
    · have := Submodule.finiteDimensional_of_le hAB
      have := Submodule.finiteDimensional_of_le hDB
      have h1 := A.finrank_sup_add_finrank_inf_eq D
      have h2 := Submodule.finrank_mono (sup_le hAB hDB)
      have h3 : finrank k C = finrank k D := (C.equivMapOfInjective f hinj).finrank_eq
      rw [List.length_cons, Nat.succ_mul]
      omega
    · rintro _ ⟨-, x, hxC, rfl⟩
      obtain ⟨y, hyA, rfl⟩ := hx x hxC
      exact ⟨y, hyA, by rw [List.prod_cons]; rfl⟩

variable {ι : Type} {L : ℕ}

lemma path_many (hAB : A ≤ B)
    (l : ι → List (Module.End R V))
    (hlen : ∀ i, (l i).length ≤ L)
    (hl : ∀ i, ∀ t ∈ l i, Function.Injective t ∧ Set.MapsTo t A B)
    (s : Finset ι) :
    ∃ C : Submodule k V, C ≤ A ∧
      finrank k A ≤ finrank k C + s.card * (L * (finrank k B - finrank k A)) ∧
      ∀ i ∈ s, ∀ x ∈ C, ∃ y ∈ A, (l i).prod y = x := by
  classical
  have := Submodule.finiteDimensional_of_le hAB
  induction s using Finset.induction_on with
  | empty => exact ⟨A, le_rfl, Nat.le_add_right _ _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C, hC, hr, hx⟩ := ih
    obtain ⟨D, hD, hr', hx'⟩ := path_one hAB (l i) (hl i)
    refine ⟨C ⊓ D, inf_le_left.trans hC, ?_, ?_⟩
    · have := Submodule.finiteDimensional_of_le hC
      have := Submodule.finiteDimensional_of_le hD
      have h1 := C.finrank_sup_add_finrank_inf_eq D
      have h2 := Submodule.finrank_mono (sup_le hC hD)
      have h3 := Nat.mul_le_mul_right (finrank k B - finrank k A) (hlen i)
      rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
      omega
    · intro j hj x hxCD
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hx' x hxCD.2
      · exact hx j hj x hxCD.1

lemma glue [Fintype ι] (hAB : A ≤ B)
    {K : ℕ} {A' : Submodule k V} (hA' : A' ≤ A)
    (hsize : finrank k A ≤ K * finrank k A')
    (hgap : (K * L ^ 2) * finrank k B < (K * L ^ 2 + 1) * finrank k A)
    (l : ι → List (Module.End R V)) (hi : Fintype.card ι ≤ L)
    (hlen : ∀ i, (l i).length ≤ L)
    (hl : ∀ i, ∀ t ∈ l i, Function.Injective t ∧ Set.MapsTo t A B) :
    ∃ x : V, x ≠ 0 ∧ x ∈ A' ∧ ∀ i, ∃ y ∈ A, (l i).prod y = x := by
  obtain ⟨C, hC, hr, hx⟩ := path_many hAB l hlen hl Finset.univ
  have := Submodule.finiteDimensional_of_le hAB
  have := Submodule.finiteDimensional_of_le hA'
  have := Submodule.finiteDimensional_of_le hC
  have hc : 0 < finrank k ↥(A' ⊓ C) := by
    rw [Finset.card_univ, ← mul_assoc] at hr
    have hL : Fintype.card ι * L ≤ L ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ hi
    have h1 : finrank k A ≤ finrank k C + L ^ 2 * (finrank k B - finrank k A) :=
      hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) _)
    have h2 : L ^ 2 * (finrank k B - finrank k A) < finrank k A' := by
      have h3 := Nat.mul_le_mul_left (K * L ^ 2) (Submodule.finrank_mono hAB)
      by_contra! hh
      have h4 := hsize.trans (Nat.mul_le_mul_left K hh)
      rw [← mul_assoc, Nat.mul_sub] at h4
      rw [Nat.succ_mul] at hgap
      omega
    have h3 := Submodule.finrank_mono (sup_le hA' hC)
    have h4 := A'.finrank_sup_add_finrank_inf_eq C
    omega
  have := Module.finrank_pos_iff.mp hc
  obtain ⟨x, hx0⟩ := exists_ne (0 : ↥(A' ⊓ C))
  exact ⟨x, fun h => hx0 (Subtype.ext h), x.prop.1, fun i => hx i (Finset.mem_univ _) x x.prop.2⟩

end Path

section Spaces
open MvPolynomial
variable {σ : Type} (s : Finset (σ →₀ ℕ)) (b : (σ →₀ ℕ) → Submodule k R)

lemma finrank_space [∀ e, Module.Finite k (b e)] :
    finrank k (space s b) = ∑ e ∈ s, finrank k (b e) := by
  rw [(coeffsEquiv s b).finrank_eq, finrank_pi_fintype]
  exact Finset.sum_attach s (fun e => finrank k (b e))

end Spaces

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_DimensionEstimate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.instFiniteSubtypeMemSubmoduleProductsLeOfFinite _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.instFiniteSubtypeMemSubmoduleProductsOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! From concentration to simultaneous small images. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial Module Real

variable {I : Type} [Fintype I] {m p : ℕ} {D E δ τ H : ℝ} {g : Finset (Exps I m)}
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {S : Finset R}

lemma dev_le_err {e : Exps I m} (he : shiftEn p e ≤ E) :
    dev p D e ≤ err p D E e :=
  le_add_of_nonneg_right (sub_nonneg.mpr he)

lemma err_nonneg {e : Exps I m} (he : shiftEn p e ≤ E) : 0 ≤ err p D E e := by
  refine le_trans ?_ (dev_le_err he)
  unfold dev
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

variable {n : ℕ}

lemma move_maps {t : Module.End R (MvPolynomial (I × Fin m) R)}
    (ht : Move k S p D H t)
    (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E) (hH : 0 ≤ H) :
    Set.MapsTo t
      (space (good g p D E τ) (fun _ => box k S n))
      (space g (fun f => box k S (n + bump p D E H τ f))) := by
  intro x hx
  rw [x.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
  have heE := (hg e).mp heg
  have sm : monomial e (x.coeff e) = x.coeff e • (monomial e 1) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [sm, map_smul]
  constructor
  · intro f hf
    exact (hg f).mpr ((ht.energy e f (support_smul hf)).trans heE)
  · intro f
    beta_reduce
    rw [coeff_smul, smul_eq_mul, ← box_mul]
    apply Submodule.mul_mem_mul (hx.2 e)
    apply cost_le_box
    refine cost_mono ?_ (ht.coeff_mem e f)
    apply mul_le_mul_of_nonneg_left _ hH
    unfold err
    have h := (dev_le_err heE).trans heτ
    linear_combination h + heE

lemma space_typical (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E)
    (hc : S.card * (n : ℝ) ≤ δ * D) (hw : τ * D ≤ δ * D)
    {x : MvPolynomial (I × Fin m) R}
    (hx : x ∈ space (good g p D E τ) (fun _ => box k S n)) :
    Typical k S p D δ x where
  wt e he i := by
    obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
    apply le_trans _ (heτ.trans hw)
    apply le_trans _ (dev_le_err ((hg e).mp heg))
    exact Finset.single_le_sum (f := fun i => |rowWt p i e - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  coeff_mem e := cost_mono hc (box_le_cost (hx.2 e))

variable {α b : ℝ} {L : ℕ}

lemma ratio (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hb : b = L * H / α) (hn : α * D ≤ n + 1) (hS : S.card ≤ L)
    {e : Exps I m} (he : shiftEn p e ≤ E) :
    (finrank k (box k S (n + bump p D E H τ e)) : ℝ) ≤
      exp (b * τ) * exp (b * (err p D E e / D)) * finrank k (box k S n) := by
  have hp := err_nonneg (D := D) he
  let y := H * (τ * D + err p D E e)
  have hy : 0 ≤ y := mul_nonneg hH (add_nonneg (mul_nonneg hτ.le hD.le) hp)
  apply le_trans (box_ratio (Nat.le_add_right _ _))
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : ((n : ℝ) + bump p D E H τ e + 1)/(n+1) ≤ exp (y/(α*D)) := by
    rw [add_right_comm, add_div, div_self (by positivity), add_comm]
    apply le_trans _ (add_one_le_exp _)
    gcongr
    exact Nat.floor_le hy
  rw [Nat.cast_add]
  apply le_trans (pow_le_pow_left₀ (by positivity) h _)
  rw [← exp_nat_mul, ← exp_add]
  apply exp_le_exp.mpr
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity))
  rw [hb]
  unfold y
  exact le_of_eq (by field_simp)

lemma atScale (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hτδ : τ ≤ δ) (hαδ : L * α ≤ δ)
    (hb : b = L * H / α)
    (conc : Concentrated I m p D b τ ((reserve L : ℝ) * exp (b * τ)) ((reserve L : ℝ) + 1)) :
    AtScale' I m p D L H δ := by
  obtain ⟨E, g, hg, hgap⟩ := conc
  intro k _ R _ _ _ S hS S' hS' hc A _ hA l hlen hl
  let n := ⌊α * D⌋₊
  have hn : α * D ≤ n + 1 := (Nat.lt_floor_add_one _).le
  have hcost : S.card * (n : ℝ) ≤ δ * D := calc
    _ ≤ L * (α * D) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr
  let U := space (good g p D E τ) (fun _ => box k S n)
  let V := space g (fun e => box k S (n + bump p D E H τ e))
  have hUV : U ≤ V := fun _ hx =>
    ⟨hx.1.trans (Finset.filter_subset _ _),
      fun e => box_mono (Nat.le_add_right _ _) (hx.2 e)⟩
  have hUVgap : reserve L * finrank k V < (reserve L + 1) * finrank k U := by
    have hpos : 0 < (finrank k (box k S n) : ℝ) := by
      rw [Nat.cast_pos, finrank_pos_iff]
      exact ⟨⟨⟨1, Submodule.one_le.mp one_le_box⟩, 0,
        fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
    unfold V U
    rw [finrank_space, finrank_space, Finset.sum_const, smul_eq_mul]
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    have bound := Finset.sum_le_sum fun e he =>
      ratio (k := k) hD hτ hH hα hb hn hS ((hg e).mp he)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at bound
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity))
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right hgap hpos
  let U' := space (good g p D E τ) (fun _ => box k S' n)
  have hU' : U' ≤ U := fun _ hx => ⟨hx.1, fun e => box_mono_gens hS' (hx.2 e)⟩
  have hsize : finrank k U ≤ (L+1)^(2*L+1) * finrank k U' := by
    unfold U U'
    rw [finrank_space, finrank_space, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    exact box_compare hS ((Finset.card_le_card hS').trans hS) hc
  obtain ⟨x, hx0, hx, hy⟩ := glue hUV hU' hsize hUVgap l hA hlen fun i t ht =>
    ⟨(hl _ _ ht).inj, move_maps (hl _ _ ht) hg hH⟩
  have typ : ∀ z ∈ U, Typical k S p D δ z := fun _ =>
    space_typical hg hcost (mul_le_mul_of_nonneg_right hτδ hD.le)
  refine ⟨x, hx0, space_typical hg ?_ (mul_le_mul_of_nonneg_right hτδ hD.le) hx, fun i => ?_⟩
  · apply le_trans _ hcost
    gcongr
  obtain ⟨y, hy, h⟩ := hy i
  exact ⟨y, typ y hy, h⟩

open Filter Topology in
lemma of_concentration (hc : Concentration) : LongJets' := by
  intro I _ L H hH δ hδ
  let α := δ / (L + 1)
  have hα : 0 < α := by unfold α; positivity
  have hαδ : L * α ≤ δ := by
    unfold α
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (L : ℝ)]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  let b := L * H / α
  have hb : 0 ≤ b := by unfold b; positivity
  have hc0 : Continuous (fun τ => (reserve L : ℝ) * exp (b * τ)) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  have hlt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (reserve L : ℝ) * exp (b * τ) < (reserve L : ℝ) + 1 := by
    exact ((hc0.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show _ < (reserve L : ℝ) + 1 from by simp))
  obtain ⟨τ, hltτ, hτ, hτδ⟩ := (hlt.and (Ioc_mem_nhdsGT hδ)).exists
  obtain ⟨m₀, h⟩ := hc I b τ _ _ hb hτ (by positivity) hltτ
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨T₀, h⟩ := h m hm
  refine ⟨max T₀ 1, fun T p hT hp => ?_⟩
  obtain ⟨hT₁, hT₂⟩ := max_le_iff.mp hT
  exact atScale (by positivity) hτ hH hα hτδ hαδ rfl (h T p hT₁ hp)

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_ExponentialMoment
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential moment by product geometric masses

Take rate `q` and independent geometrics in all slots, together with
an extra geometric on ℕ playing the role of slack. Give mass
`exp(-q * (energy + slack))` before normalization.

In `tilt_total` we bound the exponential moment of
`(q/2) * (deviation + slack)`, deviation counting one absolute value
per row around `D = (odd harmonic sum)/q`. This choice is natural
from the continuous analogue with exponentials replacing geometrics:
the row mean there is D. Our mgf estimate reduces entirely to geometric
series. We do both signs of each row deviation and use (a) smallness
of q to handle discreteness, (b) bounded sum of inverse squares.
The downstream argument will condition on energy+slack, giving a
*uniform* distribution on some energy simplex.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

lemma hasSum_pair {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {u v : ℝ}
    (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun x : ι × κ => f x.1 * g x.2) (u * v) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.abs hg.summable.abs)

lemma hasSum_table {ι κ : Type} [Fintype ι] {f : ι → κ → ℝ} {a : ι → ℝ}
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · simp
    simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (α := ι) _ i]
    have z := ih _ (hn ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
      (fun j : {j // j ≠ i} => h j) rfl
    have hh := (Equiv.piSplitAt i (fun _ => κ)).hasSum_iff.mpr (hasSum_pair (h i) z)
    exact hh

namespace Tilt

variable {α β : Type} {f g : α → ℝ} {c : ℝ}

lemma mono {d : ℝ} (h : Tilt f g c) (hle : c ≤ d) : Tilt f g d := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  exact ⟨_, _, hx, hx', hy', h.trans (by gcongr)⟩

lemma pair {f' g' : β → ℝ} {c' : ℝ} (h : Tilt f g c) (h' : Tilt f' g' c') :
    Tilt (fun a : α × β => f a.1 + f' a.2) (fun a => g a.1 + g' a.2) (c * c') := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨u, v, hu, hu', hv', h'⟩ := h'
  refine ⟨_, _, mul_pos hx hu, ?_, (hasSum_pair hy' hv').congr_fun ?_, ?_⟩
  · simp_rw [exp_add]
    exact (hasSum_pair hx' hu' :)
  · intro a
    rw [add_add_add_comm, exp_add]
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h h' (hv'.nonneg fun _ => (exp_pos _).le)
      ((hy'.nonneg fun _ => (exp_pos _).le).trans h)

lemma table {ι : Type} [Fintype ι] {f g : ι → α → ℝ} {c : ι → ℝ}
    (h : ∀ i, Tilt (f i) (g i) (c i)) :
    Tilt (fun x : ι → α => ∑ i, f i (x i)) (fun x => ∑ i, g i (x i)) (∏ i, c i) := by
  choose x y hx hx' hy' h using h
  refine ⟨∏ i, x i, ∏ i, y i, Finset.prod_pos fun i _ => hx i, ?_, ?_, ?_⟩
  · simp_rw [exp_sum]
    exact (hasSum_table hx' :)
  · simp_rw [← Finset.sum_add_distrib, exp_sum]
    exact (hasSum_table hy' :)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => (hy' i).nonneg fun _ => (exp_pos _).le)
      fun i _ => h i

lemma equiv (e : β ≃ α) {f' g' : β → ℝ} (h : Tilt f g c)
    (hf : ∀ b, f' b = f (e b)) (hg : ∀ b, g' b = g (e b)) : Tilt f' g' c := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  refine ⟨_, _, hx, ?_, ?_, h⟩
  · simp_rw [hf]
    exact (e.hasSum_iff.mpr hx' :)
  · simp_rw [hf, hg]
    exact (e.hasSum_iff.mpr hy' :)

lemma either {g₁ g₂ : α → ℝ} (h₁ : Tilt f g₁ c) (h₂ : Tilt f g₂ c)
    (hg : ∀ a, g a = g₁ a ∨ g a = g₂ a) : Tilt f g (2 * c) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h₁
  obtain ⟨u, v, _, hu', hv', h'⟩ := h₂
  obtain rfl := hx'.unique hu'
  have he : ∀ a, exp (f a + g a) ≤ exp (f a + g₁ a) + exp (f a + g₂ a) := by
    intro a
    rcases hg a with he|he
    · rw [he]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [he]; exact le_add_of_nonneg_left (exp_pos _).le
  have hs := hy'.add hv'
  have ht := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) he hs.summable
  refine ⟨_, _, hx, hx', ht.hasSum, (ht.tsum_le_tsum he hs.summable).trans ?_⟩
  rw [hs.tsum_eq, mul_assoc, two_mul]
  exact add_le_add h h'

end Tilt

lemma base_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - exp (-a) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))

lemma Z_pos {a : ℝ} (ha : 0 < a) : 0 < Z a := inv_pos.mpr (base_pos ha)

lemma hasSum_Z {a : ℝ} (ha : 0 < a) : HasSum (fun n : ℕ => exp (-(n * a))) (Z a) := by
  simp_rw [← mul_neg, exp_nat_mul]
  exact hasSum_geometric_of_lt_one (exp_pos _).le (sub_pos.mp (base_pos ha))

lemma Z_lo {a : ℝ} (ha : 0 < a) : 1/a ≤ Z a := by
  simpa only [Z, one_div] using one_div_le_one_div_of_le (base_pos ha)
    (show 1 - exp (-a) ≤ a by linarith [add_one_le_exp (-a)])

lemma Z_hi {a : ℝ} (ha : 0 < a) : Z a ≤ exp a / a := by
  rw [Z, inv_eq_one_div, div_le_div_iff₀ (base_pos ha) ha, one_mul,
    mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  exact le_sub_iff_add_le.mpr (add_one_le_exp a)

lemma tilt_correction (t : ℝ) (ht : t ≤ 1/2) :
    1 / (1 - t) ≤ exp (t + 2*t^2) := by
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  have : 0 ≤ t^2 * (1 - 2*t) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma tilt_slot {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ 1/2) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => t*(n*a-1)) (exp (2*t^2 + 2*a)) := by
  rw [abs_le] at ht
  have ht' : 0 < 1 - t := by linarith
  have ha' := mul_pos ha ht'
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, ((hasSum_Z ha').mul_left (exp (-t))).congr_fun ?_, ?_⟩
  · intro n
    rw [← exp_add]
    congr 1
    ring
  calc
    _ ≤ exp (-t) * (exp (a*(1-t)) / (a*(1-t))) := by gcongr; exact Z_hi ha'
    _ = exp (-t) * (exp (a*(1-t)) * (1/a) * (1/(1-t))) := by
      rw [div_mul_eq_div_div, mul_one_div, mul_one_div]
    _ ≤ exp (-t) * (exp (a*2) * Z a * exp (t + 2*t^2)) := by
      have := Z_pos ha
      gcongr
      · linarith
      · exact Z_lo ha
      · exact tilt_correction t ht.2
    _ = exp (2*t^2 + 2*a) * Z a := by
      rw [show 2*t^2 + 2*a = -t + (a*2 + (t + 2*t^2)) by ring, exp_add (-t), exp_add (a*2)]
      ring

lemma Z_half {a : ℝ} (ha : 0 < a) : Z (a/2) ≤ 2 * Z a := by
  rw [Z, Z, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (base_pos (by positivity)) (base_pos ha)]
  rw [show -a = -(a/2) + -(a/2) by ring, exp_add]
  linarith [sq_nonneg (1 - exp (-(a/2)))]

lemma tilt_slack {a : ℝ} (ha : 0 < a) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => n*a/2) 2 := by
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, (hasSum_Z (half_pos ha)).congr_fun ?_, Z_half ha⟩
  intro n; congr 1; ring

variable {I : Type} [Fintype I] {m : ℕ}

lemma signRate_le {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) : |signRate s j| ≤ 1/2 := by
  rw [signRate, abs_div]
  apply le_trans _ hs
  exact div_le_self (abs_nonneg _) ((le_add_of_nonneg_left (by positivity)).trans (le_abs_self _))

lemma signRate_sq {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) :
    2 * signRate s j ^ 2 ≤ 1 / (j.val + 1 : ℝ) - 1 / (j.val + 2 : ℝ) := by
  rw [signRate, div_pow, ← mul_div_assoc]
  have hs' : 2 * s^2 ≤ 1/2 := by nlinarith [sq_abs s, abs_nonneg s]
  apply le_trans (div_le_div_of_nonneg_right hs' (sq_nonneg _))
  field_simp
  have : 0 ≤ (j.val : ℝ) := by positivity
  nlinarith

lemma signRate_sum {s : ℝ} (hs : |s| ≤ 1/2) :
    ∑ j : Fin m, 2 * signRate s j ^ 2 ≤ 1 := by
  let f : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  calc
    _ ≤ ∑ j : Fin m, (f j.val - f (j.val+1)) := Finset.sum_le_sum fun j _ => by
          simpa [f, add_assoc, one_add_one_eq_two] using signRate_sq hs j
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
      exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])

variable {p : ℕ} {q : ℝ}

lemma factor_pos (hp : 0 < p) (hq : 0 < q) (j : Fin m) : 0 < factor q p j := by
  unfold factor; positivity

lemma factor_sum (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) : ∑ j : Fin m, 2 * factor q p j ≤ 4 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ∑ _j : Fin m, 2 * (q * (2*m) * (p : ℝ)^m) := Finset.sum_le_sum fun j _ => by
      have : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      unfold factor
      gcongr
      · linarith
      · exact j.isLt
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith

lemma tilt_signed {D s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) (hs : |s| ≤ 1/2) :
    Tilt (rowBase (m := m) q p) (fun x => s * (q * (rowVal p x - D))) (exp 5) := by
  have h := Tilt.table fun j : Fin m => tilt_slot (factor_pos hp hq j) (signRate_le hs j)
  refine (Tilt.equiv (Equiv.refl _) h (fun _ => rfl) ?_).mono ?_
  · intro x
    rw [Equiv.refl_apply, mul_sub q, hD, rowVal, oddH, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold factor signRate
    field_simp
  · rw [← exp_sum, Finset.sum_add_distrib]
    exact exp_le_exp.mpr
      ((add_le_add (signRate_sum hs) (factor_sum hp hq small)).trans (by norm_num))

lemma tilt_row {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (rowBase (m := m) q p) (fun x => q/2 * |rowVal p x - D|) (2 * exp 5) := by
  refine Tilt.either
    (tilt_signed hp hq small hD (s := 1/2) (by norm_num))
    (tilt_signed hp hq small hD (s := -1/2) (by norm_num)) ?_
  intro x
  rcases abs_choice (rowVal p x - D) with h|h
  · left; rw [h]; ring
  · right; rw [h]; ring

lemma row_as_val (i : I) (e : Exps I m) : rowWt p i e = rowVal p (tableEquiv e i) := by
  classical
  rw [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ite_eq_left, nsmul_eq_mul]
    rfl
  · intro i' _ hi; simp [hi]
  · simp

lemma tilt_exps {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun e : Exps I m => -q * shiftEn p e) (fun e => q/2 * dev p D e)
      ((2 * exp 5)^Fintype.card I) := by
  have h := Tilt.table fun _ : I => tilt_row hp hq small hD
  rw [Finset.prod_const, Finset.card_univ] at h
  apply Tilt.equiv tableEquiv h
  · intro e
    rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowBase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show tableEquiv e i j = e (i, j) from rfl, nsmul_eq_mul, factor]
    ring
  · intro e
    simp only [dev, Finset.mul_sum, row_as_val]

lemma cast_natEnergy (p : ℕ) (e : Exps I m) : (natEnergy p e : ℝ) = shiftEn p e := by
  rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [natEnergy]

lemma tilt_total {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun x : Exps I m × ℕ => -q * total p x)
      (fun x => q/2 * err p D (total p x) x.1) (bound I) := by
  have h := Tilt.pair (tilt_exps (I := I) hp hq small hD) (tilt_slack hq)
  apply Tilt.equiv (Equiv.refl _) h
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy]; ring
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy, err]; ring

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_SimplexConcentration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concentration on a weighted simplex

Condition the moment bound on fixed energy plus slack. Some fiber has
uniformly bounded average exp((q/2) err). Since q D → ∞ (harmonic
series), this gives arbitrarily tight concentration even with any
fixed exponential penalty on err/D.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

lemma positive_fiber {α β : Type} (g : α → β) {f : α → ℝ} {x : ℝ}
    (h : HasSum f x) (hx : 0 < x) :
    ∃ b, 0 < ∑' a : {a // g a = b}, f a := by
  by_contra! hn
  exact hx.not_ge ((h.tsum_fiberwise g).nonpos hn)

lemma condition {α β : Type} (w : α → β) (f : β → ℝ) (g : α → ℝ) {c : ℝ}
    (h : Tilt (fun a => f (w a)) g c) :
    ∃ b, ∃ _ : Fintype {a // w a = b},
      0 < ∑ a : {a // w a = b}, (c + 1 - exp (g a)) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨b, hb⟩ := positive_fiber w ((hx'.mul_left (c+1)).sub hy') (by linarith)
  have : Finite {a // w a = b} := by
    by_contra! hinf
    apply exp_ne_zero (f b)
    rw [← summable_const_iff (β := {a // w a = b})]
    refine (hx'.summable.subtype (fun a => w a = b)).congr fun a => ?_
    exact congrArg (fun y => exp (f y)) a.property
  let := Fintype.ofFinite {a // w a = b}
  refine ⟨b, inferInstance, (mul_pos_iff_of_pos_left (exp_pos (f b))).mp ?_⟩
  rw [Finset.mul_sum]
  rw [tsum_fintype] at hb
  apply lt_of_lt_of_eq hb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [a.property, exp_add]
  ring

variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}

lemma moment_grid (I : Type) [Fintype I] (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    ∃ E : ℝ, ∃ g : Finset (Exps I m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
      0 < ∑ e ∈ g, (bound I + 1 - exp (q/2 * err p D E e)) := by
  obtain ⟨t, inst, h⟩ := condition (total p) (fun t => -q * t) _
    (tilt_total (I := I) hp hq small hD)
  refine ⟨t, Finset.univ.map (proj (p := p) t), ?_, ?_⟩
  · intro e
    rw [Finset.mem_map, ← cast_natEnergy, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨e, n⟩, h⟩, _, rfl⟩
      exact (Nat.le_add_right _ n).trans h.le
    · rintro h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨(e, n), hn.symm⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    apply lt_of_lt_of_eq h
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [x.property]
    rfl

variable {a b c τ θ B : ℝ}

lemma charge {x z : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hx : x ≤ θ * z) (y : ℝ) (hy : 1 ≤ y + θ * exp z) :
    (a+c) * θ * (B - exp z) ≤ c * y - a * exp x := by
  have hexp : exp x ≤ 1 + θ * exp z := by
    apply (exp_le_exp.mpr hx).trans
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ z)
      (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    exact h.trans (add_le_add_left (sub_le_self _ hθ.le) _)
  have h₁ := mul_le_mul_of_nonneg_left hy hc.le
  have h₂ := mul_le_mul_of_nonneg_left hexp ha
  linarith

lemma charge_err {r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hq : 0 < q) (hD : 0 < D)
    (hb : b ≤ θ * (q*D) / 2) (hτ : 1 ≤ θ * (q*D) / 2 * τ) (hr : 0 ≤ r) :
    (a+c) * θ * (B - exp (q/2 * r)) ≤
      c * (if r ≤ τ*D then 1 else 0) - a * exp (b * (r / D)) := by
  apply charge ha hc hθ hθ' hcost
  · calc
      _ ≤ θ * (q*D) / 2 * (r / D) := by gcongr
      _ = _ := by field_simp
  · split
    · exact le_add_of_nonneg_right (by positivity)
    · next hr =>
      rw [zero_add]
      calc
        _ ≤ θ * (q/2 * (τ*D)) := hτ.trans_eq (by ring)
        _ ≤ θ * (q/2 * r) := by gcongr; exact le_of_not_ge hr
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

lemma concentrated_of_rate (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * (bound I + 1) ≤ c - a)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (rate : q * D = oddH m)
    (hb : b ≤ θ * oddH m / 2) (hτ : 1 ≤ θ * oddH m / 2 * τ) :
    Concentrated I m p D b τ a c := by
  obtain ⟨E, g, hg, hpos⟩ := moment_grid I hp hq small rate
  refine ⟨E, g, hg, ?_⟩
  have count : ((good g p D E τ).card : ℝ) =
      ∑ e ∈ g, if err p D E e ≤ τ * D then (1 : ℝ) else 0 := by
    rw [good, ← Finset.sum_filter]
    simp
  rw [count, ← sub_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_lt_of_le (mul_pos (show 0 < (a+c)*θ by positivity) hpos)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← rate] at hb hτ
  apply charge_err ha hc hθ hθ' hcost hq hD hb hτ
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr ((hg e).mp he))

open Filter

lemma grows : Tendsto oddH atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (show (0 : ℝ) < 1/2 by norm_num))
  intro n
  rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma exists_theta (ha : 0 ≤ a) (hac : a < c) (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (a+c) * θ * B ≤ c - a := by
  have : 0 < a+c := by linarith
  have : 0 < c-a := by linarith
  refine ⟨min 1 ((c - a) / ((a+c)*B)), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm (a+c), mul_assoc, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _

theorem concentration : Concentration := by
  intro I _ b τ a c _ hτ ha hac
  obtain ⟨θ, hθ, hθ', hcost⟩ :=
    exists_theta ha hac (show 0 < bound I + 1 by unfold bound; positivity)
  have hb : Tendsto (fun m => θ * oddH m / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (grows.const_mul_atTop hθ).atTop_mul_const (by positivity)
  apply eventually_atTop.mp
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_ge_atTop b),
    (hb.atTop_mul_const hτ).eventually (eventually_ge_atTop 1)] with m hm hm₁ hm₂
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (oddH m * m^2)
  refine ⟨T₀, fun T p hT hp => ?_⟩
  have hT' := hT₀.trans_le (Nat.cast_le.mpr hT)
  have : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hT'
  have hD : 0 < T * (p : ℝ)^m := by positivity
  refine concentrated_of_rate ha (ha.trans_lt hac) hθ hθ' hcost hp (div_pos hm hD) hD
    ?_ (div_mul_cancel₀ _ hD.ne') hm₁ hm₂
  field_simp
  exact hT'.le

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_LongJets
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

theorem long_jets' : LongJets' := of_concentration concentration

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_CanonicalComparison
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparisons of canonical bundles (statements)
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

lemma constRdim (f : X ⟶ S) [Smooth f] [PreconnectedSpace X] : ConstRdim f :=
  have ⟨_, e⟩ := f.isLocallyConstant_rdim.exists_eq_const
  ⟨_, congrFun e⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_JacobianScalar
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The determinant line and Jacobian scalar

For vector bundles of rank n on a scheme, we identify a line representing
the determinant. We deduce multiplicativity of this line in exact sequences.
After a choice of identification, we have volume functions (regular in
this line), with a simple formula under bundle maps. Their conversion factor
is the Jacobian scalar, regular in the ratio of determinant lines.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

open LineBundle

variable {X Y : Scheme.{0}} {M N P : ModSh X.𝒪}

variable {n : ℕ}

open Module

namespace VBOfRank

variable (h : M.VBOfRank n) {x : X}

lemma regAt_volume {t : Fin n → M.Raw} (ht : ∀ i, M.RegAt x (t i)) :
    M.detLine.RegAt x (fun y => h.volume y (fun i => t i y)) :=
  h.detEquiv.toHom.regAt (M.regAt_wedge ht)

lemma volume_basis (b : Basis (Fin n) (X.Os x) (M x)) (v : Fin n → M x) :
    h.volume x v = h.volume x b * b.det v :=
  DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b (h.volume x)) v

lemma isUnit_volume_basis (b : Basis (Fin n) (X.Os x) (M x)) :
    IsUnit (h.volume x b) := by
  obtain ⟨w, e⟩ := (h.detLinearEquiv x).surjective 1
  refine isUnit_iff_exists_inv'.mpr ⟨Wedge.volume b w, ?_⟩
  change Wedge.volume b w • h.detLinearEquiv x (Wedge.wedge _ n b) = _
  rw [← map_smul, Wedge.volume_smul, e]

lemma exists_os_basis (h : M.VBOfRank n) (x : X) :
    Nonempty (Basis (Fin n) (X.Os x) (M x)) :=
  h.exists_basis x

lemma isUnit_volume_iff (v : Fin n → M x) :
    IsUnit (h.volume x v) ↔ ∃ b : Basis (Fin n) (X.Os x) (M x), ⇑b = v := by
  refine ⟨?_, by rintro ⟨b, rfl⟩; exact h.isUnit_volume_basis b⟩
  obtain ⟨b⟩ := h.exists_os_basis x
  rw [h.volume_basis b, IsUnit.mul_iff, ← b.is_basis_iff_det]
  rintro ⟨_, hi, hs⟩
  exact ⟨Basis.mk hi hs.ge, Basis.coe_mk ..⟩

end VBOfRank

end OAI.NumberTheory.Transcendence.ModSh
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Cotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cotangent bundle -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.cotangent

variable {X Y S T : Scheme.{0}} {f : X ⟶ S}

open LogSch

lemma dx_rel (f : X ⟶ S) (x : X) (a : S.Os (f x)) :
    dx f x (f.mapOs x a) = 0 :=
  Diff.rel_dx ((unitsMap f).log.stalk x) a

lemma regAt_dx (f : X ⟶ S) {x : X} {s : X.Raw} (h : X.RegAt x s) :
    (cotangent f).RegAt x (fun y => dx f y (s y)) :=
  (family f).diff.map_dx.regAt (X.regAt_𝒪.mpr h)

variable {x : X} {ι : Type*} {z : ι → X.Os x}

lemma basis_apply (h : f.Chart x z) (i) : basis h i = dx f x (z i) :=
  (family f).strictBasis_apply (unitsMap_strict f x) h i

end OAI.NumberTheory.Vojta.Geometry.cotangent
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Volume
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Volumes of coordinate tuples -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {f : X ⟶ S} {p : Y ⟶ X} {g : Y ⟶ S} {n : ℕ}

namespace SmoothN

lemma exists_chart (h : SmoothN f n) (x : X) : ∃ z : Fin n → X.Os x, f.Chart x z :=
  have := h.smooth
  h.rdim x ▸ (f.smoothAt x).exists_chart

lemma volume_chart (h : SmoothN f n) {x : X} {z : Fin n → X.Os x} (c : f.Chart x z) :
    IsUnit (h.volume x z) :=
  h.cot.isUnit_volume_iff _ |>.mpr ⟨_, funext (cotangent.basis_apply c)⟩

end SmoothN

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_LocalFormula
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dlog local generator formula -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {n : ℕ} {D : Set X} {x : X}

namespace SmoothN

open cotangent KaehlerDifferential

lemma volume_det (h : SmoothN π n) (x : X) :
    letI := (π.spOs x).toAlgebra
    ∃ (b : Module.Basis (Fin n) (X.Os x) Ω[X.Os x⁄k]) (c : X.Os x),
      IsUnit c ∧ ∀ z, h.volume x z = c * b.det (KaehlerDifferential.D k (X.Os x) ∘ z) := by
  let := (π.spOs x).toAlgebra
  have hh (a : k) : dx π x (π.spOs x a) = 0 := by
    have e := π.comp_spCoord (𝟙 _) a
    rw [Category.comp_id] at e
    rw [π.spOs_apply, e, π.rawMap_apply, dx_rel]
  obtain ⟨u, hu⟩ : ∃ u : Ω[X.Os x⁄k] →ₗ[X.Os x] cotangent π x,
      ∀ a, u (KaehlerDifferential.D k (X.Os x) a) = dx π x a :=
    Diff.exists_ofKaehler (B := X.Os x) (A := k) (E := (family π).diff.stalk x) hh
  obtain ⟨z, hz⟩ := h.exists_chart x
  have hc := (Sp.chart_iff.mp hz).2
  rw [π.pt_ptOs_sp, Sp.toRingHom_pt] at hc
  change (algebraMap k (X.Os x)).FormalChart z at hc
  let w := (h.cot.volume x).compLinearMap u
  have he (t) : w (KaehlerDifferential.D k (X.Os x) ∘ t) = h.volume x t :=
    congrArg (h.cot.volume x) (funext fun i => hu (t i))
  refine ⟨hc.basis, w hc.basis, ?_, ?_⟩
  · have : ⇑hc.basis = KaehlerDifferential.D k (X.Os x) ∘ z :=
      funext hc.basis_apply
    rw [this, he]
    exact h.volume_chart hz
  · intro t
    rw [← he]
    exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det hc.basis w) _

open Topology Filter LineBundle

lemma frame_log (h : SmoothN π n) (hc : (boundaryIdeal D).IsCartier) (z : Fin n → X.Raw)
    (hz : ∀ i, X.RegAt x (z i)) (c : IsLogChart π D x (fun i => z i x)) :
    ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧ ∀ᶠ y in 𝓝 x,
      (∏ i, z i y) * u.val y = h.volume y (fun i => z i y) * boundarySection D y := by
  let v : X.Raw := fun y => h.volume y (fun i => z i y)
  have hv : (canonical π).RegAt x v :=
    h.cot.regAt_volume fun i => regAt_dx π (hz i)
  obtain ⟨a, ha⟩ := (c.associated hc).symm
  obtain ⟨u, hu, e⟩ := exists_unit_frame (logCanonical π D)
    ((h.volume_chart c.chart).mul a.isUnit)
  have ht : X.RegAt x (∏ i, z i) := (X.regAtSubring x).prod_mem fun _ _ => hz _
  have htu : (logCanonical π D).RegAt x ((∏ i, z i) * u.val) :=
    ht.smul (M := (logCanonical π D).toMod) hu
  refine ⟨u, hu, ?_⟩
  have he : ((∏ i, z i) * u.val) x = (v * boundarySection D) x := by
    rw [Pi.mul_apply, Pi.mul_apply, e, Finset.prod_apply, ← ha, mul_left_comm]
  filter_upwards [Sheets.RegAt.eventuallyEq htu (hv.mul ((cuts_boundary hc).reg x)) he] with y hy
  rw [← Finset.prod_apply]
  exact hy

variable [IsIntegral X]

lemma genericVolume_det (h : SmoothN π n) :
    letI := π.spFn.toAlgebra
    ∃ (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
      IsUnit c ∧ ∀ z, h.genericVolume z =
        c * b.det (KaehlerDifferential.D k X.Fn ∘ z) :=
  h.volume_det (genericPoint X)

lemma frame_atGen (h : SmoothN π n) (hc : (boundaryIdeal D).IsCartier)
    {z : Fin n → X.Os x} (c : IsLogChart π D x z) :
    ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧
      (∏ i, X.toFn x (z i)) * X.atGen u.val =
        h.genericVolume (X.toFn x ∘ z) * X.atGen (boundarySection D) := by
  choose s hs e using fun i => X.exists_regAt (z i)
  obtain rfl : z = (fun i => s i x) := (funext e).symm
  obtain ⟨u, hu, he⟩ := h.frame_log hc s hs c
  refine ⟨u, hu, ?_⟩
  simp only [Function.comp_def, (hs _).toFn]
  have hg : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  exact (he.filter_mono hg).self_of_nhds

end SmoothN

theorem chartGeneratorThm : ChartGeneratorThm := by
  intro k _ X _ π D h
  let := π.spFn.toAlgebra
  have := h.smooth
  obtain ⟨n, e⟩ := constRdim π
  have hn : SmoothN π n := ⟨h.smooth, e⟩
  obtain ⟨b, c, hc, hb⟩ := hn.genericVolume_det
  have hd : X.atGen (boundarySection D) ≠ 0 :=
    nonZeroDivisors.ne_zero ((cuts_boundary h.isCartier).regular h.isCartier (genericPoint X))
  refine ⟨n, b, _, e, mul_ne_zero hd hc.ne_zero, ?_⟩
  intro x z hz
  obtain ⟨u, hu, he⟩ := hn.frame_atGen h.isCartier hz
  refine ⟨u, hu, ?_⟩
  rw [hb] at he
  rw [b.det.map_smul_univ, Finset.prod_inv_distrib, smul_eq_mul, mul_left_comm,
    eq_inv_mul_iff_mul_eq₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hz.toFn_ne_zero i)),
    he, mul_comm _ (X.atGen _), ← mul_assoc]
  rfl

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_Filtration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt

namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}

lemma prod {x : ι → R} {d : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F.has (d i) (x i)) :
    F.has (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.mul h.1 (ih h.2)

lemma powerProduct {x : σ → R} {w : σ → ℝ}
    (h : ∀ i, F.has (w i) (x i)) (m : σ →₀ ℕ) :
    F.has (Finsupp.weight w m) (∏ i ∈ m.support, x i ^ m i) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact F.prod (fun i _ => by rw [nsmul_eq_mul]; exact F.pow (h i) _)

lemma eval₂_of_degree (φ : A →+* R) (hc : ∀ a, F.has 0 (φ a)) {x : σ → R}
    (hd : 0 ≤ d) (hx : ∀ i, F.has d (x i)) {f : MvPolynomial σ A} (he : f.totalDegree ≤ e) :
    F.has (e * d) (eval₂Hom φ x f) := by
  change F.has _ (eval₂ ..)
  rw [eval₂_eq]
  refine F.sum fun m hm => F.weaken (F.mul (hc _) (F.powerProduct hx m)) ?_
  simpa [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_mul] using
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (le_totalDegree hm)).trans he) hd

lemma poly_C (w : σ → ℝ) {x} (h : F.has d x) : (F.poly w).has d (C x) := by
  classical
  intro m
  rw [coeff_C]
  split
  · subst m; simpa using h
  · exact F.zero

lemma poly_X (w : σ → ℝ) (i : σ) : (F.poly w).has (w i) (X i) := by
  classical
  intro m
  rw [coeff_X]
  split
  · subst m; simpa [Finsupp.weight_apply] using F.one
  · exact F.zero

/-! ## Witt extension -/

end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_SlotEnergy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero' _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharpened slot energy estimate

For implicit coordinate changes we need nonlinearity (terms from lower slots)
to strictly lower a shifted energy, thus paying for its coefficients.
For the polynomial equation the key is the allowance profile
`max (2i−1) 0`, which remains superadditive and nondecreasing if we lower
any one positive-index value by 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt WittDifferential

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}


/-- A level of polynomial evaluation, after removing the symbol part. -/
theorem slot_residual [Fintype σ] [CharP R p] (H : EnergyFiltration R)
    (φ : A →+* W p s R) (hc : ∀ a i, H.has 0 ((φ a).slot i))
    (f : MvPolynomial σ A) (D : ℝ) (hd : f.totalDegree ≤ D)
    (j : Fin s) (hj : 0 < j.val) (M b : ℝ) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (x : σ → W p s R)
    (hx : ∀ i k, k < j → H.has ((b + M * shiftRate k.val) * p ^ k.val) ((x i).slot k)) :
    H.has ((D*b + M * (shiftRate j.val - 1)) * p ^ j.val)
      ((eval₂Hom φ x f).slot j -
        ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j) := by
  rw [← symbol_cut φ j hj x f]
  let a := capped j.val M hM hj
  have hx' (i) : (H.witt a).has b (cut j (x i)) := by
    intro k
    change H.has ((b + M * ((2 * k.val - (if k.val = j.val then 2 else 1) : ℕ) : ℝ)) * _)
      (if _ then _ else _)
    split
    next he =>
      rw [ite_eq_right (by omega)]; exact H.zero
    next =>
      split
      next hkj => exact hx i k hkj
      · exact H.zero
  have hc' (c) : (H.witt a).has 0 (φ c) := by
    intro i; exact H.weaken (hc _ _) (by have := a.nonneg i.val; positivity)
  have hr : shiftRate j.val - 1 = ((2*j.val - 2 : ℕ) : ℝ) := by
    unfold shiftRate
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show 2*j.val-1 = 2*j.val-2+1 by omega))
  rw [hr, show M * ((2*j.val - 2 : ℕ) : ℝ) = a.val j.val by simp [a, capped]]
  exact (H.witt a).eval₂_of_degree φ hc' hb hx' hd j

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_UnipotentSubstitution
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary moves for unipotent substitutions and linear changes
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (S : Finset R) {σ I : Type} {p m : ℕ}

lemma exps_induction {P : (σ →₀ ℕ) → Prop} (e : σ →₀ ℕ)
    (zero : P 0) (step : ∀ e i, P e → P (e + Finsupp.single i 1)) : P e := by
  refine Finsupp.induction₂ e zero ?_
  intro i n e _ hn ih
  clear hn
  induction n with
  | zero => simpa using ih
  | succ n ih' =>
    rw [Finsupp.single_add, ← add_assoc]
    exact step _ _ ih'

lemma monomial_succ (e : σ →₀ ℕ) (i : σ) :
    monomial (e + Finsupp.single i 1) (1 : R) = monomial e 1 * X i := by
  rw [X, monomial_mul_monomial, mul_one]

section
variable (w : σ → ℝ) (u : σ → MvPolynomial σ R)
local notation "F" => EnergyFiltration.poly (costFil k S) w

lemma subst_monomial_cost (hu : ∀ i, (F).has (w i) (u i)) (e : σ →₀ ℕ) :
    (F).has (Finsupp.weight w e) (aeval (R := R) u (monomial e 1)) := by
  induction e using exps_induction with
  | zero => simpa using (F).one
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    exact (F).mul ih (by simpa [Finsupp.weight_apply] using hu i)

private lemma subst_diff (hu : ∀ i, (F).has (w i - 1) (u i - X i)) (e : σ →₀ ℕ) :
    (F).has (Finsupp.weight w e - 1) (aeval (R := R) u (monomial e 1) - monomial e 1) := by
  have hu' (i) : (F).has (w i) (u i) := by
    rw [← sub_add_cancel (u i) (X i)]
    exact (F).add ((F).weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)
  induction e using exps_induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, sub_self]
    exact (F).zero
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    have h := subst_monomial_cost k S w u hu' e
    rw [show Finsupp.weight w (Finsupp.single i 1) = w i by simp [Finsupp.weight_apply],
      ← sub_add_sub_cancel _ (aeval (R := R) u (monomial e 1) * (X i : MvPolynomial _ R)),
      ← mul_sub, ← sub_mul]
    exact (F).add ((F).weaken ((F).mul h (hu i)) (by linarith))
      ((F).weaken ((F).mul ih ((costFil k S).poly_X _ _)) (by linarith))

lemma subst_injective (hu : ∀ i, (F).has (w i - 1) (u i - X i)) :
    Function.Injective (aeval (R := R) u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra hn
  classical
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (Finsupp.weight w)
    (Finset.nonempty_iff_ne_empty.mpr (by simpa))
  have h : (aeval u f - f).coeff m = 0 := by
    rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib, coeff_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hb := subst_diff k S w u hu e m
    change _ ∈ cost k S _ at hb
    rw [cost_eq_bot, Submodule.mem_bot] at hb
    swap
    · linarith [hmax e he]
    rw [show monomial e (f.coeff e) = f.coeff e • monomial e (1 : R) by
        rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, ← smul_sub, coeff_smul, hb, smul_zero]
  rw [hf, zero_sub, MvPolynomial.coeff_neg, neg_eq_zero] at h
  exact mem_support_iff.mp hm h

end

lemma price_weight (p : ℕ) (H : ℝ) (e : Exps I m) :
    Finsupp.weight (price p H) e = H * shiftEn p e := by
  simp only [shiftEn, Finsupp.weight_apply, Finsupp.sum, price, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma dev_nn [Fintype I] (p : ℕ) (D : ℝ) (e : Exps I m) :
    0 ≤ dev p D e := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma move_nonlinear [Fintype I] (D H : ℝ) (hH : 0 < H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i)) :
    Move k S p D H (aeval u).toLinearMap := by
  have hc (e f : Exps I m) : (aeval u (monomial e (1 : R))).coeff f ∈
      cost k S (H * (shiftEn p e - shiftEn p f)) := by
    let F := (costFil k S).poly (price (I := I) (m := m) p H)
    have hx (i) : F.has (price p H i) (u i) := by
      rw [← sub_add_cancel (u i) (X i)]
      exact F.add (F.weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)

    have hb := subst_monomial_cost k S _ u hx e f
    rw [price_weight, price_weight, ← mul_sub] at hb
    exact hb
  refine ⟨subst_injective k S _ u hu, ?_, ?_⟩
  · intro e f hf
    by_contra! he
    have := hc e f
    rw [cost_eq_bot (mul_neg_of_pos_of_neg hH (by linarith)), Submodule.mem_bot] at this
    exact mem_support_iff.mp hf this
  · intro e f
    refine cost_mono ?_ (hc e f)
    gcongr; linarith [dev_nn p D e, dev_nn p D f]

variable (p) [Fact p.Prime] [CharP R p] [Fintype I]

lemma mix_mul (M N : Matrix I I R) (u : I × Fin m → PosPoly I m R) :
    mix p (M * N) u = mix p M (mix p N u) := by
  funext s
  simp only [mix, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma mix_aeval (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (f : PosPoly I m R) :
    aeval (mix p M u) f = aeval u (aeval (mix p M X) f) := by
  suffices aeval (R := R) (mix p M u) = (aeval u).comp (aeval (mix p M X)) by rw [this]; rfl
  ext s
  simp [mix]

open OAI.NumberTheory.ABC.Witt in
private lemma mix_energy (M : Matrix I I R) (e f : Exps I m)
    (hf : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support) :
    shiftEn p f ≤ shiftEn p e := by
  unfold shiftEn
  refine Deg.aeval (Deg.monomial le_rfl) ?_ _ hf
  intro s
  refine Deg.sum fun j _ => ?_
  simpa only [zero_add] using (Deg.mul (Deg.C le_rfl) (Deg.X le_rfl))

variable [DecidableEq I]

lemma mix_one (u : I × Fin m → PosPoly I m R) : mix p 1 u = u := by
  funext s; simp [mix, Matrix.one_apply]

private lemma mix_injective (M : Matrix I I R) (hd : IsUnit M.det) :
    Function.Injective (aeval (R := R) (mix (m := m) p M X)) := by
  suffices Function.LeftInverse (aeval (mix p M⁻¹ X)) (aeval (R := R) (mix (m := m) p M X))
    from this.injective
  intro f
  rw [← mix_aeval, ← mix_mul, Matrix.mul_nonsing_inv _ hd, mix_one]
  simp

private lemma move_shear (D H : ℝ) (hH : 0 ≤ H)
    (i j : I) (hij : i ≠ j) (x : R) (hx : x ∈ cost k S H) :
    Move k S p D H
      (aeval (mix (m := m) p (Matrix.transvection i j x) X)).toLinearMap := by
  let M := Matrix.transvection i j x
  refine ⟨mix_injective p M (by rw [Matrix.det_transvection_of_ne _ _ hij]; exact isUnit_one),
    mix_energy p M, ?_⟩
  intro e f
  change (aeval (mix p M X) (monomial e (1 : R))).coeff f ∈ _
  by_cases hn : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support
  swap
  · rw [mem_support_iff, not_not] at hn
    rw [hn]; exact Submodule.zero_mem _
  -- Single row tracks powers of x
  let w (s : I × Fin m) := H * (if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0)
  have ww (g) : Finsupp.weight w g = H * rowWt p i g := by
    simp only [rowWt, w, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  let F := (costFil k S).poly w
  have hu (s) : F.has (w s) (mix p M X s) := by
    have hrep : mix p M X s =
        (X s : PosPoly I m R) +
        ∑ a, C (iterateFrobenius R p (s.2.val + 1)
          ((Matrix.single i j x : Matrix I I R) s.1 a)) * X (a, s.2) := by
      simp [mix, M, Matrix.transvection, Matrix.one_apply, add_mul, Finset.sum_add_distrib]

    rw [hrep]
    refine F.add ((costFil k S).poly_X _ _) (F.sum fun a _ => ?_)
    rw [Matrix.single, Matrix.of_apply]
    split
    next he =>
      rw [iterateFrobenius_def]
      exact F.weaken
        (F.mul ((costFil k S).poly_C _ (pow_mem_cost hx _)) ((costFil k S).poly_X _ _))
        (by simp [w, ←he.1, ←he.2, Ne.symm hij, mul_comm])
    · rw [map_zero, map_zero, zero_mul]; exact F.zero
  have h := subst_monomial_cost k S w _ hu e f
  rw [ww, ww, ← mul_sub] at h
  have hd (g) : |rowWt p i g - D| ≤ dev p D (m := m) g :=
    Finset.single_le_sum (f := fun j => |rowWt p j g - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine cost_mono ?_ h
  exact mul_le_mul_of_nonneg_left (by
    linarith only [(abs_le.mp (hd e)).2, (abs_le.mp (hd f)).1, mix_energy p M e f hn]) hH

omit [Fact p.Prime] [Fintype I] in
private lemma zrow_cast (i : I) (e : Exps I m) :
    (zrow p i e : ℝ) = rowWt p i e := by
  simp [zrow, rowWt, Finsupp.weight_apply, Finsupp.sum]

variable (d : I → Rˣ)

private lemma diag_monomial (e : Exps I m) :
    aeval (mix p (Matrix.diagonal (fun i => (d i : R))) X)
      (monomial e (1 : R)) = monomial e (((∏ i, d i ^ zrow p i e) : Rˣ) : R) := by
  induction e using exps_induction with
  | zero => simp
  | step e s ih =>
    have h : mix p (Matrix.diagonal (fun i => (d i : R))) X s =
        monomial (Finsupp.single s 1)
          (((∏ i, d i ^ zrow p i (Finsupp.single s 1)) : Rˣ) : R) := by
      suffices C (iterateFrobenius R p (s.2.val + 1) (d s.1)) * X s =
          monomial (Finsupp.single s 1) ((d s.1 ^ ((p : ℤ) ^ (s.2.val + 1)) : Rˣ) : R) by
        simpa [mix, Matrix.diagonal_apply, zrow, Finsupp.weight_apply, apply_ite]
      rw [iterateFrobenius_def, ← Int.natCast_pow, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [X, C_mul_monomial, mul_one]
    rw [monomial_succ, map_mul, ih, aeval_X, h, monomial_mul_monomial]
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    simp only [map_add, zpow_add]

private lemma path_diag (D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hd : ∀ i, (d i : R) ∈ cost k S H ∧ ((d i)⁻¹ : Rˣ).val ∈ cost k S H) :
    AdmitsPath k S p D H 1
      (mix (m := m) p (Matrix.diagonal (fun i => (d i : R))) X)
      (Matrix.diagonal (fun i => (d i : R))) := by
  let M := Matrix.diagonal (fun i => (d i : R))
  let u := ∏ i, d i
  have he : M.det = (u : R) := by simp [M, u, Units.coe_prod]
  let v : R := ((u ^ D)⁻¹ : Rˣ).val
  let t : Module.End R (PosPoly I m R) := v • (aeval (mix p M X)).toLinearMap
  have htrep (f : PosPoly I m R) : aeval (mix p M X) f = C (M.det ^ D) * t f := by
    rw [he, ← smul_eq_C_mul]
    dsimp [t]
    rw [smul_smul, show (u : R) ^ D * v = 1 from Units.mul_inv (u ^ D), one_smul]
  refine ⟨[t], le_rfl, ?_, by simpa only [List.prod_singleton] using htrep⟩
  simp only [List.mem_singleton, forall_eq]
  have htmon (e : Exps I m) :
      t (monomial e 1) = monomial e (((∏ i, d i ^ (zrow p i e - D)) : Rˣ) : R) := by
    change v • aeval (mix p M X) (monomial e (1 : R)) = _
    rw [diag_monomial, ← map_smul, smul_eq_mul, mul_comm]
    simp only [v, u, zpow_sub, zpow_natCast, Finset.prod_mul_distrib, ← Finset.prod_pow,
      Finset.prod_inv_distrib, Units.val_mul]

  classical
  constructor
  · intro f g h
    exact mix_injective p M (by rw [he]; exact u.isUnit)
      (by rw [htrep f, h, ← htrep g])
  · intro e f hf
    rw [mem_support_iff, htmon, coeff_monomial] at hf
    split at hf
    · subst f; exact le_rfl
    · exact (hf rfl).elim
  · intro e f
    rw [htmon, coeff_monomial]
    split
    swap
    · exact Submodule.zero_mem _
    subst f
    have hz (i) (z : ℤ) :
        ((d i ^ z : Rˣ) : R) ∈ cost k S (H * |(z : ℝ)|) := by
      rw [mul_comm]
      cases z with
      | ofNat n => simpa using pow_mem_cost (hd i).1 n
      | negSucc n =>
        rw [show (Int.negSucc n : ℝ) = -((n+1 : ℕ) : ℝ) by simp, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _)]
        simpa [zpow_negSucc, ← inv_pow] using pow_mem_cost (hd i).2 (n+1)
    refine cost_mono (show H * dev p D e ≤ _ from ?_) ?_
    · rw [sub_self, add_zero]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (dev_nn p D e)) hH
    · rw [dev, Finset.mul_sum, Units.coe_prod]
      exact prod_mem_cost fun i _ => by
        simpa only [Int.cast_sub, Int.cast_natCast, zrow_cast]
          using hz i (zrow p i e - D)

private lemma path_comp (D : ℕ) (H : ℝ) (n l : ℕ) (M N : Matrix I I R)
    (u : I × Fin m → PosPoly I m R)
    (hM : AdmitsPath k S p D H n (mix (m := m) p M X) M)
    (hN : AdmitsPath k S p D H l u N) :
    AdmitsPath k S p D H (n+l) (mix p M u) (M*N) := by
  obtain ⟨q, hq, mq, eq⟩ := hM
  obtain ⟨r, hr, mr, er⟩ := hN
  refine ⟨r ++ q, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro t ht; exact (List.mem_append.mp ht).elim (mr _) (mq _)
  · intro f
    rw [mix_aeval, eq, map_mul, aeval_C, er, Matrix.det_mul, mul_pow, map_mul,
      List.prod_append, Module.End.mul_apply, mul_assoc]
    rfl

/-- If u−X has strictly lower filtered degree and M is a product of small matrices, we get
a path realizing `mix M u`. -/
lemma path_of_unitriangular (D : ℕ) (b H : ℝ) (hH : 0 < H) (hb : b ≤ H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i))
    (ls : List (Matrix I I R)) (hl : ∀ G ∈ ls, SmallMatrix k S b G) :
    AdmitsPath k S p D H (ls.length+1) (mix p ls.prod u) ls.prod := by
  induction ls with
  | nil =>
    rw [List.prod_nil, mix_one]
    refine ⟨[(aeval u).toLinearMap], le_rfl, ?_, ?_⟩
    · simpa using move_nonlinear k S D H hH u hu
    · simp
  | cons G ls ih =>
    simp only [List.prod_cons, List.length_cons, mix_mul]
    rw [show ls.length + 1 + 1 = 1 + (ls.length + 1) by omega]
    simp only [List.forall_mem_cons] at hl
    refine path_comp k S p D H _ _ _ _ _ ?_ (ih hl.2)
    rcases hl.1 with ⟨d, rfl, hd⟩ | ⟨i, j, x, hij, rfl, hx⟩
    · exact path_diag k S p d D H hH.le fun i =>
        ⟨cost_mono hb (hd i).1, cost_mono hb (hd i).2⟩
    · refine ⟨[(aeval (mix p (Matrix.transvection i j x) X)).toLinearMap], le_rfl, ?_, ?_⟩
      · simpa using move_shear k S p D H hH.le i j hij x (cost_mono hb hx)
      · simp [Matrix.det_transvection_of_ne _ _ hij]

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_ImplicitCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero' _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of the implicit transition lemma

Residual estimate applied to defining equations gives slot bounds inductively
and then strict bounds upon removing the leading linear action. Absorbing the
linear action (split into elementary matrices) yields the path.

See also the two modules for the estimates and moves separately.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt

/-! ## Linear combination of the residuals -/

private lemma combine
    {I J A R P : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] (φ : R →+* P) (j : J)
    (x : I → J) (z : J → P)
    (B : I → R) (L : A → R) (d : A → J → R)
    (h : ∀ t, (∑ a, L a * d a t) =
      (if t = j then (1 : R) else 0) - ∑ i, if t = x i then B i else 0) :
    z j - ∑ i, φ (B i) * z (x i) =
      ∑ a, φ (L a) * ∑ t, φ (d a t) * z t := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, h]
  simp_rw [map_sub, map_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite]


variable {I J A R P C₀ : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] [CommRing C₀] {p m : ℕ} [Fact p.Prime]
    [CharP P p]

section

/-! Here B,L,d live in P rather than R. -/

private lemma residuals
    (H : EnergyFiltration P)
    (φ : C₀ →+* W p (m+1) P) (hc : ∀ a i, H.has 0 ((φ a).slot i))
    (b : ℝ) (hb : 1 ≤ b)
    (F : A → MvPolynomial J C₀) (hd : ∀ a, (F a).totalDegree ≤ b)
    (x : I → J) (z : J → W p (m+1) P) (he : ∀ a, eval₂Hom φ z (F a) = 0)
    (hz : ∀ j, H.has b (W.base (z j)))
    (hx : ∀ i (n : Fin m),
      H.has (price p (moveCost b) (i, n)) ((z (x i)).slot n.succ))
    (B : J → I → P) (hB : ∀ j i, H.has b (B j i))
    (L : J → A → P) (hL : ∀ j a, H.has b (L j a))
    (heq : ∀ j t, (∑ a, L j a * W.base (eval₂Hom φ z (pderiv t (F a)))) =
      (if t = j then (1 : P) else 0) - ∑ i, if t = x i then B j i else 0) :
    ∀ (l : Fin (m+1)),
      let q := (p : ℝ) ^ l.val
      let w := moveCost b * shiftRate l.val
      let Fr := iterateFrobenius P p l.val
      (∀ j, H.has ((b+w)*q) ((z j).slot l)) ∧
      (0 < l.val → ∀ j, H.has ((w - 3*b)*q)
        ((z j).slot l - ∑ i, Fr (B j i) * (z (x i)).slot l)) := by
  have hb0 : 0 ≤ b := by linarith
  have hmc : 0 ≤ moveCost b := by unfold moveCost; positivity
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro q w Fr
    by_cases h : l = 0
    · subst l
      simpa [q, w, shiftRate, W.base_apply] using hz
    have hl : 0 < l.val := Nat.pos_of_ne_zero fun h' => h (Fin.ext h')
    let sym (j) := ∑ i, Fr (B j i) * (z (x i)).slot l
    have err (j) : H.has ((w - 3*b)*q) ((z j).slot l - sym j) := by
      unfold sym
      rw [combine Fr j x (fun t => (z t).slot l) (B j) (L j)
        (fun a t => W.base (eval₂Hom φ z (pderiv t (F a)))) (heq j)]
      refine H.sum fun a _ => ?_
      have r := slot_residual H φ hc (F a) b (hd a) l hl (moveCost b) b hmc hb0 z
        (fun i n hn => (ih n hn).1 i)
      rw [he, W.slot_zero, zero_sub] at r
      have r' := H.neg r
      rw [neg_neg] at r'
      refine H.weaken (H.mul (H.pow (hL j a) (p ^ l.val)) r') ?_
      dsimp [w, q, moveCost]
      push_cast
      exact le_of_eq (by ring)
    refine ⟨fun j => ?_, fun _ => err⟩
    rw [← sub_add_cancel ((z j).slot l) (sym j)]
    refine H.add (H.weaken (err j) ?_) (H.sum fun i _ => ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by unfold q; positivity)
    · obtain ⟨n, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
      refine H.weaken (H.mul (H.pow (hB j i) (p ^ n.succ.val)) (hx i n)) ?_
      have sh : shiftRate (n.val + 1) = 2*(n.val : ℝ)+1 := by
        unfold shiftRate; exact_mod_cast (show 2*(n.val+1)-1 = 2*n.val + 1 by omega)
      dsimp [w, q, price]
      rw [sh]
      push_cast
      exact le_of_eq (by ring)

end

section

variable {k : Type} [Field k] [Algebra k R] [CharP R p]

/-! Turning a strict error bound into a path (undo the linear part, restore it
via elementary moves). -/

private lemma undo [DecidableEq I] (S : Finset R) (b : ℝ) (hb : 1 ≤ b) (D : ℕ)
    (M : Matrix I I R) (ls : List (Matrix I I R))
    (hls : ls.prod = M) (hl : ∀ G ∈ ls, SmallMatrix k S b G)
    (N : Matrix I I R) (inv : M*N = 1) (hN : ∀ i j, N i j ∈ cost k S b)
    (v : I × Fin m → PosPoly I m R)
    (herr : ∀ i n, ((costFil k S).poly (price p (moveCost b))).has
      (price p (moveCost b) (i, n) - 2*b*(p : ℝ)^(n.val+1))
      (v (i, n) - mix p M X (i, n))) :
    AdmitsPath k S p D (moveCost b) (ls.length+1) v M := by
  let H := (costFil k S).poly (price (I := I) (m := m) p (moveCost b))
  have err (s : I × Fin m) :
      H.has (price p (moveCost b) s - 1) (mix p N v s - X s) := by
    have xm : mix p N (mix p M X) s = X s := by
      rw [← mix_mul, mul_eq_one_comm.mp inv, mix_one]
    rw [← xm]
    rw [mix, mix, ← Finset.sum_sub_distrib]
    refine H.sum fun j _ => ?_
    rw [← mul_sub]
    refine H.weaken (H.mul
      ((costFil k S).poly_C _ (pow_mem_cost (hN s.1 j) (p ^ (s.2.val+1))))
      (herr j s.2)) ?_
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have h : 1 ≤ b * (p : ℝ)^(s.2.val+1) :=
      one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hp)
    dsimp [price]
    push_cast
    linarith only [h]
  have mc : b ≤ moveCost b := by unfold moveCost; nlinarith
  have path := path_of_unitriangular k S p D b (moveCost b) (by linarith) mc
    (mix p N v) err ls hl
  rw [hls, ← mix_mul, inv, mix_one] at path
  exact path

end

end OAI.NumberTheory.Vojta.Geometry.Jacobian

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt

theorem implicitWittTransition : ImplicitWittTransition := by
  intro I J A _ _ _ _ _ p m _ k R _ _ _ _
    S b hb F hd c hc x y z he hz hx B hB L hL hid g hg M hM N hmn hN ls hls hl D
  let P := PosPoly I m R
  let H := (costFil k S).poly (price (I := I) (m := m) p (moveCost b))
  let ι : R →+* P := C
  let φ : W p (m+1) k →+* W p (m+1) P := W.map (ι.comp (algebraMap k R))
  let evalBase := eval₂Hom ((algebraMap k R).comp W.base) c
    (σ := J) (R := W p (m+1) k)
  have heval (f) : W.base (eval₂Hom φ z f) = ι (evalBase f) := by
    suffices W.base.comp (eval₂Hom φ z) = ι.comp evalBase from DFunLike.congr_fun this f
    apply MvPolynomial.ringHom_ext
    · intro; simp [evalBase, φ, W.base_apply]
    · intro; simp [evalBase, hz]; rfl

  have step := residuals H φ
    (fun _ _ => (costFil k S).poly_C _ (algebraMap_mem_cost le_rfl _))
    b hb F hd x z he
    (fun j => by rw [hz]; exact (costFil k S).poly_C _ (hc j))
    (fun i n => by rw [hx]; exact (costFil k S).poly_X _ _)
    (fun j i => ι (B j i)) (fun j i => (costFil k S).poly_C _ (hB j i))
    (fun j a => ι (L j a)) (fun j a => (costFil k S).poly_C _ (hL j a))
    (fun j t => by
      simp only [heval, ← map_mul, ← map_sum]
      dsimp only [evalBase]
      rw [hid]; simp [apply_ite])
  refine undo S b hb D M ls hls hl N hmn hN _ ?_
  intro i n
  have e := (step n.succ).2 (Nat.zero_lt_succ _) (y i)
  simp only [hx] at e
  have emix : mix p M X (i, n) =
      ι (g i ^ (p ^ (n.val+1))) *
        ∑ j, iterateFrobenius P p n.succ.val (ι (B (y i) j)) * X (j, n) := by
    simp only [mix, hM, map_mul, mul_assoc]
    refine Eq.trans ?_ (Finset.mul_sum ..).symm
    simp [iterateFrobenius_def, ι]
  rw [emix]
  change H.has _ (ι (g i ^ (p ^ (n.val+1))) * _ - ι _ * _)
  rw [← mul_sub]
  refine H.weaken (H.mul ((costFil k S).poly_C _ (pow_mem_cost (hg i) (p ^ (n.val+1)))) e) ?_
  have sh : shiftRate (n.val+1) = 2*(n.val : ℝ)+1 := by
    unfold shiftRate; exact_mod_cast (show 2*(n.val+1)-1 = 2*n.val+1 by omega)
  simp only [price, Fin.val_succ, sh, Nat.cast_pow]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_UniformPositivity
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform positivity on a dense open

Combines Witt transfer, the arc criterion, and the tensor certificate.
-/

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen

theorem denseOpen_s843_oai : DenseOpenTheorem :=
  denseOpen_step_s843 chartGeneratorThm
    (WittTransfer.transfer_s843 WittTransfer.reductionPrinciple WittTransfer.Jets.claim
      (WittTransfer.certTheorem Jacobian.Count.long_jets' Jacobian.implicitWittTransition OAI.NumberTheory.ABC.Zero.projection))
    (arc_s843 (Arc.arc InvariantTheory.tensorPrinciple Arc.HeightFiltration.cheapDeterminant_s843))

end OAI.NumberTheory.Vojta.Geometry.DenseOpen
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Geometry.DenseOpen.denseOpen_s843_oai := @OAI.NumberTheory.Vojta.Geometry.DenseOpen.denseOpen_s843_oai
