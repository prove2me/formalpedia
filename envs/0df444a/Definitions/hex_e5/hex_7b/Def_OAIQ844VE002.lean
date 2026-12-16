-- Prove2me | Definitions.hex_e5.hex_7b.Def_OAIQ844VE002
-- name    : OAIQ844VE002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:45:13.901484+00:00
-- url     : https://prove2.me/theorems/e57b63b0-22ec-5ca8-aa8b-a5927e759b0c
-- title:
--   Definitions bundle OAIQ844VE002 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 502 declarations of OpenAI's Lean: 253 definitions, 23 inductive types or structures, 28 instances, 194 theorems and 4 other declarations. The definitions and types are `AlgebraicGeometry.Scheme.frobenius`, `AlgebraicGeometry.Scheme.iterateFrobenius`, `AlgebraicGeometry.Scheme.iterateFrobeniusPsh`, `AlgebraicGeometry.Scheme.powMapChar`, `Finsupp.choose`, `IntermediateField.acl`, `Matrix.BlockStrictTriangular`, `Matrix.BlockUnitriangular`, `Matrix.blockDepth`, `Multiset.encoderOfCardBound`, `Multiset.tab`, `MvPolynomial.L1Aux.addNorm`, `MvPolynomial.hasse`, `MvPolynomial.hasseSeries`, `MvPolynomial.l1`, `MvPolynomial.radiusWeight`, `MvPolynomial.translate`, `OAI.NumberTheory.EffectiveVojta.Fam`, `OAI.NumberTheory.EffectiveVojta.Fam.arr`, `OAI.NumberTheory.EffectiveVojta.Fam.int`, `OAI.NumberTheory.EffectiveVojta.Fam.key`, `OAI.NumberTheory.EffectiveVojta.Fam.list`, `OAI.NumberTheory.EffectiveVojta.Fam.nat`, `OAI.NumberTheory.EffectiveVojta.Fam.prop`, `OAI.NumberTheory.EffectiveVojta.Fam.quote`, `OAI.NumberTheory.EffectiveVojta.Fam.rat`, `OAI.NumberTheory.EffectiveVojta.Fam.real`, `OAI.NumberTheory.EffectiveVojta.Generic.Grant`, `OAI.NumberTheory.EffectiveVojta.Generic.cons`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm.eval`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Tm`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Tm.eval`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.World`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Ev`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Ev.conj`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Ev.top`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event` and 236 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_FiniteTuples`, `EffectiveVojta_GenericModel`, `EffectiveVojta_HerbrandSearch_Language`, `EffectiveVojta_ManySortedModel_Arithmetic`, `EffectiveVojta_ManySortedModel_ArithmeticTransfer`, `EffectiveVojta_ManySortedModel_Formulas`, `EffectiveVojta_ManySortedModel_Language`, `EffectiveVojta_ManySortedModel_Operations`, `EffectiveVojta_ManySortedModel_TheoryExtension`, `EffectiveVojta_PolynomialEncoding`, `EffectiveVojta_Quotation`, `EffectiveVojta_Transfer_Determinant`, `Transcendence_Deep_Frob_Scheme`, `Transcendence_Fields_Core`, `Transcendence_Fields_Disjoint`, `Transcendence_Geo_Limit_Defs`, `Transcendence_Geo_Point_LocalYoneda`, `Transcendence_Geo_Scheme_Normalize`, `Transcendence_Geo_Smooth_Reduced`, `Transcendence_Shared_Compound`, `Transcendence_Shared_Matrix_BlockUnitriangular`, `Transcendence_Shared_Matrix_UnitriangularGrowth`, `Transcendence_Shared_MvPolynomial_Coefficient`, `Transcendence_Shared_MvPolynomial_Hasse`, `Transcendence_Shared_MvPolynomial_Norm`, `Transcendence_Shared_MvPolynomial_Sum`, `Transcendence_Shared_MvPolynomial_Support`, `Transcendence_Shared_Rank`, `Transcendence_Shared_SchemeFrobenius`, `Transcendence_Shared_Smooth`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_Soup`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE020`, `OAIQ844VE021`, `OAIQ844VE022`, `OAIQ844VE023`, `OAIQ844VE024`, `OAIQ844VE025`, `OAIQ844VE026`, `OAIQ844VE027`, `OAIQ844VE028`, `OAIQ844VE029`, `OAIQ844VE032`, `OAIQ844VE033`, `OAIQ844VE041` and `OAIQ844VE042`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.PowersetCard
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Interval.Finset.Fin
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
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective

section
-- module Solutions.OAIQ844VE.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib d13f23b's `MvPolynomial.monomial_mul_monomial`; ours is `MvPolynomial.monomial_mul`. -/
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Language
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Many-sorted structures for first-order transfer

`ManySortedModel C` interprets each type family `A : Fam C` as a sort and each
tagged section over the contexts in `C` as a function symbol. The sort
`A ⟶ₛ B` represents functions.

Numeric codes identify sorts by tag and symbols by the pair of sort and symbol
tags. `tag%` hashes a string, and `Tag.join` combines tags. A dictionary proof
checks consistent interpretation on the finite support of the theory and query,
so no global injectivity property of the hash function is required.
-/

section
namespace OAI.NumberTheory.EffectiveVojta

universe u v

inductive Tag
  | atom (n : ℕ)
  | join (a b : Tag)

namespace Tag

-- Just to get low collision rates for our use; of course no correctness
-- depends on injectivity. Prefer operations that reduce quickly in the kernel.
def modulus : ℕ := 2^89-1

def block (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  Nat.casesOn n f (fun _ => f)

def combine (x y : ℕ) : ℕ :=
  block x (block y (fun x y => (((x+y+179147)*(x+y+179147)+x)%modulus))) x y

def key : Tag → ℕ
  | atom n => n
  | join a b => combine a.key b.key


end Tag

/-- A sort. -/
structure Fam (C : Type u) where
  tag : Tag
  ty : C → Type
  nonempty : ∀ c, Nonempty (ty c)

namespace Fam
variable {C : Type u}

instance instCoeFunForallType : CoeFun (Fam C) (fun _ => C → Type) := ⟨ty⟩

def key (A : Fam C) : ℕ := A.tag.key

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def prop : Fam C := ⟨(OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 103059405164568005425988794) (instOfNatNat (nat_lit 103059405164568005425988794)))), fun _ => Prop, fun _ => ⟨True⟩⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def arr (A B : Fam C) : Fam C :=
  ⟨.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 270426674391238669078574025) (instOfNatNat (nat_lit 270426674391238669078574025))))) (.join A.tag B.tag),
    fun c => A c → B c, fun c => (B.nonempty c).map (fun b _ => b)⟩

end Fam

scoped infixr:25 " ⟶ₛ " => Fam.arr

/-- A structure interpreting each sort `A` and each (tagged) section. Also
has application at each pair of sorts, and a unary relation for "is true".
There are *no* axioms. See `Event` for transfer. -/
structure ManySortedModel (C : Type u) where
  ty : Fam C → Type
  fn (A : Fam C) (t : Tag) : (∀ c, A c) → ty A
  app : {A B : Fam C} → ty (A ⟶ₛ B) → ty A → ty B
  truth : ty .prop → Prop

namespace ManySortedModel

variable {C : Type u} {A B : Fam C}

instance instCoeFunTyArrForall (M : ManySortedModel C) : CoeFun (M.ty (A ⟶ₛ B)) (fun _ => M.ty A → M.ty B) :=
  ⟨M.app⟩
instance instCoeSortTyPropProp (M : ManySortedModel C) : CoeSort (M.ty .prop) Prop := ⟨M.truth⟩

/-- The standard structures. -/
def std (c : C) : ManySortedModel C where
  ty X := X c
  fn _ _ f := f c
  app g x := g x
  truth p := p

def env (M : ManySortedModel C) : List (Fam C) → Type
  | [] => Unit
  | X :: Δ => M.ty X × M.env Δ

/-- Countable saturation, only for `Internal` predicates. -/
class Saturated (M : ManySortedModel C) : Prop where
  prefixes : ∀ {A : Fam C} (q : ℕ → M.ty (A ⟶ₛ .prop)),
    (∀ n : ℕ, ∃ x, ∀ i < n, q i x) → ∃ x, ∀ i, q i x

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Operations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebraic operations in many-sorted models

`M.N`, `M.Z`, `M.Q` and `M.R` are numerical sorts. Arithmetic operations
and relations on a sort are interpreted through tagged sections over the
standard contexts.

`M.ofNat` takes an internal natural number. The external cast constructs an
internal numeral from zero and successor before applying `M.ofNat`. Powers
with external natural exponents convert the exponent in the same way.
For an internal exponent use `M.pow`.
-/

section

noncomputable section

universe u

namespace OAI.NumberTheory.EffectiveVojta.Fam

variable {C : Type u}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
abbrev nat : Fam C := ⟨(OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000119000784001424) (instOfNatNat (nat_lit 1000119000784001424)))), fun _ => ℕ, fun _ => inferInstance⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
abbrev int : Fam C := ⟨(OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000767001418) (instOfNatNat (nat_lit 1000114000767001418)))), fun _ => ℤ, fun _ => inferInstance⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
abbrev rat : Fam C := ⟨(OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000123000808001460) (instOfNatNat (nat_lit 1000123000808001460)))), fun _ => ℚ, fun _ => inferInstance⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
abbrev real : Fam C := ⟨(OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000126001181003889004467) (instOfNatNat (nat_lit 1000126001181003889004467)))), fun _ => ℝ, fun _ => inferInstance⟩

/-!
### Instance inference note

E.g. elaborating `(M.ofInt x : M.R) ≤ M.ofInt y` (for the definitions
below) may require postponing resolution of
`(c : C) → IntCast (Fam.ty ?A c)`. Unfortunately a discrimination tree
key with this projection (stuck on a metavariable) can mean Lean reports
failure immediately, never reaching a concrete instance (like for `ℝ`)
that *could* unify, i.e. that would force postponement.

Workaround for common cases, to cut down on manual annotations of `A`:
have at least one semireducible family with instances (here an unused copy
of the reals), so we can get postponement even with these restricted keys.
-/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def sentinel : Fam C := ⟨(OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 252855257859462856454543011) (instOfNatNat (nat_lit 252855257859462856454543011)))), fun _ => ℝ, fun _ => inferInstance⟩

instance (c : C) : Field (sentinel c) := inferInstanceAs (Field ℝ)
instance (c : C) : LinearOrder (sentinel c) := inferInstanceAs (LinearOrder ℝ)

end OAI.NumberTheory.EffectiveVojta.Fam

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

variable {C : Type u} (M : ManySortedModel C)

abbrev N := M.ty .nat
abbrev Z := M.ty .int
abbrev Q := M.ty .rat
abbrev R := M.ty .real

variable (A : Fam C)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, Zero (A c)] : Zero (M.ty A) :=
  ⟨M.fn A ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737))))) (fun c => (0 : A c))⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, One (A c)] : One (M.ty A) :=
  ⟨M.fn A ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457))))) (fun c => (1 : A c))⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, Neg (A c)] : Neg (M.ty A) :=
  ⟨fun x => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A A)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000119000788001423) (instOfNatNat (nat_lit 1000119000788001423))))) (fun c (a : A c) => -a) x⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, Inv (A c)] : Inv (M.ty A) :=
  ⟨fun x => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A A)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000767001420) (instOfNatNat (nat_lit 1000114000767001420))))) (fun c (a : A c) => a⁻¹) x⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, Add (A c)] : Add (M.ty A) :=
  ⟨fun x y => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A A))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300))))) (fun c (a b : A c) => a + b) x y⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, Sub (A c)] : Sub (M.ty A) :=
  ⟨fun x y => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A A))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000124000834001511) (instOfNatNat (nat_lit 1000124000834001511))))) (fun c (a b : A c) => a - b) x y⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, Mul (A c)] : Mul (M.ty A) :=
  ⟨fun x y => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A A))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467))))) (fun c (a b : A c) => a * b) x y⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, Div (A c)] : Div (M.ty A) :=
  ⟨fun x y => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A A))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000109000732001360) (instOfNatNat (nat_lit 1000109000732001360))))) (fun c (a b : A c) => a / b) x y⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, LE (A c)] : LE (M.ty A) :=
  ⟨fun x y => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434))))) (fun c (a b : A c) => a ≤ b) x y⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, LT (A c)] : LT (M.ty A) :=
  ⟨fun x y => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.prop C)))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000449) (instOfNatNat (nat_lit 1000114000449))))) (fun c (a b : A c) => a < b) x y⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, Min (A c)] : Min (M.ty A) :=
  ⟨fun x y => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A A))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000118000786001433) (instOfNatNat (nat_lit 1000118000786001433))))) (fun c (a b : A c) => min a b) x y⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, Max (A c)] : Max (M.ty A) :=
  ⟨fun x y => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A A))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000118000778001419) (instOfNatNat (nat_lit 1000118000778001419))))) (fun c (a b : A c) => max a b) x y⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Internal natural successor. -/
def succ (x : M.N) : M.N :=
  M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat C))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000127001206004014004635) (instOfNatNat (nat_lit 1000127001206004014004635))))) (fun _ => Nat.succ) x

/-- Literal numerals via zero and succ, for effective search. For algebra
in `ManySortedModel`, see below instead (`NatCast`). -/
def raw (n : ℕ) : M.N := Nat.rec 0 (fun _ k => M.succ k) n

variable {A}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Internal natural cast. -/
abbrev ofNat [∀ c, NatCast (A c)] (x : M.N) : M.ty A :=
  M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832))))) (fun c (n : ℕ) => (n : A c)) x

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Internal integer cast. -/
abbrev ofInt [∀ c, IntCast (A c)] (x : M.Z) : M.ty A :=
  M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.int C) A)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062683034652203826) (instOfNatNat (nat_lit 489419801062683034652203826))))) (fun c (n : ℤ) => (n : A c)) x

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Internal rational cast. -/
abbrev ofRat [∀ c, RatCast (A c)] (x : M.Q) : M.ty A :=
  M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) A)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 489419801062692034693203868) (instOfNatNat (nat_lit 489419801062692034693203868))))) (fun c (n : ℚ) => (n : A c)) x

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Internal power by natural exponent. -/
abbrev pow [∀ c, Pow (A c) ℕ] (x : M.ty A) (n : M.N) : M.ty A :=
  M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) A))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000121000810001487) (instOfNatNat (nat_lit 1000121000810001487))))) (fun c (a : A c) (k : ℕ) => a ^ k) x n

variable (A)

instance instNatCastTyOfTy [∀ c, NatCast (A c)] : NatCast (M.ty A) :=
  ⟨fun n => M.ofNat (M.raw n)⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Internal real logarithm. -/
def log (x : M.R) : M.R := M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000117000786001435) (instOfNatNat (nat_lit 1000117000786001435))))) (fun _ => Real.log) x

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Internal real exponential. -/
def exp (x : M.R) : M.R := M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (@OAI.NumberTheory.EffectiveVojta.Fam.real C))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000110000753001408) (instOfNatNat (nat_lit 1000110000753001408))))) (fun _ => Real.exp) x

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_FiniteTuples
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External finite tuples of internal elements

`M.list` and `M.pack` produce an internal list and a function on internal
naturals, respectively. Use `list_nil` and `list_cons` for the list equations.
-/

section

namespace OAI.NumberTheory.EffectiveVojta

universe u
variable {C : Type u}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- The list sort. -/
abbrev Fam.list (A : Fam C) : Fam C :=
  ⟨.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000120001131003769004403) (instOfNatNat (nat_lit 1000120001131003769004403))))) A.tag, fun c => List (A c), fun _ => ⟨[]⟩⟩

namespace ManySortedModel

variable (M : ManySortedModel C) {A B : Fam C}

section

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def lnil : M.ty A.list :=
  M.fn A.list ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387))))) (fun _ => [])

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def lcons (x : M.ty A) (xs : M.ty A.list) : M.ty A.list :=
  M.fn (A ⟶ₛ A.list ⟶ₛ A.list) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792))))) (fun _ => List.cons) x xs

end

/-- Internal list associated to an external finite tuple of internal elements. -/
def list (l : List (M.ty A)) : M.ty A.list :=
  l.foldr M.lcons M.lnil

attribute [irreducible] list

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Pack an external finite sequence of internal elements as an internal function.
`d` supplies the default value outside the range. -/
@[expose] def pack (d : M.ty A) {n : ℕ} (f : Fin n → M.ty A) : M.ty (.nat ⟶ₛ A) :=
  M.fn (A.list ⟶ₛ A ⟶ₛ .nat ⟶ₛ A) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 141743180769358085119245808) (instOfNatNat (nat_lit 141743180769358085119245808)))))
    (fun c (l : List (A c)) d i => l.getD i d) (M.list (List.ofFn f)) d

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Language
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-sorted search language

The language has constants, unary and binary function symbols and a unary
predicate. De Bruijn indices represent variables. A loose variable defaults
to the first constant.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

inductive Tm
  | var (i : ℕ)
  | con (k : ℕ)
  | un (k : ℕ) (t : Tm)
  | bin (k : ℕ) (t u : Tm)

inductive Fm
  | eq (t u : Tm)
  | neg (φ : Fm)
  | conj (φ ψ : Fm)
  | all (φ : Fm)
  | truth (t : Tm)

structure World where
  D : Type
  con : ℕ → D
  un : ℕ → D → D
  bin : ℕ → D → D → D
  truth : D → Prop

def Tm.eval (t : Tm) (w : World) (e : List w.D) : w.D :=
  match t with
  | .var i => e[i]?.getD (w.con 0)
  | .con k => w.con k
  | .un k t => w.un k (t.eval w e)
  | .bin k t u => w.bin k (t.eval w e) (u.eval w e)

def Fm.eval (φ : Fm) (w : World) (e : List w.D) : Prop :=
  match φ with
  | .eq t u => t.eval w e = u.eval w e
  | .neg ψ => ¬ ψ.eval w e
  | .conj ψ χ => ψ.eval w e ∧ χ.eval w e
  | .all ψ => ∀ x, ψ.eval w (x :: e)
  | .truth t => w.truth (t.eval w e)

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_TheoryExtension
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instInvTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMaxTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMinTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNegTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer over a finite first-order theory

`Event P` records a proof using finitely many assumptions transferred across
all contexts. It packages the theory as one formula in the one-sorted syntax.
The construction of an event must be exposed to project its formula.

Each one-sorted structure gives a many-sorted reduct. The converse construction
for standard models requires checking symbol agreement on a finite support.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel
open HerbrandSearch

universe u

/-! ## From any raw model to a many-sorted model

Sorts are encoded in the raw model via unary symbols ("normalization"),
`un` with index the sort key. Elements of the sort are the range of its
normalization function. Thus, interpreting the entire many-sorted language
requires no structural conditions whatsoever on the raw model.
-/

def reduct (C : Type u) (w : World) : ManySortedModel C where
  ty A := Set.range (w.un A.key)
  fn A t _ :=
    ⟨w.un A.key (w.con (Nat.pair A.key t.key)), _, rfl⟩
  app {A B} g x :=
    ⟨w.un B.key (w.bin (Nat.pair A.key B.key) g.val x.val), _, rfl⟩
  truth p := w.truth p.val

/-! ## From a standard context to a raw model -/

/-- Labels are semantic data to enter into a dictionary for standard
interpretation. -/
inductive Label (C : Type u)
  | sort (A : Fam C)
  | sym (A : Fam C) (t : Tag) (f : ∀ c, A c)

/-- We record dependencies on labels via these trees. -/
inductive Trace (C : Type u)
  | empty
  | leaf (l : Label C)
  | pair (left right : Trace C)

variable {C : Type u}

/-- Realization of a many-sorted model in a raw model, relative to a function
`k : Label → Label` marking a suitable set of "good" labels (its fixed
points). In one important case, for standard many-sorted models, this function will
look up the label's key in a dictionary. In the other important case,
for the reduct of a raw model, it is simply `id`.
-/
structure Worldward (k : Label C → Label C) (M : ManySortedModel C) (w : World) where
  enc (A : Fam C) : M.ty A → w.D
  inj (A : Fam C) (h : k (.sort A) = .sort A) : Function.Injective (enc A)
  onto (A : Fam C) (h : k (.sort A) = .sort A) :
    Set.range (enc A) = Set.range (w.un A.key)
  fn (A : Fam C) (t : Tag) (f : ∀ c, A c)
      (h : k (.sort A) = .sort A) (hf : k (.sym A t f) = .sym A t f) :
    enc A (M.fn A t f) = w.un A.key (w.con (Nat.pair A.key t.key))
  app (A B : Fam C)
      (ha : k (.sort A) = .sort A) (hb : k (.sort B) = .sort B)
      (hab : k (.sort (A ⟶ₛ B)) = .sort (A ⟶ₛ B))
      (g : M.ty (A ⟶ₛ B)) (x : M.ty A) :
    enc B (M.app g x) = w.un B.key
      (w.bin (Nat.pair A.key B.key) (enc (A ⟶ₛ B) g) (enc A x))
  truth (hp : k (.sort .prop) = .sort .prop) (x : M.ty .prop) :
    M.truth x ↔ w.truth (enc .prop x)

def worldwardRefl (C : Type u) (w : World) : Worldward id (reduct C w) w where
  enc _ := Subtype.val
  inj _ _ := Subtype.val_injective
  onto _ _ := Subtype.range_val
  fn _ _ _ _ _ := rfl
  app _ _ _ _ _ _ _ := rfl
  truth _ _ := Iff.rfl

/-! ## Events -/

/-- Explicit theory and bookkeeping to certify validity in standard
contexts.

Think of `trail` as a tree-valued decoration on the formula recording the
labels it needs. If the dictionary recovers those labels, the tree obtained
with `k` the dictionary lookup agrees with the tree obtained with
`k = id`, and we get validity.

We only ever combine trails with `pair`; a single label `l` contributes
`leaf (k l)`. This design allows the agreement proof by reflexivity. -/
structure Ev (C : Type u) where
  fm : Fm
  trail : (Label C → Label C) → Trace C
  valid : ∀ k, trail k = trail id → ∀ c w, Worldward k (std c) w → fm.eval w []

/-- `P` holds whenever the reduct is saturated and a single raw sentence
holds, which is true in the standard contexts (in the sense of `Ev`). -/
structure Event (P : ManySortedModel C → Prop) extends Ev C where
  good : ∀ w, (reduct C w).Saturated → fm.eval w [] → P (reduct C w)

def Ev.top (C : Type u) : Ev C where
  fm := .eq (.con 0) (.con 0)
  trail _ := .empty
  valid _ _ _ _ _ := rfl

def Ev.conj (e d : Ev C) : Ev C where
  fm := .conj e.fm d.fm
  trail k := .pair (e.trail k) (d.trail k)
  valid k h c w r :=
    ⟨e.valid k (Trace.pair.inj h).1 c w r, d.valid k (Trace.pair.inj h).2 c w r⟩

variable {P Q : ManySortedModel C → Prop}

def Event.of_forall (h : ∀ M, P M) : Event P where
  toEv := Ev.top _
  good _ _ _ := h _

def Event.and (e : Event P) (d : Event Q) : Event (fun M => P M ∧ Q M) where
  toEv := e.toEv.conj d.toEv
  good _ hs h := ⟨e.good _ hs h.1, d.good _ hs h.2⟩

def Event.mono (e : Event P) (h : ∀ M, P M → Q M) : Event Q where
  toEv := e.toEv
  good _ hs hh := h _ (e.good _ hs hh)

def Event.mp (e : Event P) (d : Event (fun M => P M → Q M)) : Event Q :=
  (e.and d).mono fun _ h => h.2 h.1

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_GenericModel
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instInvTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMaxTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMinTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNegTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing a finite event by specialization

`at_generic M => ...` builds an event. Inside the block, `here% h` specializes
an event `h : Event P` to a proof of `P M`.

The elaborator collects the individual events used by the block and intersects
them. Every specialization must refer to an event available before introducing
`M`. The kernel checks the resulting proof over this finite intersection.
-/

namespace OAI.NumberTheory.EffectiveVojta.Generic
open ManySortedModel

universe u
variable {C : Type u}

@[expose] def cons (p q : ManySortedModel C → Prop) (x : ManySortedModel C) : Prop :=
  p x → q x

@[expose] def Grant (x : ManySortedModel C) : Prop :=
  ∀ p, Event p → p x

open Lean Meta Elab Tactic

end OAI.NumberTheory.EffectiveVojta.Generic
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Arithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic on the internal numerical sorts

`M.Basic` supplies an ordered semiring of internal naturals, an ordered ring of
internal integers and ordered fields of internal rationals and reals. It also
records logarithm and exponential laws. For an additional field sort `A`,
`M.FieldLaws A` supplies the field laws and `(M.oRat A).toAlgebra` gives the
algebra over the internal rationals.

For transfer to a standard context, express formulas using the basic operations
on the sorts. The bundled structures need not agree definitionally with the
standard ones. In particular, use `nsmul_eq_mul`, `M.ofInt_intCast` and
`M.ofRat_ratCast` to express external scalar operations internally.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C) (A : Fam C)

/-! ## Classes -/

/-- Commutative semiring laws including characteristic zero. -/
class SemiringLaws [∀ c, CommSemiring (A c)] : Prop where
  add_assoc : ∀ x y z : M.ty A, x + y + z = x + (y + z)
  add_comm : ∀ x y : M.ty A, x + y = y + x
  add_zero : ∀ x : M.ty A, x + 0 = x
  zero_add : ∀ x : M.ty A, 0 + x = x
  mul_assoc : ∀ x y z : M.ty A, x * y * z = x * (y * z)
  mul_comm : ∀ x y : M.ty A, x * y = y * x
  mul_one : ∀ x : M.ty A, x * 1 = x
  one_mul : ∀ x : M.ty A, 1 * x = x
  mul_zero : ∀ x : M.ty A, x * 0 = 0
  zero_mul : ∀ x : M.ty A, 0 * x = 0
  mul_add : ∀ x y z : M.ty A, x * (y + z) = x * y + x * z
  add_mul : ∀ x y z : M.ty A, (x + y) * z = x * z + y * z
  pow_zero : ∀ x : M.ty A, M.pow x 0 = 1
  pow_succ : ∀ (x : M.ty A) n, M.pow x (n + 1) = M.pow x n * x
  zero_ne_one : (0 : M.ty A) ≠ 1
  ofNat_injective : Function.Injective (M.ofNat (A := A))
  ofNat_zero : (M.ofNat 0 : M.ty A) = 0
  ofNat_one : (M.ofNat 1 : M.ty A) = 1
  ofNat_add : ∀ x y, (M.ofNat (x + y) : M.ty A) = M.ofNat x + M.ofNat y
  ofNat_mul : ∀ x y, (M.ofNat (x * y) : M.ty A) = M.ofNat x * M.ofNat y

/-- Commutative ring laws including characteristic zero. -/
class RingLaws [∀ c, CommRing (A c)] : Prop extends M.SemiringLaws A where
  neg_add_cancel : ∀ x : M.ty A, -x + x = 0
  sub_eq : ∀ x y : M.ty A, x - y = x + -y
  ofInt_injective : Function.Injective (M.ofInt (A := A))
  ofInt_zero : (M.ofInt 0 : M.ty A) = 0
  ofInt_one : (M.ofInt 1 : M.ty A) = 1
  ofInt_add : ∀ x y, (M.ofInt (x + y) : M.ty A) = M.ofInt x + M.ofInt y
  ofInt_mul : ∀ x y, (M.ofInt (x * y) : M.ty A) = M.ofInt x * M.ofInt y
  ofInt_ofNat : ∀ x, (M.ofInt (M.ofNat x) : M.ty A) = M.ofNat x

/-- Characteristic-zero field laws. -/
class FieldLaws [∀ c, Field (A c)] : Prop extends M.RingLaws A where
  mul_inv : ∀ x : M.ty A, x ≠ 0 → x * x⁻¹ = 1
  div_eq : ∀ x y : M.ty A, x / y = x * y⁻¹
  inv_zero : (0 : M.ty A)⁻¹ = 0
  ofRat_zero : (M.ofRat 0 : M.ty A) = 0
  ofRat_one : (M.ofRat 1 : M.ty A) = 1
  ofRat_add : ∀ x y, (M.ofRat (x + y) : M.ty A) = M.ofRat x + M.ofRat y
  ofRat_mul : ∀ x y, (M.ofRat (x * y) : M.ty A) = M.ofRat x * M.ofRat y
  ofRat_ofNat : ∀ x, (M.ofRat (M.ofNat x) : M.ty A) = M.ofNat x
  ofRat_ofInt : ∀ x, (M.ofRat (M.ofInt x) : M.ty A) = M.ofInt x

/-- Linear order compatible with semiring operations. -/
class OrderLaws [∀ c, CommSemiring (A c)] [∀ c, LinearOrder (A c)] : Prop where
  refl : ∀ x : M.ty A, x ≤ x
  trans : ∀ x y z : M.ty A, x ≤ y → y ≤ z → x ≤ z
  antisymm : ∀ x y : M.ty A, x ≤ y → y ≤ x → x = y
  total : ∀ x y : M.ty A, x ≤ y ∨ y ≤ x
  lt : ∀ x y : M.ty A, x < y ↔ x ≤ y ∧ ¬y ≤ x
  min_yes : ∀ x y : M.ty A, x ≤ y → min x y = x
  min_no : ∀ x y : M.ty A, ¬x ≤ y → min x y = y
  max_yes : ∀ x y : M.ty A, x ≤ y → max x y = y
  max_no : ∀ x y : M.ty A, ¬x ≤ y → max x y = x
  zero_one : (0 : M.ty A) ≤ 1
  add : ∀ x y z : M.ty A, x ≤ y → x + z ≤ y + z
  add_cancel : ∀ x y z : M.ty A, x + y ≤ x + z → y ≤ z
  mul_left : ∀ x y z : M.ty A, 0 < x → y < z → x * y < x * z
  mul_right : ∀ x y z : M.ty A, x < y → 0 < z → x * z < y * z
  ofNat_le : ∀ {x y}, (M.ofNat x : M.ty A) ≤ M.ofNat y ↔ x ≤ y

/-- Some exponential and logarithmic laws. -/
class LogLaws : Prop where
  log_zero : M.log 0 = 0
  log_one : M.log 1 = 0
  exp_zero : M.exp 0 = 1
  exp_pos : ∀ x, 0 < M.exp x
  log_exp : ∀ x, M.log (M.exp x) = x
  exp_log : ∀ {x}, 0 < x → M.exp (M.log x) = x
  exp_add : ∀ x y, M.exp (x + y) = M.exp x * M.exp y
  exp_neg : ∀ x, M.exp (-x) = (M.exp x)⁻¹
  exp_le_exp : ∀ {x y}, M.exp x ≤ M.exp y ↔ x ≤ y
  log_mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → M.log (x * y) = M.log x + M.log y
  log_div : ∀ {x y}, x ≠ 0 → y ≠ 0 → M.log (x / y) = M.log x - M.log y
  log_inv : ∀ x, M.log (x⁻¹) = -M.log x
  log_neg_eq_log : ∀ x, M.log (-x) = M.log x
  log_pow' : ∀ x n, M.log (M.pow x n) = M.ofNat n * M.log x
  log_le_log : ∀ {x y}, 0 < x → x ≤ y → M.log x ≤ M.log y
  log_nonneg : ∀ {x}, 1 ≤ x → 0 ≤ M.log x
  log_pos : ∀ {x}, 1 < x → 0 < M.log x
  log_nonpos : ∀ {x}, 0 ≤ x → x ≤ 1 → M.log x ≤ 0
  log_le_sub_one_of_pos : ∀ {x}, 0 < x → M.log x ≤ x - 1
  exp_one_lt_three : M.exp 1 < 3

/-- Basic arithmetic on the four numerical sorts. -/
class Basic : Prop extends M.LogLaws where
  n_semiring : M.SemiringLaws .nat
  n_order : M.OrderLaws .nat
  z_ring : M.RingLaws .int
  z_order : M.OrderLaws .int
  q_field : M.FieldLaws .rat
  q_order : M.OrderLaws .rat
  r_field : M.FieldLaws .real
  r_order : M.OrderLaws .real
  succ_eq : ∀ x : M.N, M.succ x = x + 1
  n_nonneg : ∀ x : M.N, 0 ≤ x
  n_add : ∀ x y : M.N, x ≤ y → ∃ z, y = x + z
  n_sub : ∀ x y z : M.N, x - y ≤ z ↔ x ≤ z + y
  n_discrete : ∀ x y : M.N, x < y + 1 ↔ x ≤ y
  ofNat_self : ∀ x, (M.ofNat x : M.N) = x
  ofInt_self : ∀ x, (M.ofInt x : M.Z) = x
  ofRat_self : ∀ x, (M.ofRat x : M.Q) = x
  ofInt_le : ∀ {x y}, (M.ofInt x : M.R) ≤ M.ofInt y ↔ x ≤ y
  ofRat_le : ∀ {x y}, (M.ofRat x : M.R) ≤ M.ofRat y ↔ x ≤ y

attribute [instance] Basic.n_semiring Basic.z_ring Basic.q_field Basic.r_field
attribute [instance] Basic.n_order Basic.z_order Basic.q_order Basic.r_order

export SemiringLaws (ofNat_injective ofNat_zero ofNat_one ofNat_add ofNat_mul)
export RingLaws (ofInt_injective ofInt_zero ofInt_one ofInt_add ofInt_mul ofInt_ofNat)
export FieldLaws (ofRat_zero ofRat_one ofRat_add ofRat_mul ofRat_ofNat ofRat_ofInt)
export OrderLaws (ofNat_le)
export Basic (ofInt_le ofRat_le ofNat_self ofInt_self ofRat_self)
export LogLaws (log_zero log_one log_mul log_div log_inv log_neg_eq_log log_pow' log_le_log
  log_nonneg log_nonpos log_pos log_le_sub_one_of_pos log_exp exp_log exp_zero exp_pos
  exp_add exp_neg exp_le_exp exp_one_lt_three)

attribute [simp] ofNat_zero ofNat_one ofNat_self ofInt_zero ofInt_one ofInt_self ofInt_ofNat
  ofRat_zero ofRat_one ofRat_self ofRat_ofNat ofRat_ofInt log_zero log_one exp_zero log_exp

/-! ## Installing algebraic structure -/

variable [M.Basic]

@[simp] theorem raw_eq (n : ℕ) : M.raw n = n := (M.ofNat_self _).symm

theorem raw_add_one (n : ℕ) : M.raw (n + 1) = M.raw n + 1 :=
  Basic.succ_eq _

theorem n_cast_zero : ((0 : ℕ) : M.N) = 0 := (M.raw_eq _).symm

theorem n_cast_succ (n : ℕ) : ((n + 1 : ℕ) : M.N) = n + (1 : M.N) := by
  simpa only [raw_eq] using M.raw_add_one n

instance instCommSemiringTyOfSemiringLaws [∀ c, CommSemiring (A c)] [M.SemiringLaws A] : CommSemiring (M.ty A) where
  add_assoc := SemiringLaws.add_assoc
  add_comm := SemiringLaws.add_comm
  add_zero := SemiringLaws.add_zero
  zero_add := SemiringLaws.zero_add
  nsmul := nsmulRec
  mul_assoc := SemiringLaws.mul_assoc
  mul_comm := SemiringLaws.mul_comm
  mul_one := SemiringLaws.mul_one
  one_mul := SemiringLaws.one_mul
  mul_zero := SemiringLaws.mul_zero
  zero_mul := SemiringLaws.zero_mul
  left_distrib := SemiringLaws.mul_add
  right_distrib := SemiringLaws.add_mul
  npow n x := M.pow x n
  npow_zero x := by
    change M.pow x ((0 : ℕ) : M.N) = _
    rw [n_cast_zero, SemiringLaws.pow_zero]
  npow_succ n x := by
    change M.pow x ((n + 1 : ℕ) : M.N) = M.pow x (n : M.N) * x
    rw [n_cast_succ, SemiringLaws.pow_succ]
  toNatCast := inferInstance
  natCast_zero := M.ofNat_zero
  natCast_succ n := by
    change M.ofNat (M.raw _) = M.ofNat (M.raw n) + 1
    rw [raw_add_one, ofNat_add, ofNat_one]

instance instCommRingTyOfRingLaws [∀ c, CommRing (A c)] [M.RingLaws A] : CommRing (M.ty A) where
  __ := (inferInstance : CommSemiring (M.ty A))
  neg_add_cancel := RingLaws.neg_add_cancel
  toSub := inferInstance
  sub_eq_add_neg := RingLaws.sub_eq
  zsmul := zsmulRec

instance instNontrivialTyOfSemiringLaws [∀ c, CommSemiring (A c)] [M.SemiringLaws A] : Nontrivial (M.ty A) where
  exists_pair_ne := ⟨0, 1, SemiringLaws.zero_ne_one⟩

instance instFieldTyOfFieldLaws [∀ c, Field (A c)] [M.FieldLaws A] : Field (M.ty A) where
  toDiv := inferInstance
  div_eq_mul_inv := FieldLaws.div_eq
  mul_inv_cancel := FieldLaws.mul_inv
  inv_zero := FieldLaws.inv_zero
  nnqsmul q x := NNRat.castRec q * x
  qsmul q x := Rat.castRec q * x

-- Specializations as additional instances. Helps e.g. `exact_mod_cast`: in
-- some tactics with projection reduction disabled, synthesis concerning
-- `Fam.ty` can fail, which might otherwise block synthesis for these sorts.
@[reducible] instance instCommSemiringN : CommSemiring M.N := inferInstance
@[reducible] instance instCommRingZ : CommRing M.Z := inferInstance
@[reducible] instance instFieldQ : Field M.Q := inferInstance

/-! ## Internal casts and towers -/

abbrev oInt [∀ c, CommRing (A c)] [M.RingLaws A] : M.Z →+* M.ty A where
  toFun := M.ofInt
  map_zero' := ofInt_zero
  map_one' := ofInt_one
  map_add' := ofInt_add
  map_mul' := ofInt_mul

abbrev oRat [∀ c, Field (A c)] [M.FieldLaws A] : M.Q →+* M.ty A where
  toFun := M.ofRat
  map_zero' := ofRat_zero
  map_one' := ofRat_one
  map_add' := ofRat_add
  map_mul' := ofRat_mul

variable {A}

-- External casts commute with the internal ones.
@[simp] theorem ofNat_natCast [∀ c, NatCast (A c)] (n : ℕ) :
    M.ofNat (n : M.N) = (n : M.ty A) := by
  rw [← raw_eq]
  rfl

section
variable [∀ c, CommRing (A c)] [M.RingLaws A]

@[simp] theorem ofInt_intCast (n : ℤ) : M.ofInt (n : M.Z) = (n : M.ty A) :=
  map_intCast (M.oInt A) n

@[simp] theorem ofInt_natCast (n : ℕ) : M.ofInt (n : M.Z) = (n : M.ty A) :=
  map_natCast (M.oInt A) n

end

section
variable [∀ c, Field (A c)] [M.FieldLaws A]

@[simp] theorem ofRat_ratCast (q : ℚ) : M.ofRat (q : M.Q) = (q : M.ty A) :=
  map_ratCast (M.oRat A) q

@[simp] theorem ofRat_intCast (n : ℤ) : M.ofRat (n : M.Q) = (n : M.ty A) :=
  map_intCast (M.oRat A) n

@[simp] theorem ofRat_natCast (n : ℕ) : M.ofRat (n : M.Q) = (n : M.ty A) :=
  map_natCast (M.oRat A) n

end

@[simp] theorem ofNat_num [∀ c, NatCast (A c)] (n : ℕ) [n.AtLeastTwo] :
    M.ofNat ofNat(n) = (ofNat(n) : M.ty A) := M.ofNat_natCast n

@[simp] theorem ofInt_num [∀ c, CommRing (A c)] [M.RingLaws A] (n : ℕ) [n.AtLeastTwo] :
    M.ofInt ofNat(n) = (ofNat(n) : M.ty A) := M.ofInt_natCast n

@[simp] theorem ofRat_num [∀ c, Field (A c)] [M.FieldLaws A] (n : ℕ) [n.AtLeastTwo] :
    M.ofRat ofNat(n) = (ofNat(n) : M.ty A) := M.ofRat_natCast n

/-! ## Standard naturals -/

/-! ## Logarithms -/

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Formulas
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instInvTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMaxTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMinTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNegTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy
attribute [-simp] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt_intCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt_natCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt_num _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofNat_natCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofNat_num _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_intCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_natCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_num _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofRat_ratCast _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.raw_eq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Syntax and semantics of transferred formulas

The constructors build a many-sorted interpretation, a one-sorted formula,
the required label lookups and a proof relating the two interpretations.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow

open HerbrandSearch

universe u
variable {C : Type u}

variable {Γ : List (Fam C)} {A B : Fam C} {k : Label C → Label C} {M : ManySortedModel C} {w : World}

/-- Matching environments. Variables of a given sort are obtained
by applying that sort's normalizer to raw variables. -/
def Match (r : Worldward k M w) : {Γ : List (Fam C)} → env M Γ → List w.D → Prop
  | [], _, _ => True
  | _ :: _, _, [] => False
  | A :: _, u, y :: v => r.enc A u.1 = w.un A.key y ∧ Match r u.2 v

theorem Match.cons {r : Worldward k M w} {u : env M Γ} {v : List w.D}
    (h : Match r u v) {x : M.ty A} {y : w.D} (hxy : r.enc A x = w.un A.key y) :
    Match r (Γ := A :: Γ) (x, u) (y :: v) := by
  exact ⟨hxy, h⟩

theorem Match.nil (r : Worldward k M w) {v : List w.D} :
    Match r (Γ := []) () v := True.intro

/-- Shallow variable. -/
structure V (Γ : List (Fam C)) (A : Fam C) where
  denote (M : ManySortedModel C) : env M Γ → M.ty A
  index : ℕ
  correct : ∀ {k M w} (r : Worldward k M w) {u : env M Γ} {v}, Match r u v →
    r.enc A (denote M u) = w.un A.key ((Tm.var index).eval w v)

/-- Shallow term, generating a raw term correctly representing its
value *after* applying the sort's normalizer. -/
structure T (Γ : List (Fam C)) (A : Fam C) where
  denote (M : ManySortedModel C) : env M Γ → M.ty A
  raw : Tm
  trail : (Label C → Label C) → Trace C
  correct : ∀ {k M w} (r : Worldward k M w), trail k = trail id →
    ∀ {u : env M Γ} {v}, Match r u v →
    r.enc A (denote M u) = w.un A.key (raw.eval w v)

/-- Shallow formula. -/
structure F (Γ : List (Fam C)) where
  denote (M : ManySortedModel C) : env M Γ → Prop
  raw : Fm
  trail : (Label C → Label C) → Trace C
  correct : ∀ {k M w} (r : Worldward k M w), trail k = trail id →
    ∀ {u : env M Γ} {v}, Match r u v → (denote M u ↔ raw.eval w v)

def V.zero : V (A :: Γ) A where
  denote _ u := u.1
  index := 0
  correct := by
    intro k M w r u v h
    cases v with
    | nil => rw [Match] at h; contradiction
    | cons => rw [Match] at h; simpa [Tm.eval] using h.1

def V.succ (i : V Γ A) : V (B :: Γ) A where
  denote M u := i.denote M u.2
  index := i.index.succ
  correct := by
    intro k M w r u v h
    cases v with
    | nil => rw [Match] at h; contradiction
    | cons => rw [Match] at h; simpa [Tm.eval] using i.correct r h.2

def T.var (i : V Γ A) : T Γ A where
  denote := i.denote
  raw := .var i.index
  trail _ := .empty
  correct r _ _ _ := i.correct r

def T.norm (x : T Γ A) : Tm := .un A.key x.raw

theorem T.correct_norm (x : T Γ A) (r : Worldward k M w) (hr : x.trail k = x.trail id)
    {u : env M Γ} {v} (h : Match r u v) :
    r.enc A (x.denote M u) = x.norm.eval w v := by
  rw [T.norm, Tm.eval]
  exact x.correct r hr h

def T.fn (A : Fam C) (t : Tag) (f : ∀ c, A c) : T Γ A where
  denote M _ := M.fn A t f
  raw := .con (Nat.pair A.key t.key)
  trail k := .pair (.leaf (k (.sort A))) (.leaf (k (.sym A t f)))
  correct := by
    intro k M w r hr u v _
    simp only [Trace.pair.injEq, Trace.leaf.injEq, id_eq] at hr
    rw [Tm.eval]
    exact r.fn A t f hr.1 hr.2

def T.app (f : T Γ (A ⟶ₛ B)) (x : T Γ A) : T Γ B where
  denote M u := M.app (f.denote M u) (x.denote M u)
  raw := .bin (Nat.pair A.key B.key) f.norm x.norm
  trail k := .pair (.pair (f.trail k) (x.trail k))
    (.pair (.pair (.leaf (k (.sort A))) (.leaf (k (.sort B)))) (.leaf (k (.sort (A ⟶ₛ B)))))
  correct := by
    intro k M w r hr u v h
    simp only [Trace.pair.injEq, Trace.leaf.injEq, id_eq] at hr
    obtain ⟨⟨hf, hx⟩, ⟨hA, hB⟩, hAB⟩ := hr
    rw [Tm.eval, ← x.correct_norm r hx h, ← f.correct_norm r hf h]
    exact r.app A B hA hB hAB _ _

def F.eq (x y : T Γ A) : F Γ where
  denote M u := x.denote M u = y.denote M u
  raw := .eq x.norm y.norm
  trail k := .pair (.leaf (k (.sort A))) (.pair (x.trail k) (y.trail k))
  correct := by
    intro k M w r hr u v h
    simp only [Trace.pair.injEq, Trace.leaf.injEq, id_eq] at hr
    obtain ⟨hA, hx, hy⟩ := hr
    rw [Fm.eval, ← x.correct_norm r hx h, ← y.correct_norm r hy h]
    exact (r.inj A hA).eq_iff.symm

def F.truth (x : T Γ Fam.prop) : F Γ where
  denote M u := M.truth (x.denote M u)
  raw := .truth x.norm
  trail k := .pair (.leaf (k (.sort .prop))) (x.trail k)
  correct := by
    intro k M w r hr u v h
    simp only [Trace.pair.injEq, Trace.leaf.injEq, id_eq] at hr
    rw [Fm.eval, ← x.correct_norm r hr.2 h]
    exact r.truth hr.1 _

def F.and (p q : F Γ) : F Γ where
  denote M u := p.denote M u ∧ q.denote M u
  raw := .conj p.raw q.raw
  trail k := .pair (p.trail k) (q.trail k)
  correct := by
    intro k M w r hr u v h
    simp only [Trace.pair.injEq] at hr
    rw [Fm.eval]
    exact and_congr (p.correct r hr.1 h) (q.correct r hr.2 h)

def F.neg (p : F Γ) : F Γ where
  denote M u := ¬ p.denote M u
  raw := .neg p.raw
  trail := p.trail
  correct := by
    intro k M w r hr u v h
    rw [Fm.eval]
    exact not_congr (p.correct r hr h)

def F.all (p : F (A :: Γ)) : F Γ where
  denote M u := ∀ x : M.ty A, p.denote M (x, u)
  raw := .all p.raw
  trail k := .pair (.leaf (k (.sort A))) (p.trail k)
  correct := by
    intro k M w r hr u v h
    simp only [Trace.pair.injEq, Trace.leaf.injEq, id_eq] at hr
    have ran := r.onto A hr.1
    rw [Fm.eval]
    constructor
    · intro hh y
      have hy : w.un A.key y ∈ Set.range (r.enc A) := by rw [ran]; exact ⟨y, rfl⟩
      obtain ⟨x, hxy⟩ := hy
      exact (p.correct r hr.2 (h.cons hxy)).mp (hh x)
    · intro hh x
      have hx : r.enc A x ∈ Set.range (w.un A.key) := by rw [← ran]; exact ⟨x, rfl⟩
      obtain ⟨y, hyx⟩ := hx
      exact (p.correct r hr.2 (h.cons hyx.symm)).mpr (hh y)

def F.true : F Γ where
  denote _ _ := True
  raw := .eq (.con 0) (.con 0)
  trail _ := .empty
  correct := by intro k M w r hr u v h; simp [Fm.eval]

/-- Derived connective. -/
def F.like (p : F Γ) (d : (M : ManySortedModel C) → env M Γ → Prop)
    (hd : ∀ M e, p.denote M e ↔ d M e) : F Γ where
  denote := d
  raw := p.raw
  trail := p.trail
  correct := by
    intro k M w r hr u v h
    exact (hd M u).symm.trans (p.correct r hr h)

def F.false : F Γ :=
  F.like (.neg .true) (fun _ _ => False) fun _ _ =>
    show (¬ True) ↔ _ from by simp

def F.imp (p q : F Γ) : F Γ :=
  F.like (.neg (.and p (.neg q))) (fun M u => p.denote M u → q.denote M u) fun M u =>
    show ¬(p.denote M u ∧ ¬ q.denote M u) ↔ _ from by simp

def F.or (p q : F Γ) : F Γ :=
  F.like (.imp (.neg p) q) (fun M u => p.denote M u ∨ q.denote M u) fun M u =>
    show (¬ p.denote M u → q.denote M u) ↔ _ from or_iff_not_imp_left.symm

def F.iff (p q : F Γ) : F Γ :=
  F.like (.and (.imp p q) (.imp q p)) (fun M u => p.denote M u ↔ q.denote M u) fun M u =>
    show ((p.denote M u → q.denote M u) ∧ (q.denote M u → p.denote M u)) ↔ _ from
      ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

def F.ex (p : F (A :: Γ)) : F Γ :=
  F.like (.neg (.all (.neg p))) (fun M u => ∃ x, p.denote M (x, u)) fun M u =>
    show ¬(∀ x : M.ty A, ¬p.denote M (x, u)) ↔ _ from not_forall_not

def pred (p : F (C := C) []) (M : ManySortedModel C) : Prop := p.denote M ()

/-- The finite transfer principle. -/
def transfer (p : F (C := C) []) (h : ∀ c, pred p (std c)) : Event (pred p) where
  fm := p.raw
  trail := p.trail
  valid _ hk c _ r := (p.correct r hk (.nil _)).mp (h c)
  good w _ hw := (p.correct (worldwardRefl C w) rfl (.nil _)).mpr hw

end OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_ArithmeticTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of the arithmetic laws

`basic` and `fieldLaws` establish the arithmetic structures on an event.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (A : Fam C)

@[reducible, expose] noncomputable def ec18004_617_1_0.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_1.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_617_1_2.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_3.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_1.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_617_1_4.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_5.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_0.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_617_1_6.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_617_1_0.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_7.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_2.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_617_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_8.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_617_1_2.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec18004_617_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_9.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_4.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_617_1_10.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_617_1_2.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec18004_617_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_11.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec18004_617_1_4.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_12.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_2.{ec_u} C) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_7.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_617_1_13 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000121000810001487) (instOfNatNat (nat_lit 1000121000810001487)))

@[reducible, expose] noncomputable def ec18004_617_1_14 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))

@[reducible, expose] noncomputable def ec18004_617_1_15.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_617_1_2.{ec_u} C)) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_8.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_617_1_16 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))

@[reducible, expose] noncomputable def ec18004_617_1_17 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))

@[reducible, expose] noncomputable def ec18004_617_1_18.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_2.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_2.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_617_1_2.{ec_u} C) A

@[reducible, expose] noncomputable def ec18004_617_1_19.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_617_1_2.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_10.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_617_1_20 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))

@[reducible, expose] noncomputable def ec18004_617_1_21 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))

@[reducible, expose] noncomputable def ec18004_617_1_22.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec18004_617_1_2.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_617_1_10.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_23.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_5.{ec_u} C A (ec18004_617_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_24.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_1.{ec_u} C A (ec18004_617_1_3.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_25.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_2.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_617_1_7.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_26.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_1.{ec_u} C A (ec18004_617_1_9.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_27.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_617_1_6.{ec_u} C (ec18004_617_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_28.{ec_u} :
    (C : Type ec_u) → (A A_1 : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A_1 c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A_1 :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_617_1_23.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_29.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A_1 : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A_1 (ec18004_617_1_23.{ec_u} C A)) A_1 :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec18004_617_1_23.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_30.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A_1 B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A_1 B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_617_1_23.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_31.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A_1 : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A_1 (ec18004_617_1_23.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_23.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec18004_617_1_23.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_32.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_617_1_23.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_23.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_31.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_617_1_33.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec18004_617_1_4.{ec_u} C (ec18004_617_1_11.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_34.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_30.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_617_1_35.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_617_1_23.{ec_u} C A)) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_29.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_617_1_36.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_28.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_617_1_37.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec18004_617_1_23.{ec_u} C A)) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_617_1_38.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_23.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_617_1_39.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_34.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_617_1_40.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_5.{ec_u} C A (ec18004_617_1_23.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_41.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec18004_617_1_27.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_27.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec18004_617_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_42.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_6.{ec_u} C (ec18004_617_1_23.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_43.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_617_1_6.{ec_u} C (ec18004_617_1_27.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_44.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_40.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_617_1_45.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_617_1_46.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A_1 B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A_1 B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) A_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_617_1_42.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_47.{ec_u} :
    (C : Type ec_u) → (A A_1 : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A_1 c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) A_1 :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_617_1_42.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_48.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A (ec18004_617_1_3.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) (ec18004_617_1_3.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_34.{ec_u} C A (ec18004_617_1_3.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_49.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_617_1_40.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_40.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_617_1_50.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A_1 : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_617_1_42.{ec_u} C A) A_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) A_1 :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_617_1_42.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_51.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_617_1_52.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_43.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_617_1_43.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_53.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_5.{ec_u} C A (ec18004_617_1_40.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_54.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_617_1_43.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_55.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_617_1_40.{ec_u} C A)) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A A

@[reducible, expose] noncomputable def ec18004_617_1_56.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_617_1_43.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_57.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_45.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_617_1_58.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) Nat.instOne)

@[reducible, expose] noncomputable def ec18004_617_1_59.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_46.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_617_1_60.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_617_1_24.{ec_u} C A) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) (ec18004_617_1_24.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_28.{ec_u} C A (ec18004_617_1_24.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_61.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_54.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_617_1_62.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_46.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_63.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A (ec18004_617_1_15.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_64.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_43.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_52.{ec_u} C A

@[reducible, expose] noncomputable def ec18004_617_1_65.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_61.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_617_1_66.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec18004_617_1_54.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_67.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_68.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec18004_617_1_23.{ec_u} C A)) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_37.{ec_u} C A A (ec18004_617_1_15.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_69.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_617_1_70.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A (ec18004_617_1_3.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) (ec18004_617_1_3.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_45.{ec_u} C A (ec18004_617_1_3.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_71.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_53.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_617_1_72.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) B :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A

@[reducible, expose] noncomputable def ec18004_617_1_73.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_617_1_66.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_74.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_72.{ec_u} C A A

@[reducible, expose] noncomputable def ec18004_617_1_75.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_617_1_24.{ec_u} C A) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) (ec18004_617_1_24.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_617_1_40.{ec_u} C A) (ec18004_617_1_24.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_76.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A (ec18004_617_1_3.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (ec18004_617_1_3.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_61.{ec_u} C A (ec18004_617_1_3.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_77.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) Nat.instMulZeroClass))

@[reducible, expose] noncomputable def ec18004_617_1_78.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A (ec18004_617_1_3.{ec_u} C A)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) (ec18004_617_1_3.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_72.{ec_u} C A (ec18004_617_1_3.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_79.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_617_1_24.{ec_u} C A) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (ec18004_617_1_24.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_56.{ec_u} C (ec18004_617_1_24.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_80.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec18004_617_1_11.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (ec18004_617_1_11.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec18004_617_1_66.{ec_u} C (ec18004_617_1_11.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_81.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_51.{ec_u} C A (ec18004_617_1_35.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_82.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_617_1_24.{ec_u} C A) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) (ec18004_617_1_24.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec18004_617_1_53.{ec_u} C A) (ec18004_617_1_24.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_83.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec18004_617_1_33.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (ec18004_617_1_33.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_617_1_56.{ec_u} C (ec18004_617_1_33.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_84.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_50.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec18004_617_1_29.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_617_1_85.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_617_1_67.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec18004_617_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_617_1_86.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))

@[reducible, expose] noncomputable def ec18004_617_1_87.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_51.{ec_u} C A (ec18004_617_1_68.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_88.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_69.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A)

@[reducible, expose] noncomputable def ec18004_617_1_89.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec18004_617_1_50.{ec_u} C A A (@ec18004_617_1_37.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec18004_617_1_15.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_90.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Nat → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) (n : Nat) ↦ @Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddMonoidWithOne.toNatCast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) n

@[reducible, expose] noncomputable def ec18004_617_1_91.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instAddNat) a b

@[reducible, expose] noncomputable def ec18004_617_1_92.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec18004_617_1_67.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec18004_617_1_27.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec18004_617_1_8.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)))

@[reducible, expose] noncomputable def ec18004_617_1_93.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddMonoidWithOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))))

@[reducible, expose] noncomputable def ec18004_617_1_94.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_2.{ec_u} C) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_12.{ec_u} C A ec18004_617_1_21 (ec18004_617_1_86.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_95.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_69.{ec_u} C A (ec18004_617_1_55.{ec_u} C A (ec18004_617_1_35.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_96.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_36.{ec_u} C A ec18004_617_1_21 (ec18004_617_1_86.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_97.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c))))) a b

@[reducible, expose] noncomputable def ec18004_617_1_98.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c → Nat → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (k : Nat) ↦ @HPow.hPow.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instHPow.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) Nat (@NPow.toPow.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Monoid.toNPow.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) a k

@[reducible, expose] noncomputable def ec18004_617_1_99.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c))))) a b

@[reducible, expose] noncomputable def ec18004_617_1_100.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec18004_617_1_69.{ec_u} C A (ec18004_617_1_55.{ec_u} C A (ec18004_617_1_68.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_101.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_2.{ec_u} C) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_12.{ec_u} C A ec18004_617_1_20 (ec18004_617_1_93.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_102.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_36.{ec_u} C A ec18004_617_1_20 (ec18004_617_1_93.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_103.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_2.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_2.{ec_u} C) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec18004_617_1_2.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) A (ec18004_617_1_7.{ec_u} C (ec18004_617_1_9.{ec_u} C A) ec18004_617_1_16 (ec18004_617_1_90.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_104.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @ec18004_617_1_66.{ec_u} C A (ec18004_617_1_56.{ec_u} C (ec18004_617_1_9.{ec_u} C A) ec18004_617_1_16 (ec18004_617_1_90.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_105.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) (ec18004_617_1_3.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_48.{ec_u} C A (ec18004_617_1_60.{ec_u} C A ec18004_617_1_14 (ec18004_617_1_99.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_106.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) (ec18004_617_1_3.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_48.{ec_u} C A (ec18004_617_1_60.{ec_u} C A ec18004_617_1_17 (ec18004_617_1_97.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_107.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) (ec18004_617_1_3.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_70.{ec_u} C A (ec18004_617_1_75.{ec_u} C A ec18004_617_1_14 (ec18004_617_1_99.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_108.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_40.{ec_u} C A) (ec18004_617_1_3.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_70.{ec_u} C A (ec18004_617_1_75.{ec_u} C A ec18004_617_1_17 (ec18004_617_1_97.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_109.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) (ec18004_617_1_3.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_78.{ec_u} C A (ec18004_617_1_82.{ec_u} C A ec18004_617_1_17 (ec18004_617_1_97.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_110.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) (ec18004_617_1_3.{ec_u} C A) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_78.{ec_u} C A (ec18004_617_1_82.{ec_u} C A ec18004_617_1_14 (ec18004_617_1_99.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_111.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec18004_617_1_2.{ec_u} C) (ec18004_617_1_18.{ec_u} C A (ec18004_617_1_94.{ec_u} C A ec_h0) (ec18004_617_1_101.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec18004_617_1_2.{ec_u} C))

@[reducible, expose] noncomputable def ec18004_617_1_112.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_104.{ec_u} C A ec_h0 (ec18004_617_1_85.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_113.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_23.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_39.{ec_u} C A (ec18004_617_1_106.{ec_u} C A ec_h0 (ec18004_617_1_63.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_114.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_43.{ec_u} C) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_104.{ec_u} C A ec_h0 (ec18004_617_1_92.{ec_u} C)

@[reducible, expose] noncomputable def ec18004_617_1_115.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_18.{ec_u} C A (ec18004_617_1_103.{ec_u} C A ec_h0 (ec18004_617_1_25.{ec_u} C ec18004_617_1_21 (ec18004_617_1_77.{ec_u} C))) (ec18004_617_1_94.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_116.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_42.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @ec18004_617_1_62.{ec_u} C A A (@ec18004_617_1_59.{ec_u} C A (ec18004_617_1_9.{ec_u} C A) (ec18004_617_1_47.{ec_u} C A (ec18004_617_1_26.{ec_u} C A) ec18004_617_1_13 (ec18004_617_1_98.{ec_u} C A ec_h0)) (ec18004_617_1_89.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_117.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_18.{ec_u} C A (ec18004_617_1_103.{ec_u} C A ec_h0 (ec18004_617_1_25.{ec_u} C ec18004_617_1_20 (ec18004_617_1_58.{ec_u} C))) (ec18004_617_1_101.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_118.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_74.{ec_u} C A (ec18004_617_1_110.{ec_u} C A ec_h0 (ec18004_617_1_100.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_119.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_74.{ec_u} C A (ec18004_617_1_109.{ec_u} C A ec_h0 (ec18004_617_1_100.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_120.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_38.{ec_u} C A (ec18004_617_1_39.{ec_u} C A (ec18004_617_1_105.{ec_u} C A ec_h0 (ec18004_617_1_63.{ec_u} C A)) (ec18004_617_1_96.{ec_u} C A ec_h0)) (ec18004_617_1_63.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_121.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_38.{ec_u} C A (ec18004_617_1_39.{ec_u} C A (ec18004_617_1_105.{ec_u} C A ec_h0 (ec18004_617_1_96.{ec_u} C A ec_h0)) (ec18004_617_1_63.{ec_u} C A)) (ec18004_617_1_63.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_122.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_74.{ec_u} C A (ec18004_617_1_110.{ec_u} C A ec_h0 (ec18004_617_1_95.{ec_u} C A)) (ec18004_617_1_88.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_123.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_74.{ec_u} C A (ec18004_617_1_109.{ec_u} C A ec_h0 (ec18004_617_1_95.{ec_u} C A)) (ec18004_617_1_88.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_124.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_38.{ec_u} C A (ec18004_617_1_39.{ec_u} C A (ec18004_617_1_106.{ec_u} C A ec_h0 (ec18004_617_1_102.{ec_u} C A ec_h0)) (ec18004_617_1_63.{ec_u} C A)) (ec18004_617_1_63.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_125.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_38.{ec_u} C A (ec18004_617_1_113.{ec_u} C A ec_h0 (ec18004_617_1_102.{ec_u} C A ec_h0)) (ec18004_617_1_63.{ec_u} C A))

@[reducible, expose] noncomputable def ec18004_617_1_126.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_119.{ec_u} C A ec_h0 (ec18004_617_1_88.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_127.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_118.{ec_u} C A ec_h0 (ec18004_617_1_95.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_128.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec18004_617_1_53.{ec_u} C A) A :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_119.{ec_u} C A ec_h0 (ec18004_617_1_95.{ec_u} C A)

@[reducible, expose] noncomputable def ec18004_617_1_129.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_38.{ec_u} C A (ec18004_617_1_113.{ec_u} C A ec_h0 (ec18004_617_1_96.{ec_u} C A ec_h0)) (ec18004_617_1_96.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_130.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_38.{ec_u} C A (ec18004_617_1_39.{ec_u} C A (ec18004_617_1_106.{ec_u} C A ec_h0 (ec18004_617_1_96.{ec_u} C A ec_h0)) (ec18004_617_1_63.{ec_u} C A)) (ec18004_617_1_96.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_131.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_38.{ec_u} C A (@ec18004_617_1_30.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) A (@ec18004_617_1_34.{ec_u} C A (ec18004_617_1_9.{ec_u} C A) (ec18004_617_1_28.{ec_u} C A (ec18004_617_1_26.{ec_u} C A) ec18004_617_1_13 (ec18004_617_1_98.{ec_u} C A ec_h0)) (ec18004_617_1_63.{ec_u} C A)) (ec18004_617_1_28.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) ec18004_617_1_21 (ec18004_617_1_77.{ec_u} C))) (ec18004_617_1_102.{ec_u} C A ec_h0))

@[reducible, expose] noncomputable def ec18004_617_1_132.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_32.{ec_u} C A (ec18004_617_1_44.{ec_u} C A (ec18004_617_1_57.{ec_u} C A (ec18004_617_1_107.{ec_u} C A ec_h0 (ec18004_617_1_87.{ec_u} C A)) (ec18004_617_1_81.{ec_u} C A)) (ec18004_617_1_57.{ec_u} C A (ec18004_617_1_107.{ec_u} C A ec_h0 (ec18004_617_1_81.{ec_u} C A)) (ec18004_617_1_87.{ec_u} C A))))

@[reducible, expose] noncomputable def ec18004_617_1_133.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_32.{ec_u} C A (ec18004_617_1_44.{ec_u} C A (ec18004_617_1_57.{ec_u} C A (ec18004_617_1_108.{ec_u} C A ec_h0 (ec18004_617_1_87.{ec_u} C A)) (ec18004_617_1_81.{ec_u} C A)) (ec18004_617_1_57.{ec_u} C A (ec18004_617_1_108.{ec_u} C A ec_h0 (ec18004_617_1_81.{ec_u} C A)) (ec18004_617_1_87.{ec_u} C A))))

@[reducible, expose] noncomputable def ec18004_617_1_134.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_22.{ec_u} C (ec18004_617_1_41.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec18004_617_1_43.{ec_u} C) (ec18004_617_1_64.{ec_u} C A (ec18004_617_1_114.{ec_u} C A ec_h0) (ec18004_617_1_112.{ec_u} C A ec_h0)) (@ec18004_617_1_52.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec18004_617_1_92.{ec_u} C) (ec18004_617_1_85.{ec_u} C))))

@[reducible, expose] noncomputable def ec18004_617_1_135.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_22.{ec_u} C (ec18004_617_1_41.{ec_u} C (ec18004_617_1_64.{ec_u} C A (ec18004_617_1_104.{ec_u} C A ec_h0 (ec18004_617_1_73.{ec_u} C (ec18004_617_1_80.{ec_u} C (ec18004_617_1_83.{ec_u} C ec18004_617_1_14 (ec18004_617_1_91.{ec_u} C)) (ec18004_617_1_92.{ec_u} C)) (ec18004_617_1_85.{ec_u} C))) (ec18004_617_1_65.{ec_u} C A (ec18004_617_1_76.{ec_u} C A (ec18004_617_1_79.{ec_u} C A ec18004_617_1_14 (ec18004_617_1_99.{ec_u} C A ec_h0)) (ec18004_617_1_114.{ec_u} C A ec_h0)) (ec18004_617_1_112.{ec_u} C A ec_h0))))

@[reducible, expose] noncomputable def ec18004_617_1_136.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_22.{ec_u} C (ec18004_617_1_41.{ec_u} C (ec18004_617_1_64.{ec_u} C A (ec18004_617_1_104.{ec_u} C A ec_h0 (ec18004_617_1_73.{ec_u} C (ec18004_617_1_80.{ec_u} C (ec18004_617_1_83.{ec_u} C ec18004_617_1_17 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instMulNat) a b) (ec18004_617_1_92.{ec_u} C)) (ec18004_617_1_85.{ec_u} C))) (ec18004_617_1_65.{ec_u} C A (ec18004_617_1_76.{ec_u} C A (ec18004_617_1_79.{ec_u} C A ec18004_617_1_17 (ec18004_617_1_97.{ec_u} C A ec_h0)) (ec18004_617_1_114.{ec_u} C A ec_h0)) (ec18004_617_1_112.{ec_u} C A ec_h0))))

@[reducible, expose] noncomputable def ec18004_617_1_137.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (@ec18004_617_1_31.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec18004_617_1_42.{ec_u} C A) A (ec18004_617_1_116.{ec_u} C A ec_h0 (@ec18004_617_1_62.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec18004_617_1_62.{ec_u} C A (ec18004_617_1_11.{ec_u} C) (ec18004_617_1_47.{ec_u} C A (ec18004_617_1_33.{ec_u} C) ec18004_617_1_14 (ec18004_617_1_91.{ec_u} C)) (ec18004_617_1_84.{ec_u} C A)) (ec18004_617_1_47.{ec_u} C A (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) ec18004_617_1_20 (ec18004_617_1_58.{ec_u} C)))) (@ec18004_617_1_59.{ec_u} C A A (@ec18004_617_1_59.{ec_u} C A (ec18004_617_1_3.{ec_u} C A) (ec18004_617_1_47.{ec_u} C A (ec18004_617_1_24.{ec_u} C A) ec18004_617_1_17 (ec18004_617_1_97.{ec_u} C A ec_h0)) (ec18004_617_1_116.{ec_u} C A ec_h0 (ec18004_617_1_84.{ec_u} C A))) (ec18004_617_1_89.{ec_u} C A))))

@[reducible, expose] noncomputable def ec18004_617_1_138.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_32.{ec_u} C A (ec18004_617_1_49.{ec_u} C A (ec18004_617_1_71.{ec_u} C A (ec18004_617_1_74.{ec_u} C A (ec18004_617_1_109.{ec_u} C A ec_h0 (ec18004_617_1_128.{ec_u} C A ec_h0)) (ec18004_617_1_88.{ec_u} C A)) (ec18004_617_1_119.{ec_u} C A ec_h0 (ec18004_617_1_123.{ec_u} C A ec_h0)))))

@[reducible, expose] noncomputable def ec18004_617_1_139.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_32.{ec_u} C A (ec18004_617_1_49.{ec_u} C A (ec18004_617_1_71.{ec_u} C A (ec18004_617_1_74.{ec_u} C A (ec18004_617_1_110.{ec_u} C A ec_h0 (ec18004_617_1_127.{ec_u} C A ec_h0)) (ec18004_617_1_88.{ec_u} C A)) (ec18004_617_1_118.{ec_u} C A ec_h0 (ec18004_617_1_122.{ec_u} C A ec_h0)))))

@[reducible, expose] noncomputable def ec18004_617_1_140.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_32.{ec_u} C A (ec18004_617_1_49.{ec_u} C A (ec18004_617_1_71.{ec_u} C A (ec18004_617_1_74.{ec_u} C A (ec18004_617_1_109.{ec_u} C A ec_h0 (ec18004_617_1_127.{ec_u} C A ec_h0)) (ec18004_617_1_88.{ec_u} C A)) (ec18004_617_1_74.{ec_u} C A (ec18004_617_1_110.{ec_u} C A ec_h0 (ec18004_617_1_126.{ec_u} C A ec_h0)) (ec18004_617_1_123.{ec_u} C A ec_h0)))))

@[reducible, expose] noncomputable def ec18004_617_1_141.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec18004_617_1_2.{ec_u} C) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ ec18004_617_1_19.{ec_u} C A (ec18004_617_1_32.{ec_u} C A (ec18004_617_1_49.{ec_u} C A (ec18004_617_1_71.{ec_u} C A (ec18004_617_1_119.{ec_u} C A ec_h0 (ec18004_617_1_122.{ec_u} C A ec_h0)) (ec18004_617_1_74.{ec_u} C A (ec18004_617_1_110.{ec_u} C A ec_h0 (ec18004_617_1_128.{ec_u} C A ec_h0)) (ec18004_617_1_126.{ec_u} C A ec_h0)))))

@[reducible, expose] noncomputable def ec18004_617_1_142.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_139.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_132.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_120.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_139.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_132.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_120.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))))))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_139.{ec_u} C A ec_h0) M) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_132.{ec_u} C A ec_h0) M) (ticket_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_120.{ec_u} C A ec_h0) M) (ticket_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0) M) (ticket_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0) M) (ticket_5 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0) M) (ticket_6 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0) M) (ticket_7 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0) M) (ticket_8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0) M) (ticket_9 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0) M) (ticket_10 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0) M) (ticket_11 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0) M) (ticket_12 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0) M) (ticket_13 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0) M) (ticket_14 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0) M) (ticket_15 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0) M) (ticket_16 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0) M) (ticket_17 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0) M) (ticket_18 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0) M) (ticket_19 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0) M) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.mk.{ec_u} C M A ec_h0 ticket ticket_1 ticket_2 ticket_3 ticket_4 ticket_5 ticket_6 ticket_7 ticket_8 ticket_9 ticket_10 ticket_11 ticket_12 ticket_13 ticket_14 ticket_15 ticket_16 ticket_17 ticket_18 ticket_19

@[reducible, expose] noncomputable def ec18004_617_1_143.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_132.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_120.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_139.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_132.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_120.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_139.{ec_u} C A ec_h0) fun (c : C) ↦ @add_assoc.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddMonoid.toAddSemigroup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddMonoidWithOne.toAddMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))))) (ec18004_617_1_142.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_144.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_120.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_132.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_120.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_132.{ec_u} C A ec_h0) fun (c : C) ↦ @add_comm.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommSemigroup.toAddCommMagma.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoid.toAddCommSemigroup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) (ec18004_617_1_143.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_145.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_120.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_120.{ec_u} C A ec_h0) fun (c : C) ↦ @add_zero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddMonoidWithOne.toAddMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))))) (ec18004_617_1_144.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_146.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_121.{ec_u} C A ec_h0) fun (c : C) ↦ @zero_add.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddMonoidWithOne.toAddMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))))) (ec18004_617_1_145.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_147.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_138.{ec_u} C A ec_h0) fun (c : C) ↦ @mul_assoc.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@SemigroupWithZero.toSemigroup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonUnitalSemiring.toSemigroupWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonUnitalCommSemiring.toNonUnitalSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toNonUnitalCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) (ec18004_617_1_146.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_148.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_133.{ec_u} C A ec_h0) fun (c : C) ↦ @mul_comm.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonUnitalNonAssocCommSemiring.toCommMagma.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonUnitalCommSemiring.toNonUnitalNonAssocCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toNonUnitalCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c))))) (ec18004_617_1_147.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_149.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_125.{ec_u} C A ec_h0) fun (c : C) ↦ @mul_one.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@MulZeroOneClass.toMulOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroOneClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c))))) (ec18004_617_1_148.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_150.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_124.{ec_u} C A ec_h0) fun (c : C) ↦ @one_mul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@MulZeroOneClass.toMulOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroOneClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c))))) (ec18004_617_1_149.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_151.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_129.{ec_u} C A ec_h0) fun (c : C) ↦ @MulZeroClass.mul_zero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))) (ec18004_617_1_150.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_152.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_130.{ec_u} C A ec_h0) fun (c : C) ↦ @MulZeroClass.zero_mul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))) (ec18004_617_1_151.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_153.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Distrib.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c))

@[reducible, expose] noncomputable def ec18004_617_1_154.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_141.{ec_u} C A ec_h0) fun (c : C) ↦ @mul_add.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_617_1_153.{ec_u} C A ec_h0 c)) (@Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_617_1_153.{ec_u} C A ec_h0 c)) (@Distrib.leftDistribClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_617_1_153.{ec_u} C A ec_h0 c))) (ec18004_617_1_152.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_155.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Distrib.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c))

@[reducible, expose] noncomputable def ec18004_617_1_156.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_140.{ec_u} C A ec_h0) fun (c : C) ↦ @add_mul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_617_1_155.{ec_u} C A ec_h0 c)) (@Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_617_1_155.{ec_u} C A ec_h0 c)) (@Distrib.rightDistribClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_617_1_155.{ec_u} C A ec_h0 c))) (ec18004_617_1_154.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_157.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_131.{ec_u} C A ec_h0) fun (c : C) ↦ @pow_zero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))) (ec18004_617_1_156.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_158.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_137.{ec_u} C A ec_h0) fun (c : C) ↦ @pow_succ.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))) (ec18004_617_1_157.{ec_u} C A ec_h0)

@[reducible, expose] noncomputable def ec18004_617_1_159.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)

@[reducible, expose] noncomputable def ec18004_617_1_160.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (c : C) → AddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (c : C) ↦ @AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_617_1_159.{ec_u} C A ec_h0 c)))

@[reducible, expose] noncomputable def ec18004_617_1_161.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → (∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))) :=
  fun (C : Type ec_u) (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) (ec_h1 : ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec_h0 c)))))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_134.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_115.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_117.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_135.{ec_u} C A ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec18004_617_1_136.{ec_u} C A ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M A ec_h0))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec18004_617_1_111.{ec_u} C A ec_h0) fun (c : C) ↦ @zero_ne_one.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_617_1_159.{ec_u} C A ec_h0 c))) (@AddMonoidWithOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_617_1_160.{ec_u} C A ec_h0 c)) (@NeZero.charZero_one.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) (ec18004_617_1_160.{ec_u} C A ec_h0 c) (ec_h1 c))) (ec18004_617_1_158.{ec_u} C A ec_h0)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_MvPolynomial_Coefficient
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

-- `MvPolynomial.coeff` (exponent before the polynomial) is now in Mathlib.

theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q :=
  coeff_add m p q

@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 :=
  coeff_zero m


theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m

@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a

theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m

theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p

theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p

theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]

theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m

theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m

theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a

theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p

theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p

end MvPolynomial
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PolynomialEncoding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coverage and correctness of polynomial codes

Every number field admits a coded presentation using a primitive element.
For any such presentation, taking a root of the defining polynomial is
precisely choosing a structural map; the multivariate codes cover all
polynomials; and computing on codes agrees with the usual evaluation.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

namespace Coeff

open IntermediateField Polynomial

theorem eval_cons (r : RatCode) (q : Coeff) (β : F) :
    Coeff.eval (r :: q) β = r.1 / (r.2 : F) + β * q.eval β := rfl

end Coeff

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Quotation
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quoting standard data

Represent a standard input in the model by a numeral and one fixed decoding
symbol, uniformly over the possible inputs.
-/

section

open Encodable

namespace OAI.NumberTheory.EffectiveVojta

universe u

section

/-- A tag for a type used as a code type. -/
class Named (α : Type) where
  tag : Tag

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
@[reducible] instance : Named ℤ := ⟨(OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000114000767001418) (instOfNatNat (nat_lit 1000114000767001418))))⟩

variable {C : Type u}

/-- Sort associated to an external code type. -/
abbrev Fam.quote (α : Type) [Nonempty α] [Named α] : Fam C :=
  ⟨Named.tag α, fun _ => α, fun _ => inferInstance⟩

end

namespace ManySortedModel

/-- Decode with an arbitrary default. -/
@[expose] noncomputable def decodeD (α : Type) [Primcodable α] [Nonempty α] (n : ℕ) : α :=
  (decode n).getD (Classical.choice inferInstance)

variable {C : Type u} {α : Type} [Primcodable α] [Nonempty α]

@[simp] theorem decodeD_encode (x : α) :
    decodeD α (encode x) = x := by simp [decodeD]

variable [Named α]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Interpret standard data by decoding its numeral in the many-sorted model. -/
noncomputable def quote (M : ManySortedModel C) (x : α) : M.ty (.quote α) :=
  M.fn ((OAI.NumberTheory.EffectiveVojta.Fam.nat ⟶ₛ OAI.NumberTheory.EffectiveVojta.Fam.quote α)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 148945656626621017657399521) (instOfNatNat (nat_lit 148945656626621017657399521))))) (fun _ => decodeD α) (M.raw (encode x))

attribute [irreducible] quote

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

/-- Weight of a monomial at a nonnegative polyradius. -/
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity

@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]

@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]

lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)

lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

end Radius

/-- Triangle inequality for any subadditive function. -/
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

namespace L1Aux

-- Construct additive seminorm first; multiplicativity bound by expanding both factors.
def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)

lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]

lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul_monomial, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)

end L1Aux

/-- Weighted ℓ¹ seminorm on polynomials. -/
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r

lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl

lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]

lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]

lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)

lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p

@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..

@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]

@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..

@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]

end Weighted

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

scoped instance instSeminormedCommRingMvPolynomial_solutions [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))

end OAI.NumberTheory.Transcendence.MvPolynomialNorm

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl

lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p

lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp

lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p

@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]

@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a

@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one

end MvPolynomial

namespace MvPolynomial

/-! ## Norm bounds for evaluation. -/

variable {σ τ R S : Type*}

section Weighted

variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}

/-- Evaluation is bounded by the ℓ¹ seminorm at any polyradius bounding images of variables.
Does not require the given seminorms to be normalized. -/
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)

lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)

lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)

end Weighted

variable [SeminormedCommRing R] [SeminormedCommRing S]

variable {B : ℝ}

lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p

lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p

lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_MvPolynomial_Support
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

/-- Add one variable at a time. -/
@[elab_as_elim]
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h

lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf

lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))

lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree

end MvPolynomial
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Fields_Core
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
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

section

variable {I J : Type*} {a : I → E} {b : J → E}

variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')

theorem ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j

theorem ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]

theorem isAlgebraic_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x := by
  have h := ai_ringHom_iff (a := fun _ : Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (), algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h

theorem ai_map_iff (f : E →ₐ[F] E') :
    AlgebraicIndependent (K.map f) (f ∘ a) ↔ AlgebraicIndependent K a :=
  ai_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv (fun _ => rfl)

theorem _root_.AlgebraicIndependent.mono_base (h : AlgebraicIndependent L a) (hKL : K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (inclusion hKL).toRingHom (fun _ => rfl) h

end

/-! ## Algebraic closure -/

/-- Relative algebraic closure in the ambient field. -/
def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F

theorem mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff

theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩

instance instIsAlgClosedSubtypeMemAcl (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K

theorem acl_bot : (⊥ : IntermediateField F E).acl = algebraicClosure F E := by
  ext x
  rw [mem_acl, mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)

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

theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩

/-! ## Changing generators -/

end IntermediateField
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_Determinant
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The determinant in a many-sorted model: row operations

Transfer some laws for the determinant, which will suffice to identify it externally.
A vector is an internal function on internal naturals; the determinant is a function
of the size and an array of such vectors.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u}

abbrev vec : Fam C := .nat ⟶ₛ .rat

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_SchemeFrobenius
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute Frobenius of a scheme of characteristic p

Base map definitionally the identity; on sections and stalks is p-th power.
Hypothesis is that p is zero as a global section, works too on empty schemes.
Also packaged on `SchFT (ZMod p)`.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

namespace Scheme

/-- Ring power map using vanishing rather than CharP. -/
def powMapChar (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] (h : (p : R) = 0)
    (n : ℕ) : R →+* R where
  toFun x := x ^ p ^ n
  map_one' := one_pow _
  map_mul' x y := mul_pow _ _ _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
  map_add' x y := by
    nontriviality R
    have := (CharP.charP_iff_prime_eq_zero (R := R) Fact.out).mpr h
    exact add_pow_char_pow _ _ _ _

theorem powMapChar_apply {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime]
    (h : (p : R) = 0) (n : ℕ) (r : R) : powMapChar R p h n r = r ^ p ^ n := rfl

variable (X : Scheme.{u})

theorem natCast_zero_app {p : ℕ} (h : (p : Γ(X, ⊤)) = 0) (U : X.Opens) :
    (p : Γ(X, U)) = 0 := by
  rw [← map_natCast (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom, h, map_zero]

variable (p : ℕ) [Fact p.Prime] (h : (p : Γ(X, ⊤)) = 0) (n : ℕ)

def iterateFrobeniusPsh (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    X.toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := 𝟙 _
  c := {
    app U := CommRingCat.ofHom (powMapChar _ p (X.natCast_zero_app h U.unop) n)
    naturality U V i := by
      ext s
      exact (map_pow (X.presheaf.map i).hom s (p ^ n)).symm
  }

lemma iterateFrobeniusPsh_stalkMap (x : X) (a : X.presheaf.stalk x) :
    (X.iterateFrobeniusPsh p h n).stalkMap x a = (a ^ p ^ n : X.presheaf.stalk x) := by
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  exact (PresheafedSpace.stalkMap_germ_apply (X.iterateFrobeniusPsh p h n) U x hU s).trans
    (map_pow (X.presheaf.germ U x hU).hom s _)

/-- Absolute Frobenius, `n` times iterated. -/
def iterateFrobenius (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) : X ⟶ X :=
  ⟨⟨X.iterateFrobeniusPsh p h n, by
    intro x
    constructor
    intro a ha
    rw [show ((X.iterateFrobeniusPsh p h n).stalkMap x).hom a = _
      from X.iterateFrobeniusPsh_stalkMap p h n x a] at ha
    exact (isUnit_pow_iff (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)).mp ha⟩⟩

@[simp] lemma iterateFrobenius_apply (x : X) :
    X.iterateFrobenius p h n x = x := rfl

lemma iterateFrobenius_stalkMap (x : X) (a : X.presheaf.stalk x) :
    (X.iterateFrobenius p h n).stalkMap x a = (a ^ p ^ n : X.presheaf.stalk x) :=
  X.iterateFrobeniusPsh_stalkMap p h n x a

@[simp] lemma iterateFrobenius_zero : X.iterateFrobenius p h 0 = 𝟙 X := by
  refine Hom.ext rfl fun U => ?_
  erw [eqToHom_refl, op_id, X.presheaf.map_id, Category.comp_id]
  ext s
  change s ^ p ^ 0 = s
  rw [pow_zero, pow_one]

@[reassoc] lemma iterateFrobenius_naturality
    {X Y : Scheme.{u}} (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ)
    (f : X ⟶ Y) :
    f ≫ Y.iterateFrobenius p hY n = X.iterateFrobenius p hX n ≫ f := by
  refine Hom.ext rfl fun U => ?_
  erw [eqToHom_refl, op_id, X.presheaf.map_id, Category.comp_id]
  ext s
  exact map_pow (f.app U).hom s _

variable {R : Type u} [CommRing R]

/-- Absolute Frobenius of a scheme of characteristic p. -/
def frobenius (h : (p : Γ(X, ⊤)) = 0) : X ⟶ X :=
  X.iterateFrobenius p h 1

@[simp] lemma frobenius_apply (x : X) : X.frobenius p h x = x := rfl

lemma frobenius_stalkMap (x : X) (a : X.presheaf.stalk x) :
    (X.frobenius p h).stalkMap x a = (a ^ p : X.presheaf.stalk x) := by
  have := iterateFrobenius_stalkMap X p h 1 x a
  rw [pow_one] at this
  exact this

@[reassoc] lemma frobenius_naturality
    {X Y : Scheme.{u}} (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (f : X ⟶ Y) :
    f ≫ Y.frobenius p hY = X.frobenius p hX ≫ f :=
  iterateFrobenius_naturality p hX hY 1 f

end Scheme

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_Scheme
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log schemes and Frobenius

Geometric ingredients for crystalline operations:

* The coordinate hypothesis `LogSch.Hom.HasCoord`, its stability under strict base
  change, and recognition of local models via ordinary smooth coordinates. Includes
  affine charts, étaleness of separable extensions of fields and of usual étale maps.
* Absolute log Frobenius, also for family diagrams, and a relative version.
* `IsReduction`: strict closed reduction cut out by an ideal from an affine chart.
  We give descriptions via base change, stalk equations, topology, and lifting.
* `Crys.Base`: the affine log PD bases used for operations. Morphisms must respect
  the chart but strictness isn't required.

-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

universe w u v

open Scheme.IdealSheafData

lemma CategoryTheory.IsPullback.closed_ker {X Y Z W : Scheme.{u}}
    {f : X ⟶ Z} {i : Y ⟶ Z} {j : W ⟶ X} {g : W ⟶ Y}
    (sq : IsPullback j g f i) (hi : IsClosedImmersion i) :
    IsClosedImmersion j ∧ j.ker = i.ker.comap f := by
  rw [← sq.isoPullback_hom_fst]
  exact ⟨inferInstance, (Scheme.Hom.ker_comp_of_isIso ..).trans
    (ker_fst_of_isClosedImmersion i f)⟩
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Fields_Disjoint
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

open Set Module Cardinal

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {K L A B C : IntermediateField F E} {ι : Type*} {a : ι → E}

open MvPolynomial in
theorem ai_iff_li_monomials :
    AlgebraicIndependent F a ↔
      LinearIndependent F (fun m : ι →₀ ℕ => m.prod fun i n => a i ^ n) := by
  let f := (aeval a).toLinearMap (R := F)
  let b := basisMonomials ι F
  have he : f ∘ b = (fun m => m.prod fun i n => a i ^ n) := by
    ext m
    simp [b, f, coe_basisMonomials, aeval_monomial]
  rw [← he]
  refine ⟨fun h => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h), fun h => ?_⟩
  have := Submodule.range_ker_disjoint h
  rw [b.span_eq, disjoint_iff, top_inf_eq] at this
  exact (LinearMap.ker_eq_bot.mp this)

/-! ## Differential criterion -/

/-! ## Relative disjointness -/

end IntermediateField

/-! ## Persistence of polynomial relations -/
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse limits for spreading

A `Tower I` is a diagram of schemes indexed by a preorder, typically with top (apex).
For applications `I` has directed nonempty stages (all indices other than top),
and we take a good tower: qcqs, affine transition maps, apex limiting.
`stages I` is the filter on `I` for "eventually" (tails, *including* apex).
For example take `I = WithTop ℕ`, or one of its tails.

A morphism property `Spreads` if for a cartesian family of fp maps, holding at
the apex implies holding eventually.
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

section Stages
variable (I : Type*) [Preorder I] [OrderTop I]

abbrev Stage := { i : I // i ≠ ⊤ }

/-- The non-apex indices are directed and nonempty. -/
class Stages : Prop where
  nonempty : Nonempty (Stage I)
  directed : IsDirectedOrder (Stage I)

attribute [instance] Stages.nonempty Stages.directed

/-- Filter of indices ≥ some stage (tails include apex). -/
def stages : Filter I := ⨅ i, ⨅ _ : i ≠ ⊤, 𝓟 (Set.Ici i)

variable {I} [Stages I]

lemma exists_stage (I : Type*) [Preorder I] [OrderTop I] [Stages I] :
    ∃ i : I, i ≠ ⊤ :=
  let i := Classical.ofNonempty (α := Stage I)
  ⟨i, i.property⟩

lemma exists_stage_ge_ge {i j : I} (hi : i ≠ ⊤) (hj : j ≠ ⊤) :
    ∃ k ≠ ⊤, i ≤ k ∧ j ≤ k :=
  let ⟨k, h⟩ := exists_ge_ge (α := Stage I) ⟨i, hi⟩ ⟨j, hj⟩; ⟨_, k.2, h⟩

lemma hasBasis_stages : (stages I).HasBasis (· ≠ ⊤) Set.Ici := by
  refine hasBasis_biInf_principal (S := {i : I | i ≠ ⊤}) ?_ (exists_stage I)
  intro i hi j hj
  obtain ⟨k, hk, hi', hj'⟩ := exists_stage_ge_ge hi hj
  exact ⟨k, hk, Set.Ici_subset_Ici.mpr hi', Set.Ici_subset_Ici.mpr hj'⟩

lemma eventually_stages {p : I → Prop} :
    (∀ᶠ i in stages I, p i) ↔ ∃ i ≠ ⊤, ∀ j, i ≤ j → p j :=
  hasBasis_stages.eventually_iff

lemma _root_.Filter.Eventually.exists_stage {p : I → Prop} (h : ∀ᶠ i in stages I, p i) :
    ∃ i ≠ ⊤, p i := by
  obtain ⟨i, hi, hj⟩ := eventually_stages.mp h
  exact ⟨i, hi, hj _ le_rfl⟩

end Stages

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_LocalYoneda
attribute [-instance] _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local-point tests

* In SFT over a locally Noetherian scheme, points valued in local rings
  fully faithfully embed into presheaves, if tested naturally against all
  maps (not just local homomorphisms). See `SFT.Hom.ofLocalPt`.

  Idea: spread the operation on a single stalk point to a neighborhood.
  After shrinking so the stalk is schematically dense in the neighborhood,
  agrees on all local points there by separatedness.

* Isomorphisms among qc or lfp maps, and certain other properties, can be tested on local points.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X Y Z S : Scheme.{u}}

/-! ## Separated target and dense maps -/


lemma dense_specMap {A B : CommRingCat.{u}} (f : A ⟶ B) (hf : Function.Injective f) :
    IsSchemeTheoreticallyDominant (Spec.map f) := by
  have h : Function.Injective (Spec.map f).appTop := by
    intro x y e
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).injective
    apply hf
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_naturality,
      CommRingCat.comp_apply, CommRingCat.comp_apply, e]
  constructor
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply]
  exact (RingHom.injective_iff_ker_eq_bot _).mp h


/-! ## Local Yoneda -/

set_option backward.isDefEq.respectTransparency false in
instance flat_fromSpecStalk (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have h := hU.isLocalization_stalk ⟨x, hx⟩
  have : Flat (Spec.map (X.presheaf.germ U x hx)) :=
    Flat.SpecMap_iff.mpr (@IsLocalization.flat _ _ _ _ (X.presheaf.germ U x hx).hom.toAlgebra _ h)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  infer_instance

/-! ## Open immersion test -/

end AlgebraicGeometry

open AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_Normalize
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalizing in an extension field

Over a field of characteristic zero we show normalization of a scheme
locally of finite type in a finitely generated field is finite. It's
normal; hence, in dimension at most one, smooth.

Main results here:
* `Scheme.Hom.finite_fromNormalization`, `normal_normalization`,
  `smooth_fromNormalization_comp` and `essFiniteType_of_residue`.

Along the way:
* `IntermediateField.fg_of_essFiniteType` via effective descent
  (field recovered as a tensor equalizer) and Noetherianity.
* `RingHom.IsIntegral.finite_of_into_field` by Noether normalization.
* `strictMono_of_locallyQuasiFinite`, `dim_le_of_locallyQuasiFinite` and
  `smooth_of_dim_le_one` for normal schemes.
-/

section

open scoped TensorProduct

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

open Algebra.TensorProduct

/-- Intermediate fields of finitely generated extensions are finitely generated. -/
theorem fg_of_essFiniteType [Algebra.EssFiniteType k K] (E : IntermediateField k K) :
    E.FG := by
  let d := includeLeftSubRight k K
  have := Algebra.EssFiniteType.isNoetherianRing K (K ⊗[k] K)
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (isNoetherian_def.mp inferInstance (Ideal.span (d '' E)))
  choose x hx dx using fun i : s => hs i.property
  let F := adjoin k (Set.range x)
  refine fg_def.mpr ⟨_, Set.finite_range x, le_antisymm
    (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hx)) fun y hy => ?_⟩
  let g := mapOfCompatibleSMul F k K K K
  have hc (z) : d z ∈ RingHom.ker g ↔ z ∈ F := by
    simp only [RingHom.mem_ker, d, g, includeLeftSubRight_apply,
      map_sub, mapOfCompatibleSMul_tmul]
    rw [← includeLeftSubRight_apply, Algebra.IsEffective.of_faithfullyFlat F K z]
    change (∃ a : F, a.val = z) ↔ _
    simp
  have hk : Ideal.span (d '' E) ≤ RingHom.ker g := by
    rw [Ideal.span, he, Submodule.span_le]
    intro i hi
    change (⟨i, hi⟩ : s).val ∈ RingHom.ker g
    rw [← dx ⟨i, hi⟩, hc]
    exact subset_adjoin k _ (Set.mem_range_self _)
  exact (hc _).mp (hk (Ideal.subset_span ⟨_, hy, rfl⟩))

lemma finite_algebraicClosure (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra.EssFiniteType k K] :
    Module.Finite k (algebraicClosure k K) := by
  have := essFiniteType_iff.mpr (fg_of_essFiniteType (algebraicClosure k K))
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end IntermediateField

open Function
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_Smooth
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

section Reduced

open Polynomial TensorProduct

theorem natDegree_eq_zero_of_isIntegral [IsReduced R] {p : R[X]} (h : IsIntegral R p) :
    p.natDegree = 0 := by
  obtain ⟨q, hq, he⟩ := h
  have he' : q.comp p = 0 := he
  by_contra hp
  have h := coeff_comp_degree_mul_degree (p := q) hp
  rw [he', coeff_zero, hq.leadingCoeff, one_mul] at h
  have := IsNilpotent.eq_zero (x := p.leadingCoeff) ⟨_, h.symm⟩
  simp at this
  exact hp (by simp [this])

variable (R S) [Algebra R S]

/-- A smooth algebra over a reduced base is reduced.

If x is nilpotent, x⊗X is integral, hence belongs to the base-changed
integral closure. For a reduced ring every integral polynomial is constant.
So x=0 by taking the coefficient of X. -/
theorem isReduced_of_smooth [Algebra.Smooth R S] [IsReduced R] : IsReduced S where
  eq_zero x := by
    rintro ⟨n, hx⟩
    have h : IsIntegral S (x ⊗ₜ[R] (X : R[X])) :=
      ⟨X ^ n, monic_X_pow _, by simp [Algebra.TensorProduct.tmul_pow, hx]⟩
    obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := R)).2 ⟨_, h⟩
    let f := (TensorProduct.rid R S).toLinearMap.comp ((lcoeff R 1).lTensor S)
    have hall (z : S ⊗[R] integralClosure R R[X]) :
        f (toIntegralClosure R S R[X] z) = 0 := by
      induction z using OAI.tensorInductionOn with
      | add _ _ h₁ h₂ => simp [h₁, h₂]
      | tmul a p =>
        have hp : (p : R[X]).coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by
          rw [natDegree_eq_zero_of_isIntegral p.prop]
          exact Nat.zero_lt_one)
        simp [toIntegralClosure, f, hp]
    specialize hall y
    rw [hy] at hall
    simpa [f] using hall

end Reduced

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Reduced
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth over reduced implies reduced -/

section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

lemma Smooth.isReduced (f : X ⟶ Y) [Smooth f] [IsReduced Y] : IsReduced X := by
  refine @isReduced_of_isReduced_stalk X fun x => ?_
  obtain ⟨U,hU,V,hV,hx,e,_⟩ := Smooth.exists_isStandardSmooth f x
  have h : _root_.IsReduced Γ(X,V) := by
    let := (f.appLE U V e).hom.toAlgebra
    have : Algebra.Smooth Γ(Y,U) Γ(X,V) :=
      RingHom.smooth_algebraMap.mp (Smooth.smooth_appLE f hU hV e)
    exact OAI.NumberTheory.Transcendence.isReduced_of_smooth Γ(Y,U) Γ(X,V)
  exact @isReduced_localizationPreserves _ _ _ _ _ (_) (hV.isLocalization_stalk ⟨x,hx⟩) h

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_Compound
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

/- Begin excerpt. -/

namespace OAI.NumberTheory.Transcendence.CauchyBinet

open Matrix Polynomial

variable {R m n : Type*} [CommRing R]
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem coeff_det_one_add_X_smul_card (M : Matrix n n R) :
    (Matrix.det (1 + (X : R[X]) • M.map C)).coeff (Fintype.card n) = M.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hsets : (Finset.univ : Finset n).powersetCard (Fintype.card n) =
      {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    exact Finset.card_eq_iff_eq_univ s
  rw [hsets, Finset.sum_singleton]
  let e : (Finset.univ : Finset n) ≃ n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e M

theorem det_one_add_X_mul_comm (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (1 + (X : R[X]) • (A * B).map C) =
      Matrix.det (1 + (X : R[X]) • (B * A).map C) := by
  simpa only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] using
    Matrix.det_one_add_mul_comm ((X : R[X]) • A.map C) (B.map C)

theorem det_mul_eq_sum_principal_minors (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [← coeff_det_one_add_X_smul_card (A * B), det_one_add_X_mul_comm A B,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

end OAI.NumberTheory.Transcendence.CauchyBinet

/- End excerpt. -/

section

open Set (powersetCard)

variable {m n p R S : Type*} {k l : ℕ}

namespace OAI.NumberTheory.Transcendence

/-- Fixed enumeration, as an equivalence with the subtype. -/
def enumSubEquiv (I : powersetCard m k) : Fin k ≃ (I.val : Finset m) :=
  Fintype.equivOfCardEq (by simp)

/-- Fixed enumeration. -/
def enumSub (I : powersetCard m k) : Fin k ↪ m :=
  (enumSubEquiv I).toEmbedding.trans (Function.Embedding.subtype _)

@[simp]
theorem coe_enumSubEquiv (I : powersetCard m k) (i : Fin k) :
    (enumSubEquiv I i : m) = enumSub I i :=
  rfl

@[to_additive]
theorem prod_enumSub {M : Type*} [CommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∏ i, f (enumSub I i) = ∏ x ∈ I.val, f x := by
  exact ((enumSubEquiv I).prod_comp (fun x => f x.val)).trans (Finset.prod_coe_sort _ _)

end OAI.NumberTheory.Transcendence

namespace Matrix

open OAI.NumberTheory.Transcendence

variable [CommRing R]

theorem cauchyBinet [Fintype m] (A : Matrix (Fin k) m R) (B : Matrix m (Fin k) R) :
    (A * B).det = ∑ I : powersetCard m k,
      (A.submatrix id (enumSub I)).det * (B.submatrix (enumSub I) id).det := by
  classical
  rw [CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
  symm
  refine Finset.sum_bij (fun I _ => I.val) (by simp)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro I _
    rw [mul_comm, ← det_mul,
      ← det_submatrix_equiv_self (enumSubEquiv I) ((B * A).submatrix _ _)]
    rfl

/-! ## Jacobi -/

/-! ## Compound matrix action as quotient of tensor power -/

/-! ## Graded matrices -/

end Matrix
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_Matrix_BlockUnitriangular
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper block-unitriangular matrices

Shared API parallel to `Matrix.BlockTriangular`. Here a block function
`b : m → α` takes values in a preorder (e.g. a grading or a total order).
The **strict** region consists of `(i,j)` with `b i < b j`.

* `Matrix.BlockStrictTriangular`: supported in the strict region.
* `Matrix.BlockUnitriangular`: agrees with 1 off the strict region.
* `Matrix.blockDepth`: replace the block function with one landing
  in the naturals, bounded by the matrix size.
-/

section

namespace Matrix

variable {m n α β R S : Type*}

/-- Strictly upper triangular with respect to blocks. -/
def BlockStrictTriangular [Zero R] [Preorder α] (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = 0

/-- Upper unitriangular with respect to blocks. -/
def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = (1 : Matrix m m R) i j

section Depth
variable [Preorder α]

open scoped Classical in
/-- Number of indices in blocks strictly below the given one. -/
noncomputable def blockDepth [Fintype m] (b : m → α) (i : m) : ℕ :=
  Finset.card {j | b j < b i}

theorem blockDepth_lt_card [Fintype m] (b : m → α) (i : m) : blockDepth b i < Fintype.card m := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2

theorem blockDepth_lt [Fintype m] {b : m → α} {i j : m} (h : b i < b j) :
    blockDepth b i < blockDepth b j := by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2

end Depth

section Strict
variable {b : m → α} {M N : Matrix m m R} {i j : m}

namespace BlockStrictTriangular

section
variable [Preorder α] [Zero R]

theorem lt (h : M.BlockStrictTriangular b) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h hb)

end

protected theorem neg [Preorder α] [NegZeroClass R] (h : M.BlockStrictTriangular b) :
    (-M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [neg_apply, h hij, neg_zero]

protected theorem sum {ι : Type*} [Preorder α] [AddCommMonoid R] {s : Finset ι}
    {f : ι → Matrix m m R} (h : ∀ i ∈ s, (f i).BlockStrictTriangular b) :
    (∑ i ∈ s, f i).BlockStrictTriangular b := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij

section
variable [Fintype m] [NonUnitalNonAssocSemiring R]

theorem mul_of_le [Preorder α] (h : M.BlockStrictTriangular b)
    (k : ∀ ⦃i j⦄, N i j ≠ 0 → b i ≤ b j) :
    (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  exact hij ((h.lt (left_ne_zero_of_mul hne)).trans_le (k (right_ne_zero_of_mul hne)))

protected theorem mul [Preorder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => (k.lt hn).le

end

variable [DecidableEq m] [Preorder α] [Fintype m] [Semiring R]

protected theorem pow (h : M.BlockStrictTriangular b) (k : ℕ) :
    (M ^ (k+1)).BlockStrictTriangular b := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.mul h

/-- Degree drop for an ordered product. -/
theorem depth_add_length_le {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hne : l.prod i j ≠ 0) :
    blockDepth b i + l.length ≤ blockDepth b j := by
  induction l generalizing i with
  | nil =>
    simp [one_apply] at hne
    obtain ⟨rfl, _⟩ := hne
    simp
  | cons M l ih =>
    rw [List.prod_cons, mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi := blockDepth_lt ((h M List.mem_cons_self).lt (left_ne_zero_of_mul hk))
    have hj := ih (fun N hn => h _ (List.mem_cons_of_mem _ hn)) (right_ne_zero_of_mul hk)
    rw [List.length_cons]
    omega

theorem prod_eq_zero {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hlen : Fintype.card m ≤ l.length) : l.prod = 0 := by
  ext i j
  rw [zero_apply]
  by_contra hne
  exact (blockDepth_lt_card b j).not_ge
    (hlen.trans (le_add_self.trans (depth_add_length_le h hne)))

theorem pow_card_eq_zero (h : M.BlockStrictTriangular b) :
    M ^ Fintype.card m = 0 := by
  rw [← List.prod_replicate]
  exact prod_eq_zero (b := b) (by simpa using fun _ => h) (by simp)

end BlockStrictTriangular
end Strict

section Unit
variable [DecidableEq m] [Preorder α] {b : m → α} {M N : Matrix m m R} {i j : m}

theorem blockUnitriangular_one [Zero R] [One R] :
    BlockUnitriangular (1 : Matrix m m R) b := fun _ _ _ => rfl

theorem blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b := by
  simp only [BlockUnitriangular, BlockStrictTriangular, sub_apply, sub_eq_zero]

namespace BlockUnitriangular

theorem sub_one [AddGroup R] [One R] (h : M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b := blockUnitriangular_iff.mp h

section
variable [Zero R] [One R]

protected theorem diag (h : M.BlockUnitriangular b) (i : m) : M i i = 1 := by
  rw [h (lt_irrefl _), one_apply_eq]

theorem eq_zero (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : ¬ b i < b j) : M i j = 0 := by
  rw [h hij, one_apply_ne hne]

theorem lt (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h.eq_zero hne hb)

theorem le (h : M.BlockUnitriangular b) (hij : M i j ≠ 0) : b i ≤ b j := by
  rcases eq_or_ne i j with rfl|hne
  · exact le_rfl
  exact (h.lt hne hij).le

theorem mk (hd : ∀ i, M i i = 1) (hlt : ∀ ⦃i j⦄, i ≠ j → M i j ≠ 0 → b i < b j) :
    M.BlockUnitriangular b := by
  intro i j hij
  rw [one_apply]
  split_ifs with hij'
  · subst j; exact hd _
  · exact of_not_not fun h => hij (hlt hij' h)

theorem blockTriangular (h : M.BlockUnitriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h.eq_zero (fun e => hij.ne' (congrArg b e)) hij.not_gt

theorem mono [Preorder β] {c : m → β} (h : M.BlockUnitriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockUnitriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')

protected theorem submatrix [DecidableEq n] (h : M.BlockUnitriangular b)
    {f : n → m} (hf : Function.Injective f) :
    (M.submatrix f f).BlockUnitriangular (b ∘ f) :=
  mk (fun _ => h.diag _) fun _ _ hne hij => h.lt (hf.ne hne) hij

protected theorem map [Zero S] [One S] {F : Type*} [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S]
    (h : M.BlockUnitriangular b) (f : F) : (M.map f).BlockUnitriangular b := by
  intro i j hij
  rw [map_apply, h hij, one_apply, one_apply]
  split <;> simp

end

theorem add [AddZeroClass R] [One R] (h : M.BlockUnitriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockUnitriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]

variable [Fintype m]

protected theorem mul [NonAssocSemiring R] (h : M.BlockUnitriangular b)
    (k : N.BlockUnitriangular b) : (M * N).BlockUnitriangular b := by
  intro i j hij
  rw [mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.diag, k hij, one_mul]
  intro l _ hne
  by_contra hn
  exact hij ((h.lt hne.symm (left_ne_zero_of_mul hn)).trans_le (k.le (right_ne_zero_of_mul hn)))

section
variable [Ring R]

theorem left_inverse_eq (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N = ∑ i ∈ Finset.range (Fintype.card m + 1), (1 - M) ^ i := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  have he := mul_neg_geom_sum (1 - M) (Fintype.card m + 1)
  rw [sub_sub_cancel, pow_succ, hw.pow_card_eq_zero, zero_mul, sub_zero] at he
  exact left_inv_eq_right_inv k he

theorem left_inverse (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N.BlockUnitriangular b := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  rw [h.left_inverse_eq k, Finset.sum_range_succ', pow_zero, add_comm]
  exact blockUnitriangular_one.add (.sum fun i _ => hw.pow i)

end

variable [CommRing R]

protected theorem det (h : M.BlockUnitriangular b) : M.det = 1 := by
  have h' := h.mono (@blockDepth_lt _ _ _ _ b)
  rw [h'.blockTriangular.det]
  apply Finset.prod_eq_one
  intro a _
  have he : M.toSquareBlock (blockDepth b) a = 1 := by
    ext i j
    have hb : blockDepth b i = blockDepth b j := i.prop.trans j.prop.symm
    change M i j = _
    simp only [h' (not_lt_of_ge hb.ge), one_apply, Subtype.val_inj]
  rw [he, det_one]

theorem mul_inv (h : M.BlockUnitriangular b) : M * M⁻¹ = 1 := mul_nonsing_inv _ (by simp [h.det])

end BlockUnitriangular
end Unit

end Matrix
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_Matrix_UnitriangularGrowth
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial growth of unitriangular products

An entrywise norm bound, with no need for an order on all blocks.
-/

section

namespace Matrix

variable {R α ι : Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]

theorem entry_norm_prod_le (l : List (Matrix ι ι R)) {B : ℝ} (hB : 0 ≤ B)
    {grade : ι → α} (ht : ∀ A ∈ l, BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j : ι) :
    ‖l.prod i j‖ ≤ (1 + l.length * (Fintype.card ι * B)) ^ Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι * B
  have hC : 0 ≤ C := by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1 + l.length * C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp <;> positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil, one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA := ht A (.head ..)
    let x := 1 + l.length * C
    have hx : 1 ≤ x := by simp [x] <;> positivity
    rw [List.prod_cons, show A * l.prod = l.prod + (A - 1) * l.prod by
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel],
      Matrix.add_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hh : ‖((A - 1) * l.prod) i j‖ ≤ C * x^(D i) := by
      have hw (k : ι) : ‖(A - 1) i k * l.prod k j‖ ≤ B * x^(D i) := by
        by_cases he : (A - 1) i k = 0
        · rw [he, zero_mul, norm_zero]
          positivity
        have hlt := hA.sub_one.lt he
        have hd : D k < D i := blockDepth_lt hlt
        rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hlt.ne), sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C, mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ', pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)

end Matrix
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_MvPolynomial_Hasse
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

/-- Induct on multi-indices one coordinate increment at a time. -/
@[elab_as_elim] theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm

/-- The product of the coordinatewise binomial coefficients.
In particular, zero unless `k ≤ n`. -/
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

variable {n k}

theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi

@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)

variable (n k)

theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

/-- `hasseSeries p` is `p(X + Y)` as a polynomial in `Y` with coefficients
polynomials in `X`. -/
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i

@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..

@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..

/-- The multivariate Hasse derivative indexed by `k`. -/
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap

@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl

@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff

theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]

theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]

theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]

theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]

theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]

section Translate

/-- Translate the variables by a constant vector. -/
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i

variable (a b : σ → R)

@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..

@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..

@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp

theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]

theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl

theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]

end Translate

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_MvPolynomial_Sum
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting variables into two blocks

API for `MvPolynomial.sumAlgEquiv`: coefficient and degree formulas;
compatibility with change of coefficients, substitution and ℓ¹-(semi)norms.
-/

section
noncomputable section

open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ τ : Type*}

namespace Finsupp

@[elab_as_elim]
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..

@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)

end Finsupp

namespace MvPolynomial

variable {R S : Type*}

section

variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))

lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)

lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)

lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp

lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]

lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]

end

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_Rank
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared matrix rank lemmas

* Detection of rank by minors
* Invariance by field extension
* Sylvester's rank inequality

`det_submatrix_ne_zero_iff` adapts and generalizes code from
OAI/Computability/VPVNP/RankMinors.lean (OpenAI; Apache-2.0; see LICENSE).
`finrank_map_add_finrank_inf_ker` adapts code from
OAI/Computability/RationalHitting/LaurentReduction.lean (same license).
-/

section

namespace Matrix

variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]

open Set in
/-- At the rank of the matrix, the nonzero minors are precisely the pairs of
independent row and column selections. -/
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    -- The selected rows span the whole row space before restriction to the columns.
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    -- Restricting both equal spaces to the selected columns preserves equality.
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩

lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)

lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩

omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _

/-- Detection of rank by (all) minors. -/
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h

end Matrix
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soup calculus for the tensor-network diagonal

We work with multisets ("soups") of local records with sockets. A soup
balances if the multiset of sockets is invariant under swap; this is
an additive constraint. A soup can be replayed by arranging its records
on a port graph respecting matches. In our applications, local certificates
imply injective sockets in every such arrangement.

This file gives:

* a presentation calculus via `Multiset.tab`, for working with multisets
  as families up to unique or nonunique reindexing;
* the equivalence of balancing and realizability;
* local environments as sockets.
-/

section

noncomputable section

namespace Multiset

variable {I J X Y : Type*}

/-- Tabulate a family as a multiset. Uses `Finite` rather than `Fintype`. -/
def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f

theorem tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!

theorem tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def, Finset.sum_eq_multiset_sum]
  symm
  convert sum_map_singleton (Finset.univ.val.map f) using 1
  all_goals try with_reducible_and_instances rfl
  rw [map_map]; rfl

@[to_additive]
theorem prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl

variable [Finite I] [Finite J]

@[simp]
theorem map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..

@[simp]
theorem mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by
  simp [tab]

@[simp]
theorem card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]

theorem nodup_tab {f : I → X} : Nodup (tab f) ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]

theorem count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a := x)]
  rfl

theorem tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, tab_eq_sum]
  exact e.sum_comp (fun j => {g j})

theorem tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    classical
    have hall (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} := by
      rw [← count_tab, ← count_tab, h]
    let E (x : X) := Classical.choice (Finite.card_eq.mp (hall x))
    exact ⟨Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩
  · rintro ⟨e, h⟩
    rw [funext h, tab_reindex]

universe u

theorem exists_tab {Z : Type u} (m : Multiset Z) :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), tab f = m := by
  classical
  refine ⟨m, inferInstance, (fun a => ↑a), ?_⟩
  rw [tab_def]
  exact m.map_univ_coe

/-- Re-align a lifted multiset to a chosen presentation. -/
theorem exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨(g <| e ·), tab_reindex .., fun i => (he i).symm⟩

theorem tab_ext {f : I → X} (hf : Function.Injective f) {p : Y → X}
    {g k : I → Y} (hg : ∀ i, p (g i) = f i) (hk : ∀ i, p (k i) = f i)
    (h : tab g = tab k) : g = k := by
  obtain ⟨e,he⟩ := tab_eq_iff.mp h
  funext i
  have : e i = i := hf <| by rw [← hk, ← he, hg]
  rw [he, this]

theorem tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite (K i)
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]

theorem tab_prod (f : I × J → X) :
    tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]

theorem filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm

/-- A balanced tabulation can be paired involutively. -/
theorem tab_involutive {s : X → X} (hs : Function.Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Function.Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  classical
  have hc (x : X) : Nat.card {i // f i = x} = Nat.card {i // f i = s x} := by
    rw [← count_tab f (s x), h, count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => hs.injective.eq_iff.symm))
  -- rank copies of each key
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin {i // f i = x})
  have fst (i : I) : (e i).1 = f i := rfl
  let flip (p : (x : X) × Fin (Nat.card {i // f i = x})) :
      (x : X) × Fin (Nat.card {i // f i = x}) := ⟨s p.1, Fin.cast (hc _) p.2⟩
  have flip2 : Function.Involutive flip := by
    intro p
    apply Sigma.ext (hs p.1)
    exact (Fin.heq_ext_iff (congrArg (fun x => Nat.card {i // f i = x}) (hs p.1))).mpr rfl
  refine ⟨(e.symm <| flip <| e ·), ?_, fun i => ?_⟩
  · simp [Function.Involutive, flip2 _]
  · rw [← fst, Equiv.apply_symm_apply]
    rfl

end Multiset
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_Soup
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace Multiset

/-! Convenience lemmas: at most `(Nat.card α+1)^n` multisets of
cardinality ≤ n. -/

variable {α : Type*}

def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]

variable [Finite α]

theorem finite_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Finite {m // P m} := Finite.of_injective _ (encoderOfCardBound n h).injective

theorem card_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Nat.card {m // P m} ≤ (Nat.card α + 1)^n := by
  refine (Nat.card_le_card_of_injective _ (encoderOfCardBound n h).injective).trans_eq ?_
  let := Fintype.ofFinite α
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_option]

end Multiset
end
end
end


