-- Prove2me | Definitions.hex_08.hex_53.Def_OAIQ844VE001
-- name    : OAIQ844VE001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:45:29.189263+00:00
-- url     : https://prove2.me/theorems/085344c9-3728-5e7e-b0e8-e480cc3a8c47
-- title:
--   Definitions bundle OAIQ844VE001 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 735 declarations of OpenAI's Lean: 164 definitions, 26 inductive types or structures, 52 instances, 492 theorems and 1 other declaration. The definitions and types are `AlgebraicGeometry.IsBlowupRing`, `AlgebraicGeometry.IsBlowupRing.graph`, `AlgebraicGeometry.IsBlowupRing.subring`, `AlgebraicGeometry.IsBlowupRing.toSubring`, `AlgebraicGeometry.IsFP`, `AlgebraicGeometry.IsProjective`, `AlgebraicGeometry.IsQuasiProjective`, `AlgebraicGeometry.PSpace.Unimod`, `AlgebraicGeometry.Scheme.Hom.SectionGenerators`, `AlgebraicGeometry.Scheme.Hom.mapRes`, `AlgebraicGeometry.Scheme.IdealSheafData.quotBy`, `AlgebraicGeometry.Sees`, `DualNumber.mapCoeff`, `DualNumber.red`, `Ideal.cotangentImage`, `Ideal.cotangentRank`, `Ideal.quotBy`, `IsLocalRing.embeddingDim`, `IsLocalRing.jet`, `OAI.NumberTheory.ABC.Cost.Focus.word`, `OAI.NumberTheory.Transcendence.CDGA`, `OAI.NumberTheory.Transcendence.CDGA.Hom`, `OAI.NumberTheory.Transcendence.CDGA.Hom.comp`, `OAI.NumberTheory.Transcendence.CDGA.Hom.constants`, `OAI.NumberTheory.Transcendence.CDGA.Hom.id`, `OAI.NumberTheory.Transcendence.CDGA.constants`, `OAI.NumberTheory.Transcendence.CDGA.cycles`, `OAI.NumberTheory.Transcendence.CDGA.diff`, `OAI.NumberTheory.Transcendence.CDGA.only`, `OAI.NumberTheory.Transcendence.CDGA.onlyLift`, `OAI.NumberTheory.Transcendence.CDGA.onlyMap`, `OAI.NumberTheory.Transcendence.Cx`, `OAI.NumberTheory.Transcendence.Cx.Bdry`, `OAI.NumberTheory.Transcendence.Cx.Cycle`, `OAI.NumberTheory.Transcendence.Cx.H`, `OAI.NumberTheory.Transcendence.Cx.HCore.Ty`, `OAI.NumberTheory.Transcendence.Cx.HCore.group`, `OAI.NumberTheory.Transcendence.Cx.HCore.grp`, `OAI.NumberTheory.Transcendence.Cx.HCore.map`, `OAI.NumberTheory.Transcendence.Cx.HCore.reset` and 150 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Cost_FocusPlay`, `EffectiveVojta_ProjectivePatches`, `Transcendence_Deep_CDGA_Basic`, `Transcendence_Deep_CDGA_Eps`, `Transcendence_Deep_CDGA_Exterior`, `Transcendence_Deep_Frob_LiftChart`, `Transcendence_Deep_Primitive_ValPair`, `Transcendence_Deep_ProjectiveLine_Global`, `Transcendence_Geo_Blowup_Atlas`, `Transcendence_Geo_Blowup_Dim`, `Transcendence_Geo_Blowup_Proper`, `Transcendence_Geo_Blowup_Ring`, `Transcendence_Geo_Cx_Basic`, `Transcendence_Geo_Ideal_Basic`, `Transcendence_Geo_Ideal_Colon`, `Transcendence_Geo_Ideal_Decompose`, `Transcendence_Geo_Ideal_Line`, `Transcendence_Geo_Ideal_Multiplicity`, `Transcendence_Geo_Log_Assoc`, `Transcendence_Geo_Log_Diff`, `Transcendence_Geo_Log_Forms`, `Transcendence_Geo_Log_Prelog`, `Transcendence_Geo_ModSh_Pull`, `Transcendence_Geo_Point_Density`, `Transcendence_Geo_Point_LocalYoneda`, `Transcendence_Geo_Point_Residue`, `Transcendence_Geo_Proj_Ample`, `Transcendence_Geo_Proj_AmplePowers`, `Transcendence_Geo_Proj_BaseChange`, `Transcendence_Geo_Proj_Defs`, `Transcendence_Geo_Proj_Extension`, `Transcendence_Geo_Proj_Projective`, `Transcendence_Geo_Proj_ProjectiveClopen`, `Transcendence_Geo_Proj_Vector`, `Transcendence_Geo_Proj_VeryAmple`, `Transcendence_Geo_QC_AffineModel`, `Transcendence_Geo_QC_BaseChange`, `Transcendence_Geo_QC_BaseChangeExact`, `Transcendence_Geo_QC_Free`, `Transcendence_Geo_QC_Scheme`, `Transcendence_Geo_Scheme_FP`, `Transcendence_Geo_Smooth_Basic`, `Transcendence_Geo_Smooth_Closed`, `Transcendence_Geo_Smooth_Dimension`, `Transcendence_Geo_Smooth_DimensionSmooth`, `Transcendence_Geo_Smooth_NilLift`, `Transcendence_Geo_Smooth_Regular`, `Transcendence_Geo_Smooth_RegularSmooth`, `Transcendence_Geo_Smooth_RingCriterion`, `Transcendence_Geo_Smooth_RingDefs`, `Transcendence_Geo_Smooth_RingTangent`, `Transcendence_Geo_Smooth_RingTangentDefs`, `Transcendence_Geo_Spectral_Basic`, `Transcendence_Tensor_Diagonal_PhaseA`, `Vojta_Geometry_Scheme_FunctionField`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE018`, `OAIQ844VE019`, `OAIQ844VE020`, `OAIQ844VE023`, `OAIQ844VE027` and `OAIQ844VE042`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective

section
-- module Solutions.OAIQ844VE.ABC_Cost_FocusPlay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Playing a test

Tensor-algebra part of activation (§12.2). We work with n + 1
positions, with n positive. The marked tensor has the distinguished
position as an index at site M. At A and T we have test tags,
obtained as endpoints of a wire, so only tensor entries with
equal test tags can be nonzero.

* We test a factor at the position given by these tags, so
  only the agreement of A and T is needed for carrying out
  this test (not that M knows the test position).
* To compare to the ideal, we then group the errors by test
  position and hit/miss (test of the distinguished factor or
  otherwise). For each group it is *free* to attach those tags
  in the output index type.
-/

namespace OAI.NumberTheory.ABC.Cost.Focus

variable {S X B K : Type} {n : ℕ}

noncomputable section

variable [CommRing K]

/-! ## Separating a position -/

def word (U C : X → K) (k i : Fin (n + 1)) :=
  if i = k then C else U

/-! ## Splitting off errors -/

/-! ## Restrictions of tensors for error groups -/

/-! ## Local execution of the actual test -/

end
end OAI.NumberTheory.ABC.Cost.Focus
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective space as a scheme: definitions

Foundations used e.g. in reductions to smooth projective varieties for paper 1.

* `PSpace`: projective space over ℤ, with structural map proper
* `IsProjective`, `IsQuasiProjective`: strong versions, with global embedding

Consequences such as `IsProjective.isProper` are explicit theorems, not global
instances, to limit typeclass search impact. The scheme definitions are in
universe 0 like the geometric statements elsewhere in this project.
-/

section

open CategoryTheory Limits
noncomputable section

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X S : Scheme.{0}}

section
variable (ι : Type) [Finite ι]
variable (R : Type) [CommRing R]
local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι R

theorem proper_aux :
    IsProper (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) := by
  let : IsScalarTower R (𝒜 0) (MvPolynomial ι R) :=
    IsScalarTower.of_algebraMap_eq' (R := R) (S := 𝒜 0) (A := MvPolynomial ι R) (by ext; rfl)
  let : Algebra.FiniteType (𝒜 0) (MvPolynomial ι R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) := by
    apply IsClosedImmersion.spec_of_surjective
    change Function.Surjective (algebraMap R (𝒜 0))
    rintro ⟨p, hp⟩
    rw [MvPolynomial.homogeneousSubmodule_zero] at hp
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp hp
    exact ⟨n, Subtype.ext hn⟩
  infer_instance

end

/-- Projectivity in the strong sense, with a global projective embedding
in a *trivial* projective space of finite dimension (over the target).
This is the usual notion for affine target. -/
class IsProjective (f : X ⟶ S) : Prop where
  embedding :
    ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι), IsClosedImmersion (prod.lift f g)

/-- Quasi-projectivity in the strong sense, using a trivial projective space
as in `IsProjective`. Includes a quasi-compactness condition. -/
class IsQuasiProjective (f : X ⟶ S) : Prop where
  embedding :
    ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι), IsImmersion (prod.lift f g)
  quasiCompact : QuasiCompact f

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Vector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points of projective space and homogeneous coordinates

For every ring:

* `InChart x i`, with the vector of affine coordinates `normVec i x`
  (totalized zero outside), and `ofChart` to go back
* `Rep x v` (vector represents point), `Unimod v` (unimodular), `ofVec`

Vectors represent points modulo units. Of course this only reaches points
with trivial `O(1)`, but that includes all points over local rings
(`exists_rep`). We allow infinitely many coordinates.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {R S : Type} [CommRing R] [CommRing S]


variable {x y : (PSpace ι).pt R} {i j : ι}

/-! ## Local tests and transitions -/

/-! ## Unimodular vectors and representation -/

def Unimod (v : ι → R) : Prop := Ideal.span (Set.range v) = ⊤

variable {v w : ι → R}

lemma unimod_of_isUnit (h : IsUnit (v i)) : Unimod v :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i)) h

lemma Unimod.map (h : Unimod v) (f : R →+* S) : Unimod (f ∘ v) := by
  rw [Unimod, Set.range_comp, ← Ideal.map_span, h, Ideal.map_top]


lemma Unimod.unit_smul (h : Unimod v) (u : Rˣ) : Unimod (u • v) := by
  apply top_unique
  rw [← h]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have e : (u • v) i ∈ Ideal.span (Set.range (u • v)) :=
    Ideal.subset_span (Set.mem_range_self i)
  have := Ideal.mul_mem_left _ (↑(u⁻¹) : R) e
  change ↑(u⁻¹) * (u * v i) ∈ _ at this
  rwa [← mul_assoc, Units.inv_mul, one_mul] at this

lemma Unimod.exists_coeff (h : Unimod v) :
    ∃ (s : Finset ι) (c : ι → R), ∑ i ∈ s, c i * v i = 1 := by
  have h1 : 1 ∈ Ideal.span (Set.range v) := h ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := R)).mp h1
  exact ⟨c.support, c, hc⟩

lemma Unimod.isUnit_factor (h : Unimod v) (a : R) (h' : ∀ i, v i = a * w i) :
    IsUnit a := by
  obtain ⟨s, c, hc⟩ := h.exists_coeff
  apply isUnit_iff_exists_inv.mpr
  refine ⟨∑ i ∈ s, c i * w i, ?_⟩
  rw [Finset.mul_sum, ← hc]
  exact Finset.sum_congr rfl fun i _ => by rw [h', mul_left_comm]


lemma Unimod.exists_unit_smul (hv : Unimod v) (hw : Unimod w)
    (h : ∀ i j, v i * w j = v j * w i) : ∃ u : Rˣ, u • v = w := by
  obtain ⟨s, c, hc⟩ := hv.exists_coeff
  let a := ∑ i ∈ s, c i * w i
  have e (j) : w j = a * v j := calc
    _ = (∑ i ∈ s, c i * v i) * w j := by rw [hc, one_mul]
    _ = _ := by
      dsimp only [a]
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_assoc, h, mul_comm (v j), mul_assoc]
  exact ⟨(hw.isUnit_factor a e).unit, funext fun j => (e j).symm⟩

/-! ## Existence -/

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Density
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Schematic density, closure

* Maps to schematic images are schematically dominant.
* Lifting and uniqueness against separated and closed maps.
* A criterion for closure to give a model.
-/

section

namespace AlgebraicGeometry

open CategoryTheory Limits

universe u

variable {X Y Z W S T : Scheme.{u}}

lemma Scheme.Hom.ker_imageι (f : X ⟶ Y) : f.imageι.ker = f.ker :=
  f.ker.ker_subschemeι

namespace IsSchemeTheoreticallyDominant

instance instToImage_solutions (f : X ⟶ Y) : IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  rw [← f.toImage.ker_imageι, ← IsClosedImmersion.isIso_iff_ker_eq_bot]
  refine IsClosedImmersion.isIso_of_ker_eq _ f.imageι _ rfl ?_
  rw [Scheme.Hom.ker_comp, f.toImage.ker_imageι, ← Scheme.Hom.ker_comp,
    f.toImage_imageι, f.ker_imageι]

lemma isIso (f : X ⟶ Y) [IsSchemeTheoreticallyDominant f] [IsClosedImmersion f] :
    IsIso f := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr f.ker_eq_bot

attribute [local simp] pullback.lift_fst pullback.lift_snd

/--
If X over S embeds closed into the base change of Y along a flat monomorphism
and is schematically dense in Y (via a quasi-compact map),
then Y is in fact a model of X.
-/
lemma isPullback_of_lift_closed (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ T) (u : S ⟶ T)
    [Flat u] [Mono u] [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    (e : f ≫ q = p ≫ u) (h : IsClosedImmersion (pullback.lift f p e)) :
    IsPullback f p q u := by
  have hd := of_isPullback (f := f) (g := pullback.fst q u)
    (pX := 𝟙 X) (pY := pullback.lift f p e) (.of_horiz_isIso_mono ⟨by simp⟩)
  have := isIso (pullback.lift f p e)
  exact .of_iso_pullback ⟨e⟩ (asIso (pullback.lift f p e)) (by simp) (by simp)

end IsSchemeTheoreticallyDominant

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_LocalYoneda
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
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


lemma IsSchemeTheoreticallyDominant.of_precomp (p : X ⟶ Y) (q : Y ⟶ Z)
    (h : IsSchemeTheoreticallyDominant (p ≫ q)) : IsSchemeTheoreticallyDominant q :=
  ⟨bot_unique ((p.le_ker_comp q).trans_eq h.ker_eq_bot)⟩


/-! ## Local Yoneda -/

/-! ## Open immersion test -/

end AlgebraicGeometry

open AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProjectivePatches
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Standard affine patches of a projective embedding

The homogeneous coordinates index an affine cover. On each patch the
coordinates are rescaled so the indexed component equals one.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.PSpace

open MvPolynomial

-- The atlas identifies these homogeneous coordinates with the standard
-- Proj formulas via chart_ratio_eq_proj.
@[local instance] theorem coordinate_submodule_class (ι : Type) :
    AddSubgroupClass (Submodule ℤ (MvPolynomial ι ℤ)) (MvPolynomial ι ℤ) :=
  inferInstance

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGA_Basic
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weak graded-commutative (differential) rings

`GA` bundles a ring of "total" elements together with homogeneous
subgroups indexed by ℤ. We have strict graded commutativity (odd
elements square to zero). The grading is weak in that those subgroups
need neither span the ring nor be independent. This allows e.g. products,
germs and quotients without finiteness hypotheses. In particular, when
making cochain complexes we must take the actual indicated homogeneous
pieces, not the larger total ring! Calculations (e.g., building maps) can
stay mostly in the total ring, avoiding degree casts.

`CDGA` adds a differential of degree +1 on this same total ring.

Maps `GA.Hom`, `CDGA.Hom` work across universes. Write `φ.f` for the ring
map. `GA.deg0` is a central subring; write `φ.f0` for its induced map.

`A.Piece i` is the homogeneous piece (a typed wrapper with value `x.val`
and proof `x.property` of membership in `A.deg i`; reduces typeclass and
proof-term costs compared to the plain subtype). `A.deg0` means `A.Piece 0`.
`A.incl i` and `A.incl0` are bundled inclusions. `A.pieceEquiv` identifies
the wrapper with the usual mathlib submodule.

Implementation tip: for a concrete construction `def foo : GA` (or CDGA)
where users need to interchange `foo.carrier` with a concrete type, consider
`@[implicit_reducible] def` (as on `CDGA.only` below) for better interop.
This lets `rw` and typeclass resolution unfold it at implicit args/unification,
without the `simp` discrimination issues and performance risk of `abbrev`
(which can let `simp` reduce away just some occurrences of projections).
Prefer one form (concrete type vs GA carrier) consistently in a proof where
possible; e.g. extra instances indexed on the concrete type may not synthesize
on the carrier.

The separate file using `Cx` gives the actual complex of abelian groups.
-/

section

universe u

namespace OAI.NumberTheory.Transcendence

/-- A ring with designated homogeneous subgroups, strictly graded-commutative.
Not required to equal the direct sum! -/
structure GA where
  /-- The total ring. -/
  carrier : Type u
  [instRing : Ring carrier]
  /-- Elements of each degree. -/
  deg : ℤ → AddSubgroup carrier
  /-- Parity involution. -/
  sign : carrier →+* carrier
  sign_sign (x) : sign (sign x) = x
  one_mem : 1 ∈ deg 0
  mul_mem {i j x y} : x ∈ deg i → y ∈ deg j → x * y ∈ deg (i + j)
  sign_even {i x} : Even i → x ∈ deg i → sign x = x
  sign_odd {i x} : Odd i → x ∈ deg i → sign x = -x
  comm_even {i x} : Even i → x ∈ deg i → ∀ y, x * y = y * x
  comm_odd {i x} : Odd i → x ∈ deg i → ∀ y, x * y = sign y * x
  mul_self_odd {i x} : Odd i → x ∈ deg i → x * x = 0

namespace GA

attribute [instance] instRing
instance instCoeSortType : CoeSort GA (Type _) := ⟨carrier⟩

/-- A map preserving degrees and signs. -/
structure Hom (A B : GA) where
  f : A →+* B
  map_mem {i x} : x ∈ A.deg i → f x ∈ B.deg i
  map_sign (x : A) : f (A.sign x) = B.sign (f x)

attribute [simp] sign_sign one_mem Hom.map_sign

section
variable (A : GA) {i j : ℤ} {x y : A}

lemma sign_mem (h : x ∈ A.deg i) : A.sign x ∈ A.deg i := by
  rcases Int.even_or_odd i with hi | hi
  · rw [A.sign_even hi h]
    exact h
  · rw [A.sign_odd hi h]
    exact neg_mem h

@[simp] lemma sign_mem_iff : A.sign x ∈ A.deg i ↔ x ∈ A.deg i :=
  ⟨fun h => A.sign_sign x ▸ A.sign_mem h, A.sign_mem⟩

lemma sign_deg_zero (h : x ∈ A.deg 0) : A.sign x = x :=
  A.sign_even Even.zero h

lemma sign_deg_one (h : x ∈ A.deg 1) : A.sign x = -x :=
  A.sign_odd odd_one h

lemma comm_deg_zero (h : x ∈ A.deg 0) (y : A) : x * y = y * x :=
  A.comm_even Even.zero h y

lemma comm_deg_one (h : x ∈ A.deg 1) (y : A) : x * y = A.sign y * x :=
  A.comm_odd odd_one h y

lemma mul_mem_of_add_eq {k} (e : i + j = k) (h : x ∈ A.deg i) (h' : y ∈ A.deg j) :
    x * y ∈ A.deg k :=
  e ▸ A.mul_mem h h'

/-- The commutative subring of degree zero elements. -/
def deg0Subring : Subring A where
  __ := A.deg 0
  one_mem' := A.one_mem
  mul_mem' := A.mul_mem

/-- Typed elements of a given degree. Isomorphic to the subtype
`↥(A.deg i)`; use this wrapper for better instance synthesis. -/
structure Piece (i : ℤ) where
  val : A
  property : val ∈ A.deg i

/-- The commutative ring of elements of degree zero. -/
abbrev deg0 := A.Piece 0

instance instCoeOutPieceCarrier : CoeOut (A.Piece i) A := ⟨Piece.val⟩
attribute [coe] Piece.val
attribute [simp] Piece.property

namespace Piece

variable {A}

@[ext] lemma ext {x y : A.Piece i} (h : (x : A) = y) : x = y := by
  cases x; cases y; cases h; rfl

lemma val_injective : Function.Injective (val : A.Piece i → _) :=
  fun _ _ => ext

@[simp, norm_cast] lemma val_inj {x y : A.Piece i} : (x : A) = y ↔ x = y :=
  val_injective.eq_iff

instance instZero : Zero (A.Piece i) := ⟨⟨0, zero_mem _⟩⟩
instance instAdd : Add (A.Piece i) := ⟨fun x y => ⟨_, add_mem x.property y.property⟩⟩
instance instNeg : Neg (A.Piece i) := ⟨fun x => ⟨_, neg_mem x.property⟩⟩
instance instSub : Sub (A.Piece i) := ⟨fun x y => ⟨_, sub_mem x.property y.property⟩⟩
instance instSMulNat : SMul ℕ (A.Piece i) := ⟨fun n x => ⟨_, nsmul_mem x.property n⟩⟩
instance instSMulInt : SMul ℤ (A.Piece i) := ⟨fun n x => ⟨_, zsmul_mem x.property n⟩⟩

instance instAddCommGroup : AddCommGroup (A.Piece i) :=
  val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instOneDeg0 : One A.deg0 := ⟨⟨_, A.one_mem⟩⟩
instance instMulDeg0 : Mul A.deg0 := ⟨fun x y => ⟨_, A.mul_mem x.property y.property⟩⟩
instance instPowDeg0Nat : Pow A.deg0 ℕ := ⟨fun x n => ⟨_, A.deg0Subring.pow_mem x.property n⟩⟩
instance instNatCastDeg0 : NatCast A.deg0 := ⟨fun n => ⟨_, natCast_mem A.deg0Subring n⟩⟩
instance instIntCastDeg0 : IntCast A.deg0 := ⟨fun n => ⟨_, intCast_mem A.deg0Subring n⟩⟩

instance instCommRingDeg0 : CommRing A.deg0 where
  toRing := val_injective.ring _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  mul_comm x y := ext (A.comm_deg_zero x.property y)

@[simp, norm_cast] lemma val_zero : ((0 : A.Piece i) : A) = 0 := rfl

@[simp, norm_cast] lemma val_add (x y : A.Piece i) :
    val (x + y) = (x : A) + y := rfl

@[simp, norm_cast] lemma val_sub (x y : A.Piece i) :
    val (x - y) = (x : A) - y := rfl

@[simp, norm_cast] lemma val_neg (x : A.Piece i) : val (-x) = -(x : A) := rfl

@[simp, norm_cast] lemma val_nsmul (n : ℕ) (x : A.Piece i) : val (n • x) = n • (x : A) := rfl

@[simp, norm_cast] lemma val_zsmul (n : ℤ) (x : A.Piece i) : val (n • x) = n • (x : A) := rfl

@[simp, norm_cast] lemma val_one : ((1 : A.deg0) : A) = 1 := rfl

@[simp, norm_cast] lemma val_mul (x y : A.deg0) : val (x * y) = (x : A) * y := rfl

@[simp, norm_cast] lemma val_pow (x : A.deg0) (n : ℕ) : val (x ^ n) = (x : A) ^ n := rfl

@[simp, norm_cast] lemma val_natCast (n : ℕ) : ((n : A.deg0) : A) = n := rfl

@[simp, norm_cast] lemma val_intCast (n : ℤ) : ((n : A.deg0) : A) = n := rfl

@[simp, norm_cast] lemma val_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : A.deg0) : A) = ofNat(n) := rfl

@[simp] lemma val_eq_zero {x : A.Piece i} : (x : A) = 0 ↔ x = 0 :=
  (val_inj (y := 0))

@[simp] lemma mk_val (x : A.Piece i) (h : (x : A) ∈ A.deg i) :
    (⟨x, h⟩ : A.Piece i) = x := rfl

end Piece

@[simp] lemma sign_deg0 (x : A.deg0) : A.sign x = x :=
  A.sign_deg_zero x.property

lemma comm_deg0 (x : A.deg0) (y : A) : x * y = y * x :=
  A.comm_deg_zero x.property y

/-- Inclusion of a piece. -/
def incl (i : ℤ) : A.Piece i →+ A where
  toFun := Piece.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Inclusion of the degree-zero piece. -/
def incl0 : A.deg0 →+* A where
  __ := A.incl 0
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma incl_apply (i : ℤ) (x : A.Piece i) : A.incl i x = x := rfl

@[simp] lemma incl0_apply (x : A.deg0) : A.incl0 x = x := rfl

@[simp] lemma Piece.val_sum {ι} (s : Finset ι) (f : ι → A.Piece i) :
    ((∑ k ∈ s, f k : A.Piece i) : A) = ∑ k ∈ s, (f k : A) :=
  map_sum (A.incl i) f s

-- Do not index the instance search by the carrier projection, which
-- can reduce away for concrete constructions. deg0 already controls it.
instance instAlgebraDeg0Carrier : Algebra A.deg0 (no_index A.carrier) :=
  A.incl0.toAlgebra' A.comm_deg0

@[simp] lemma algebraMap_deg0 : algebraMap A.deg0 A = A.incl0 := rfl

lemma deg0_smul (r : A.deg0) (x : A) : r • x = (r : A) * x := rfl

lemma deg0_smul_mem (r : A.deg0) (h : x ∈ A.deg i) : r • x ∈ A.deg i :=
  A.mul_mem_of_add_eq (zero_add i) r.property h

/-- Homogeneous component as submodule over degree zero. -/
def degSubmodule (i : ℤ) : Submodule A.deg0 A where
  __ := A.deg i
  smul_mem' r := A.deg0_smul_mem r

instance instSMulDeg0Piece : SMul A.deg0 (A.Piece i) :=
  ⟨fun r x => ⟨_, A.deg0_smul_mem r x.property⟩⟩

instance instModuleDeg0Piece : Module A.deg0 (A.Piece i) :=
  Function.Injective.module _ (A.incl i) Piece.val_injective (fun _ _ => rfl)

@[simp, norm_cast] lemma Piece.val_smul (r : A.deg0) (x : A.Piece i) :
    Piece.val (r • x) = r • (x : A) := rfl

def inclLinear (i : ℤ) : A.Piece i →ₗ[A.deg0] A where
  __ := A.incl i
  map_smul' _ _ := rfl

@[simp] lemma inclLinear_apply (x : A.Piece i) : A.inclLinear i x = x := rfl

/-- A piece is exactly the subtype of elements of this degree. -/
def pieceEquiv (i : ℤ) : A.Piece i ≃ₗ[A.deg0] A.degSubmodule i where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coe_pieceEquiv (x : A.Piece i) : (A.pieceEquiv i x : A) = x := rfl

@[simp] lemma coe_pieceEquiv_symm (x : A.degSubmodule i) :
    ((A.pieceEquiv i).symm x : A) = x := rfl

def deg0Equiv : A.deg0 ≃+* A.deg0Subring where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma coe_deg0Equiv (x : A.deg0) : (A.deg0Equiv x : A) = x := rfl

@[simp] lemma coe_deg0Equiv_symm (x : A.deg0Subring) :
    (A.deg0Equiv.symm x : A) = x := rfl

/-- Factor an additive map through a degree piece. -/
def toPiece {G : Type*} [AddZeroClass G] (i : ℤ) (f : G →+ A)
    (h : ∀ z, f z ∈ A.deg i) : G →+ A.Piece i where
  toFun z := ⟨f z, h z⟩
  map_zero' := Piece.ext (map_zero f)
  map_add' x y := Piece.ext (map_add f x y)

@[simp] lemma coe_toPiece {G : Type*} [AddZeroClass G] (i : ℤ) (f : G →+ A)
    (h : ∀ z, f z ∈ A.deg i) (z : G) :
    (A.toPiece i f h z : A) = f z := rfl

/-- Factor a ring map through degree zero. -/
def toDeg0 {R : Type*} [NonAssocSemiring R] (f : R →+* A)
    (h : ∀ z, f z ∈ A.deg 0) : R →+* A.deg0 where
  __ := A.toPiece 0 f.toAddMonoidHom h
  map_one' := Piece.ext (map_one f)
  map_mul' x y := Piece.ext (map_mul f x y)

@[simp] lemma coe_toDeg0 {R : Type*} [NonAssocSemiring R] (f : R →+* A)
    (h : ∀ z, f z ∈ A.deg 0) (z : R) : (A.toDeg0 f h z : A) = f z := rfl

/-- A ring concentrating GA elements in nonnegative degrees, as regards
the designated homogeneous pieces. -/
def Nonneg : Prop := ∀ i : ℤ, i < 0 → A.deg i = ⊥

end

namespace Hom

variable {A B C D : GA}

lemma f_injective : Function.Injective (f : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {φ ψ : Hom A B} (h : ∀ x, φ.f x = ψ.f x) : φ = ψ :=
  f_injective (RingHom.ext h)

/-- Restriction to degree zero. -/
def f0 (φ : Hom A B) : A.deg0 →+* B.deg0 :=
  B.toDeg0 (φ.f.comp A.incl0) (fun x => φ.map_mem x.property)

@[simp] lemma coe_f0 (φ : Hom A B) (x : A.deg0) : (φ.f0 x : B) = φ.f x := rfl

/-- Restriction to each degree. -/
def component (φ : Hom A B) (i : ℤ) : A.Piece i →+ B.Piece i :=
  B.toPiece i (φ.f.toAddMonoidHom.comp (A.incl i))
    (fun x => φ.map_mem x.property)

@[simp] lemma coe_component (φ : Hom A B) (i : ℤ) (x : A.Piece i) :
    (φ.component i x : B) = φ.f x := rfl

def id (A : GA) : Hom A A where
  f := .id _
  map_mem h := h
  map_sign _ := rfl

def comp (ψ : Hom B C) (φ : Hom A B) : Hom A C where
  f := ψ.f.comp φ.f
  map_mem h := ψ.map_mem (φ.map_mem h)
  map_sign _ := by simp

@[simp] lemma id_f : (id A).f = .id _ := rfl
@[simp] lemma id_f0 : (id A).f0 = .id _ := rfl
@[simp] lemma id_component (i : ℤ) : (id A).component i = .id _ := rfl

@[simp] lemma comp_f (ψ : Hom B C) (φ : Hom A B) :
    (ψ.comp φ).f = ψ.f.comp φ.f := rfl

@[simp] lemma comp_f0 (ψ : Hom B C) (φ : Hom A B) :
    (ψ.comp φ).f0 = ψ.f0.comp φ.f0 := rfl

@[simp] lemma comp_component (ψ : Hom B C) (φ : Hom A B) (i : ℤ) :
    (ψ.comp φ).component i = (ψ.component i).comp (φ.component i) := rfl

@[simp] lemma id_comp (φ : Hom A B) : (id B).comp φ = φ := rfl

@[simp] lemma comp_id (φ : Hom A B) : φ.comp (id A) = φ := rfl

end Hom

/-- The derivation rules for an additive map d expected to define
a differential, before checking d² = 0. -/
structure IsD (A : GA) (d : A →+ A) : Prop where
  d_mem {i x} : x ∈ A.deg i → d x ∈ A.deg (i + 1)
  d_mul (x y : A) : d (x * y) = d x * y + A.sign x * d y
  d_sign (x : A) : d (A.sign x) = - A.sign (d x)

namespace IsD

variable {A : GA} {d : A →+ A}

lemma d_one (h : A.IsD d) : d 1 = 0 := by
  simpa using h.d_mul 1 1

end IsD
end GA

/-- Weakly graded, strictly graded-commutative differential ring. -/
structure CDGA extends GA where
  d : carrier →+ carrier
  d_mem {i x} : x ∈ deg i → d x ∈ deg (i + 1)
  d_mul (x y) : d (x * y) = d x * y + sign x * d y
  d_sign (x) : d (sign x) = - sign (d x)
  d_d (x) : d (d x) = 0

instance instCoeSortCDGAType : CoeSort CDGA (Type _) := ⟨fun A => A.carrier⟩
instance instCoeCDGAGA : Coe CDGA GA := ⟨CDGA.toGA⟩

namespace CDGA

/-- Morphism of differential graded rings. -/
structure Hom (A B : CDGA) extends toGA : GA.Hom A B where
  map_d (x) : f (A.d x) = B.d (f x)

attribute [simp] d_sign d_d Hom.map_d

section
variable (A : CDGA)

lemma isD : A.IsD A.d := ⟨A.d_mem, A.d_mul, A.d_sign⟩

@[simp] lemma d_one : A.d 1 = 0 := A.isD.d_one

/-- All cycles in total ring. -/
def cycles : Subring A where
  __ := A.d.ker
  one_mem' := A.d_one
  mul_mem' {x y} (hx : A.d x = 0) (hy : A.d y = 0) :=
    show A.d _ = 0 by rw [A.d_mul, hx, hy, zero_mul, mul_zero, add_zero]

lemma mem_cycles {x : A} : x ∈ A.cycles ↔ A.d x = 0 := Iff.rfl

/-- Cycles in degree zero. -/
def constants : Subring A.deg0 :=
  A.cycles.comap A.incl0

lemma mem_constants {x : A.deg0} : x ∈ A.constants ↔ A.d x = 0 := Iff.rfl

/-- Restriction of d to a degree. -/
def diff {i j : ℤ} (e : i + 1 = j) : A.Piece i →+ A.Piece j :=
  A.toPiece j (A.d.comp (A.incl i)) fun x => e ▸ A.d_mem x.property

@[simp] lemma coe_diff {i j : ℤ} (e : i + 1 = j) (x : A.Piece i) :
    (A.diff e x : A) = A.d x := rfl

@[simp] lemma diff_diff {i j k : ℤ} (e : i + 1 = j) (e' : j + 1 = k) (x : A.Piece i) :
    A.diff e' (A.diff e x) = 0 := GA.Piece.ext (A.d_d x)

end

namespace Hom
variable {A B C D : CDGA}

instance instCoeHom : Coe (Hom A B) (GA.Hom A B) := ⟨toGA⟩

lemma toGA_injective : Function.Injective (toGA : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {φ ψ : Hom A B} (h : ∀ x, φ.f x = ψ.f x) : φ = ψ :=
  toGA_injective (GA.Hom.ext h)

lemma congr_f {φ ψ : Hom A B} (h : φ = ψ) (x : A) : φ.f x = ψ.f x := h ▸ rfl

def id (A : CDGA) : Hom A A where
  toGA := .id _
  map_d _ := rfl

def comp (ψ : Hom B C) (φ : Hom A B) : Hom A C where
  toGA := ψ.toGA.comp φ.toGA
  map_d _ := by simp

@[simp] lemma id_toGA : (id A).toGA = .id _ := rfl

@[simp] lemma comp_toGA (ψ : Hom B C) (φ : Hom A B) :
    (ψ.comp φ).toGA = ψ.toGA.comp φ.toGA := rfl

@[simp] lemma id_comp (φ : Hom A B) : (id B).comp φ = φ := rfl

@[simp] lemma comp_id (φ : Hom A B) : φ.comp (id A) = φ := rfl

lemma cycles (φ : Hom A B) {x : A} (hx : x ∈ A.cycles) : φ.f x ∈ B.cycles :=
  B.mem_cycles.mpr (by rw [← φ.map_d, A.mem_cycles.mp hx, map_zero])

def constants (φ : Hom A B) : A.constants →+* B.constants :=
  (φ.f0.comp A.constants.subtype).codRestrict B.constants
    fun x => φ.cycles (x := (x.val : A)) x.property

@[simp] lemma coe_constants (φ : Hom A B) (x : A.constants) :
    (φ.constants x : B.deg0) = φ.f0 x := rfl

end Hom

end CDGA

/-- Equip with zero differential. -/
abbrev GA.zeroD (A : GA) : CDGA where
  toGA := A
  d := 0
  d_mem _ := zero_mem _
  d_mul _ _ := by simp
  d_sign _ := by simp
  d_d _ := rfl

def GA.Hom.zeroD {A B : GA} (φ : Hom A B) : A.zeroD.Hom B.zeroD where
  toGA := φ
  map_d _ := map_zero _

/-! ## Rings concentrated in degree zero, and their adjunctions -/

section
variable (R : Type*) [CommRing R]

def GA.onlyDeg (i : ℤ) : AddSubgroup R := if i = 0 then ⊤ else ⊥

lemma mem_onlyDeg {i : ℤ} {x : R} : x ∈ GA.onlyDeg R i ↔ i = 0 ∨ x = 0 := by
  by_cases h : i = 0 <;> simp [h, GA.onlyDeg]

/-- A commutative ring as CDGA concentrated in degree zero. -/
@[implicit_reducible] def CDGA.only : CDGA where
  carrier := R
  deg := GA.onlyDeg R
  sign := RingHom.id R
  sign_sign _ := rfl
  one_mem := by simp [mem_onlyDeg]
  mul_mem hx hy := by
    rw [mem_onlyDeg] at hx hy ⊢
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl <;> simp
    · simp
  sign_even _ _ := rfl
  sign_odd hi hx := by
    rcases (mem_onlyDeg R).mp hx with e | rfl
    · simp [e] at hi
    · simp
  comm_even _ _ _ := mul_comm _ _
  comm_odd _ _ _ := mul_comm _ _
  mul_self_odd hi hx := by
    rcases (mem_onlyDeg R).mp hx with e | rfl
    · simp [e] at hi
    · simp
  d := 0
  d_mem _ := zero_mem _
  d_mul _ _ := by simp
  d_sign _ := by simp
  d_d _ := rfl

@[simp] lemma CDGA.only_d : (only R).d = 0 := rfl

namespace GA

/-- A commutative ring as GA concentrated in degree zero. -/
abbrev only : GA := (CDGA.only R).toGA

@[simp] lemma only_sign : (only R).sign = .id _ := rfl

lemma mem_only_deg (x : R) (i : ℤ) : x ∈ (only R).deg i ↔ i = 0 ∨ x = 0 :=
  mem_onlyDeg R

lemma mem_only_zero (x : R) : x ∈ (only R).deg 0 :=
  (mem_only_deg R x 0).mpr (Or.inl rfl)

/-- Identify R with the degree zero piece. -/
def onlyEquiv : R ≃+* (only R).deg0 where
  toFun x := ⟨x, mem_only_zero R x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma coe_onlyEquiv (x : R) : (onlyEquiv R x : only R) = x := rfl

@[simp] lemma onlyEquiv_symm (x : (only R).deg0) : (onlyEquiv R).symm x = (x : only R) := rfl

variable {R} {A : GA}

/-- Extend a ring map into degree zero. -/
def onlyLift (φ : R →+* A.deg0) : Hom (only R) A where
  f := A.incl0.comp φ
  map_mem {i x} hx := by
    rcases (mem_only_deg R x i).mp hx with rfl | rfl
    · exact (φ x).property
    · simp
  map_sign x := (A.sign_deg0 (φ x)).symm

@[simp] lemma onlyLift_f (φ : R →+* A.deg0) (x : R) :
    (onlyLift φ).f x = φ x := rfl

@[simp] lemma onlyLift_f0 (φ : R →+* A.deg0) (x : (only R).deg0) :
    (onlyLift φ).f0 x = φ ((onlyEquiv R).symm x) := rfl

def onlyMap {S : Type*} [CommRing S] (φ : R →+* S) : Hom (only R) (only S) :=
  onlyLift ((onlyEquiv S).toRingHom.comp φ)

@[simp] lemma onlyMap_f {S : Type*} [CommRing S] (φ : R →+* S) :
    (onlyMap φ).f = φ := rfl

end GA
end

namespace CDGA
variable {R S : Type*} [CommRing R] [CommRing S] {A : CDGA}

/-- Extend a ring map into constants. -/
def onlyLift (φ : R →+* A.constants) : Hom (only R) A where
  toGA := GA.onlyLift (A.constants.subtype.comp φ)
  map_d x := (map_zero _).trans (A.mem_constants.mp (φ x).property).symm

@[simp] lemma onlyLift_f (φ : R →+* A.constants) (x : R) :
    (onlyLift φ).f x = (φ x : A.deg0) := rfl

@[simp] lemma onlyLift_f0 (φ : R →+* A.constants) (x : (only R).deg0) :
    (onlyLift φ).f0 x = φ ((GA.onlyEquiv R).symm x) := rfl

def onlyMap (φ : R →+* S) : Hom (only R) (only S) := (GA.onlyMap φ).zeroD

@[simp] lemma onlyMap_f (φ : R →+* S) : (onlyMap φ).f = φ := rfl

end CDGA

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGA_Eps
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adjoining one exterior variable

For odd k, `A.Eps hk` is A[ε] with ε of degree k. Use
`Eps.pair A hk a b` for a + ε b (variable on the **left**) and
`Eps.re`, `Eps.im` for the projections.

This uses `TrivSqZeroExt` with the sign-twisted left module structure.
We give its graded universal property.

In particular for k = -1, sections of the projection A[ε] → A encode
candidate differentials d on A (degree +1, signs and Leibniz, not
necessarily square zero; cf. `GA.IsD`). This is useful for constructing d
on presented algebras; d² = 0 can then be checked on generators since
it's a derivation.
-/

section

namespace OAI.NumberTheory.Transcendence.GA

/-! First we construct the graded ring; `EpsRaw` and declarations
in its namespace are implementation details. -/

-- Distinct wrapper to avoid instance confusion with the untwisted extension.
structure EpsRaw (A : GA) where
  first : A
  second : A

namespace EpsRaw
variable {A : GA}

def equivTSZE (A : GA) : EpsRaw A ≃ TrivSqZeroExt A A where
  toFun x := (x.first, x.second)
  invFun x := ⟨x.fst, x.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instRing : Ring (EpsRaw A) :=
  @Equiv.ring _ _ (equivTSZE A)
    (@TrivSqZeroExt.ring A A _ _ (Module.compHom A A.sign) _
      (@SMulCommClass.mk _ _ _ (Module.compHom A A.sign).toSMul _
        (fun a b c => (mul_assoc (A.sign a) c b.unop).symm)))

lemma ext {x y : EpsRaw A} (h : first x = first y) (h' : second x = second y) :
    x = y := by cases x; cases y; cases h; cases h'; rfl

def flip (A : GA) : EpsRaw A →+* EpsRaw A where
  toFun x := ⟨A.sign x.first, -A.sign x.second⟩
  map_zero' := ext (map_zero A.sign) (show -A.sign 0 = 0 by simp)
  map_one' := ext (map_one A.sign) (show -A.sign 0 = 0 by simp)
  map_add' x y := ext (map_add A.sign x.first y.first)
    (show -A.sign (x.second + y.second) = -A.sign x.second + -A.sign y.second by
      rw [map_add, neg_add])
  map_mul' x y := ext (map_mul A.sign x.first y.first)
    (show -A.sign (A.sign x.first * y.second + x.second * y.first) =
      A.sign (A.sign x.first) * -A.sign y.second + -A.sign x.second * A.sign y.first by
      rw [map_add, neg_add, map_mul, map_mul, mul_neg, neg_mul])

def grade (A : GA) (k i : ℤ) : AddSubgroup (EpsRaw A) where
  carrier := {x | x.first ∈ A.deg i ∧ x.second ∈ A.deg (i - k)}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨neg_mem hx.1, neg_mem hx.2⟩

lemma even_comm {k i : ℤ} (hk : Odd k) (hi : Even i)
    {x : EpsRaw A} (hx : x ∈ grade A k i) (y : EpsRaw A) : x * y = y * x := by
  apply ext
  · exact A.comm_even hi hx.1 y.first
  · change A.sign x.first * y.second + x.second * y.first =
      A.sign y.first * x.second + y.second * x.first
    rw [A.sign_even hi hx.1, A.comm_even hi hx.1,
      A.comm_odd (hi.sub_odd hk) hx.2, add_comm]

lemma odd_comm {k i : ℤ} (hk : Odd k) (hi : Odd i)
    {x : EpsRaw A} (hx : x ∈ grade A k i) (y : EpsRaw A) :
    x * y = flip A y * x := by
  apply ext
  · exact A.comm_odd hi hx.1 y.first
  · change A.sign x.first * y.second + x.second * y.first =
      A.sign (A.sign y.first) * x.second + -A.sign y.second * x.first
    rw [A.sign_odd hi hx.1, neg_mul, A.comm_odd hi hx.1,
      A.comm_even (hi.sub_odd hk) hx.2, A.sign_sign, neg_mul, add_comm]

end EpsRaw

/-- Adjoin exterior ε of odd degree k. -/
def Eps (A : GA) {k : ℤ} (hk : Odd k) : GA where
  carrier := EpsRaw A
  sign := EpsRaw.flip A
  deg := EpsRaw.grade A k
  sign_sign x := EpsRaw.ext (A.sign_sign x.first)
    (show -A.sign (-A.sign x.second) = x.second by simp)
  one_mem := ⟨A.one_mem, zero_mem _⟩
  mul_mem {i j _ _} hx hy :=
    ⟨A.mul_mem hx.1 hy.1,
      add_mem
        (A.mul_mem_of_add_eq (by omega : i + (j - k) = i + j - k) (A.sign_mem hx.1) hy.2)
        (A.mul_mem_of_add_eq (by omega : i - k + j = i + j - k) hx.2 hy.1)⟩
  sign_even {_ x} hi hx := EpsRaw.ext (A.sign_even hi hx.1)
    (show -A.sign x.second = x.second by rw [A.sign_odd (hi.sub_odd hk) hx.2, neg_neg])
  sign_odd {_ x} hi hx := EpsRaw.ext (A.sign_odd hi hx.1)
    (show -A.sign x.second = -x.second by rw [A.sign_even (hi.sub_odd hk) hx.2])
  comm_even hi hx := EpsRaw.even_comm hk hi hx
  comm_odd hi hx := EpsRaw.odd_comm hk hi hx
  mul_self_odd {_ x} hi hx := EpsRaw.ext (A.mul_self_odd hi hx.1)
    (show A.sign x.first * x.second + x.second * x.first = 0 by
      rw [A.sign_odd hi hx.1, A.comm_even (hi.sub_odd hk) hx.2, neg_mul, neg_add_cancel])

namespace Eps

variable {A B C : GA} {k : ℤ} {hk : Odd k}

/-- Constant part. -/
def re (x : A.Eps hk) : A := EpsRaw.first x

/-- Coefficient of ε (variable on the **left**). -/
def im (x : A.Eps hk) : A := EpsRaw.second x

/-- `pair A hk a b` = a + ε b. -/
def pair (A : GA) (hk : Odd k) (a b : A) : A.Eps hk := ⟨a, b⟩

@[ext] lemma ext {x y : A.Eps hk} (h : re x = re y) (h' : im x = im y) : x = y :=
  EpsRaw.ext h h'

lemma mem_deg (x : A.Eps hk) (i) :
    x ∈ (A.Eps hk).deg i ↔ re x ∈ A.deg i ∧ im x ∈ A.deg (i - k) := Iff.rfl

@[simp] lemma re_pair (a b : A) : re (pair A hk a b) = a := rfl
@[simp] lemma im_pair (a b : A) : im (pair A hk a b) = b := rfl

@[simp] lemma re_zero : re (0 : A.Eps hk) = 0 := rfl
@[simp] lemma im_zero : im (0 : A.Eps hk) = 0 := rfl

@[simp] lemma re_one : re (1 : A.Eps hk) = 1 := rfl
@[simp] lemma im_one : im (1 : A.Eps hk) = 0 := rfl

@[simp] lemma re_add (x y : A.Eps hk) : re (x + y) = re x + re y := rfl
@[simp] lemma im_add (x y : A.Eps hk) : im (x + y) = im x + im y := rfl

@[simp] lemma re_sub (x y : A.Eps hk) : re (x - y) = re x - re y := rfl
@[simp] lemma im_sub (x y : A.Eps hk) : im (x - y) = im x - im y := rfl

@[simp] lemma re_neg (x : A.Eps hk) : re (-x) = -re x := rfl
@[simp] lemma im_neg (x : A.Eps hk) : im (-x) = -im x := rfl

@[simp] lemma re_mul (x y : A.Eps hk) : re (x * y) = re x * re y := rfl
@[simp] lemma im_mul (x y : A.Eps hk) : im (x * y) = A.sign (re x) * im y + im x * re y := rfl

@[simp] lemma re_natCast (n : ℕ) : re (n : A.Eps hk) = n := rfl
@[simp] lemma im_natCast (n : ℕ) : im (n : A.Eps hk) = 0 := rfl

@[simp] lemma re_intCast (n : ℤ) : re (n : A.Eps hk) = n := rfl
@[simp] lemma im_intCast (n : ℤ) : im (n : A.Eps hk) = 0 := rfl

@[simp] lemma re_sign (x : A.Eps hk) : re ((A.Eps hk).sign x) = A.sign (re x) := rfl
@[simp] lemma im_sign (x : A.Eps hk) : im ((A.Eps hk).sign x) = -A.sign (im x) := rfl

@[simp] lemma pair_eta (x : A.Eps hk) : pair A hk (re x) (im x) = x := rfl

/-- Bundled constant projection. -/
def proj (A : GA) (hk : Odd k) : Hom (A.Eps hk) A where
  f := {
    toFun := re
    map_zero' := re_zero
    map_one' := re_one
    map_add' := re_add
    map_mul' := re_mul
  }
  map_mem h := h.1
  map_sign := re_sign

@[simp] lemma proj_f (x : A.Eps hk) : (proj A hk).f x = re x := rfl

def imAdd (A : GA) (hk : Odd k) : A.Eps hk →+ A where
  toFun := im
  map_zero' := im_zero
  map_add' := im_add

@[simp] lemma imAdd_apply (x : A.Eps hk) : imAdd A hk x = im x := rfl

@[simp] lemma re_sum {ι} (s : Finset ι) (f : ι → A.Eps hk) :
    re (∑ i ∈ s, f i) = ∑ i ∈ s, re (f i) := map_sum (proj A hk).f _ _

@[simp] lemma im_sum {ι} (s : Finset ι) (f : ι → A.Eps hk) :
    im (∑ i ∈ s, f i) = ∑ i ∈ s, im (f i) := map_sum (imAdd A hk) _ _

@[simp] lemma re_pow (x : A.Eps hk) (n : ℕ) : re (x ^ n) = re x ^ n :=
  map_pow (proj A hk).f _ _

section

/-- Build an additive map into A[ε]. -/
def pairAdd (A : GA) (hk : Odd k) {G : Type*} [AddZeroClass G]
    (f g : G →+ A) : G →+ A.Eps hk where
  toFun x := pair A hk (f x) (g x)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp] lemma pairAdd_apply {G : Type*} [AddZeroClass G] (f g : G →+ A) (x) :
    pairAdd A hk f g x = pair A hk (f x) (g x) := rfl

/-- Build a ring map into A[ε] from an ordinary ring map and a
"derivation" satisfying the sign-twisted Leibniz rule. -/
def pairRing (A : GA) (hk : Odd k) {R : Type*} [NonAssocSemiring R]
    (f : R →+* A) (δ : R →+ A)
    (hmul : ∀ x y, δ (x * y) = δ x * f y + A.sign (f x) * δ y) :
    R →+* A.Eps hk where
  __ := pairAdd A hk f.toAddMonoidHom δ
  map_one' := ext (map_one f) (show δ 1 = 0 by simpa using hmul 1 1)
  map_mul' x y := ext (map_mul f x y) ((hmul x y).trans (add_comm _ _))

@[simp] lemma pairRing_apply {R : Type*} [NonAssocSemiring R]
    (f : R →+* A) (δ : R →+ A) (hmul) (x) :
    pairRing A hk f δ hmul x = pair A hk (f x) (δ x) := rfl

/-- Build a graded map into B[ε]. -/
def pairHom (hk : Odd k) (φ : Hom A B) (δ : A →+ B)
    (hmul : ∀ x y, δ (x * y) = δ x * φ.f y + B.sign (φ.f x) * δ y)
    (hmem : ∀ ⦃i x⦄, x ∈ A.deg i → δ x ∈ B.deg (i - k))
    (hsign : ∀ x, δ (A.sign x) = -B.sign (δ x)) :
    Hom A (B.Eps hk) where
  f := pairRing B hk φ.f δ hmul
  map_mem h := ⟨φ.map_mem h, hmem h⟩
  map_sign x := ext (φ.map_sign x) (hsign x)

@[simp] lemma pairHom_f (φ : Hom A B) (δ : A →+ B)
    (hmul hmem hsign) (x) :
    (pairHom hk φ δ hmul hmem hsign).f x = pair B hk (φ.f x) (δ x) := rfl

end

/-- Constant inclusion. -/
def inc (A : GA) (hk : Odd k) : Hom A (A.Eps hk) :=
  pairHom hk (.id _) 0 (by simp) (by simp) (by simp)

@[simp] lemma re_inc (x : A) : re ((inc A hk).f x) = x := rfl

@[simp] lemma im_inc (x : A) : im ((inc A hk).f x) = 0 := rfl

@[simp] lemma proj_inc : (proj A hk).comp (inc A hk) = .id _ := rfl

/-- The adjoined variable. -/
def eps (A : GA) (hk : Odd k) : A.Eps hk := pair A hk 0 1

@[simp] lemma re_eps : re (eps A hk) = 0 := rfl

@[simp] lemma im_eps : im (eps A hk) = 1 := rfl

/-- Applying a map coefficientwise. -/
def map (hk : Odd k) (φ : Hom A B) : Hom (A.Eps hk) (B.Eps hk) :=
  pairHom hk (φ.comp (proj A hk)) (φ.f.toAddMonoidHom.comp (imAdd A hk))
    (by simp [add_comm])
    (fun _ _ h => φ.map_mem h.2)
    (by simp)

@[simp] lemma re_map (φ : Hom A B) (x : A.Eps hk) :
    re ((map hk φ).f x) = φ.f (re x) := rfl

@[simp] lemma im_map (φ : Hom A B) (x : A.Eps hk) :
    im ((map hk φ).f x) = φ.f (im x) := rfl

@[simp] lemma map_id : map hk (.id A) = .id _ := rfl

@[simp] lemma map_eps (φ : Hom A B) :
    (map hk φ).f (eps A hk) = eps B hk := by ext <;> simp

@[simp] lemma map_inc_f (φ : Hom A B) (x : A) :
    (map hk φ).f ((inc A hk).f x) = (inc B hk).f (φ.f x) := by ext <;> simp

lemma im_eq_zero (h : A.Nonneg) {i : ℤ} (hi : i < k) {x : A.Eps hk}
    (hx : x ∈ (A.Eps hk).deg i) : im x = 0 := by
  have ht := ((mem_deg _ _).mp hx).2
  rw [h _ (by omega)] at ht
  exact ht

/-- Degree-zero ring unchanged upon adjoining a positive-degree variable,
in the nonnegative case. -/
def deg0Equiv (hk : Odd k) (h : A.Nonneg) (hk' : 0 < k) :
    (A.Eps hk).deg0 ≃+* A.deg0 where
  toFun := (proj A hk).f0
  invFun := (inc A hk).f0
  map_add' := map_add _
  map_mul' := map_mul _
  left_inv x := Piece.ext <| ext rfl (im_eq_zero h hk' x.property).symm
  right_inv _ := rfl

@[simp] lemma deg0Equiv_apply (h : A.Nonneg) (hk' : 0 < k) (x : (A.Eps hk).deg0) :
    deg0Equiv hk h hk' x = (proj A hk).f0 x := rfl

@[simp] lemma deg0Equiv_symm_apply (h : A.Nonneg) (hk' : 0 < k) (x : A.deg0) :
    (deg0Equiv hk h hk').symm x = (inc A hk).f0 x := rfl

end Eps

/-! ## Constructing differentials -/

/-- Jet extension (ε has degree −1). -/
abbrev jet (A : GA) : GA := A.Eps odd_neg_one

section
open Eps
variable {A : GA}

def IsD.graph {d : A →+ A} (h : A.IsD d) : Hom A A.jet :=
  pairHom odd_neg_one (.id _) d h.d_mul
    (fun _ _ hx => by simpa using h.d_mem hx) h.d_sign

@[simp] lemma IsD.graph_re {d : A →+ A} (h : A.IsD d) (x) : re (h.graph.f x) = x := rfl
@[simp] lemma IsD.graph_im {d : A →+ A} (h : A.IsD d) (x) : im (h.graph.f x) = d x := rfl

/-- Additive map encoded by a map to the jet extension. -/
def Hom.jetD (θ : Hom A A.jet) : A →+ A :=
  (imAdd A odd_neg_one).comp θ.f.toAddMonoidHom

end

/-! ## Prolonging ordinary derivations

To extend d on a de Rham algebra one wants a graded ring map into the jet
extension taking functions r to r + ε δr and generators like δr or dlog u
to themselves. We verify here that such an assignment respects Leibniz, log
and chain-rule relations.
-/

structure Jet (R : Type*) [CommRing R] (A : GA) where
  base : R →+* A.deg0
  δ : R →+ A.Piece 1
  δ_mul (x y : R) : δ (x * y) = base x • δ y + base y • δ x

namespace Jet

open Eps
variable {A : GA} {R : Type*} [CommRing R] (J : Jet R A)

@[simp] lemma δ_one : J.δ 1 = 0 := by simpa using J.δ_mul 1 1

/-- Jet-shift the functions. -/
def push : R →+* A.jet.deg0 where
  toFun x := ⟨pair A odd_neg_one (J.base x) (J.δ x),
    (mem_deg _ 0).mpr ⟨(J.base x).property, (J.δ x).property⟩⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [J.δ_mul, A.deg0_smul]
      rw [A.comm_deg0 (J.base y)]

@[simp] lemma re_push (x) : re (J.push x : A.jet) = J.base x := rfl

@[simp] lemma im_push (x) : im (J.push x : A.jet) = J.δ x := rfl

/-- Include degree-one forms (as constants in ε). -/
def up (A : GA) : A.Piece 1 →+ A.jet.Piece 1 :=
  (inc A odd_neg_one).component 1

@[simp] lemma coe_up (z : A.Piece 1) : (up A z : A.jet) = (inc A odd_neg_one).f z := rfl

lemma skew (x y : A.Piece 1) : (x : A) * y = -((y : A) * x) := by
  rw [A.comm_deg_one x.property, A.sign_deg_one y.property, neg_mul]

end Jet

end OAI.NumberTheory.Transcendence.GA
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGA_Exterior
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_symm_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.imAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_zero _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_id _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_inc_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairHom_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairRing_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pair_eta _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pow _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_zero _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_im _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_re _root_.OAI.NumberTheory.Transcendence.GA.Jet.coe_up _root_.OAI.NumberTheory.Transcendence.GA.Jet.im_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.re_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.δ_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior algebra as a weak graded ring

Strict graded commutativity; GA universal property;
comparison with exterior powers as individual pieces.
See `GA.Exterior` and its namespace.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.GA

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

namespace Exterior

/-- ℤ-indexed homogeneous subgroup. -/
def part : ℤ → AddSubgroup (ExteriorAlgebra R M)
  | .ofNat n => (⋀[R]^n M).toAddSubgroup
  | .negSucc _ => ⊥

open CliffordAlgebra

variable {R M} {i : ℤ} {x : ExteriorAlgebra R M}

lemma parity (hx : x ∈ part R M i) : x ∈ evenOdd 0 i := by
  cases i with
  | ofNat n =>
    exact Submodule.mem_iSup_of_mem ⟨n, by simp⟩ hx
  | negSucc n =>
    obtain rfl : x = 0 := hx
    exact zero_mem _

lemma parity_even (h : Even i) (hx : x ∈ part R M i) : x ∈ evenOdd 0 0 := by
  have e : (i : ZMod 2) = 0 := by
    obtain ⟨k, rfl⟩ := h
    rw [← two_mul, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  exact e ▸ parity hx

lemma parity_odd (h : Odd i) (hx : x ∈ part R M i) : x ∈ evenOdd 0 1 := by
  have e : (i : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := h
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 from rfl,
      zero_mul, zero_add, Int.cast_one]
  exact e ▸ parity hx

lemma comm_ι (m : M) (y : ExteriorAlgebra R M) : y * _root_.CliffordAlgebra.ι 0 m = _root_.CliffordAlgebra.ι 0 m * involute y := by
  induction y using ExteriorAlgebra.induction
  case algebraMap => rw [AlgHom.commutes, Algebra.commutes]
  case ι =>
    rw [involute_ι, mul_neg, eq_neg_iff_add_eq_zero]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  case mul ih ih' => rw [mul_assoc, ih', ← mul_assoc, ih, mul_assoc, map_mul]
  case add ih ih' => rw [add_mul, ih, ih', map_add, mul_add]

lemma comm_of_even (h : involute x = x) (y : ExteriorAlgebra R M) : x * y = y * x := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap => rw [Algebra.commutes]
  | ι => rw [comm_ι, h]
  | mul _ _ ih ih' => rw [← mul_assoc, ih, mul_assoc, ih', mul_assoc]
  | add _ _ ih ih' => rw [mul_add, ih, ih', add_mul]

lemma comm_of_odd (h : involute x = -x) (y : ExteriorAlgebra R M) :
    x * y = involute y * x := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap => rw [AlgHom.commutes, Algebra.commutes]
  | ι => rw [comm_ι, h, involute_ι, mul_neg, neg_mul]
  | mul _ _ ih ih' => rw [← mul_assoc, ih, mul_assoc, ih', map_mul, mul_assoc]
  | add _ _ ih ih' => rw [mul_add, ih, ih', map_add, add_mul]

lemma sq_odd (h : x ∈ evenOdd 0 1) : x * x = 0 := by
  induction x, h using odd_induction with
  | ι => exact ExteriorAlgebra.ι_sq_zero _
  | add x y hx hy ih kh =>
    rw [add_mul, mul_add, mul_add, ih, kh, zero_add, add_zero,
      comm_of_odd (involute_eq_of_mem_odd hx), involute_eq_of_mem_odd hy,
      neg_mul, neg_add_cancel]
  | ι_mul_ι_mul m m' x _ ih =>
    have H := involute_eq_of_mem_even (ι_mul_ι_mem_evenOdd_zero (R := R) 0 m m')
    rw [mul_assoc, ← mul_assoc x, ← comm_of_even H x, mul_assoc _ x, ih, mul_zero, mul_zero]

lemma part_mul {j : ℤ} {y : ExteriorAlgebra R M}
    (hx : x ∈ part R M i) (hy : y ∈ part R M j) : x * y ∈ part R M (i + j) := by
  cases i with
  | negSucc =>
    obtain rfl : x = 0 := hx
    rw [zero_mul]
    exact zero_mem _
  | ofNat n =>
    cases j with
    | negSucc =>
      obtain rfl : y = 0 := hy
      rw [mul_zero]
      exact zero_mem _
    | ofNat m =>
      exact SetLike.mul_mem_graded (A := fun k => ⋀[R]^k M) (i := n) (j := m) hx hy

end Exterior

open CliffordAlgebra Exterior in
/-- Exterior algebra with designation of its pieces as the exterior powers. -/
@[implicit_reducible] def Exterior : GA where
  carrier := ExteriorAlgebra R M
  deg := part R M
  sign := involute.toRingHom
  sign_sign := involute_involute
  one_mem := SetLike.one_mem_graded (fun k => ⋀[R]^k M)
  mul_mem := part_mul
  sign_even h hx := involute_eq_of_mem_even (parity_even h hx)
  sign_odd h hx := involute_eq_of_mem_odd (parity_odd h hx)
  comm_even h hx := comm_of_even (involute_eq_of_mem_even (parity_even h hx))
  comm_odd h hx := comm_of_odd (involute_eq_of_mem_odd (parity_odd h hx))
  mul_self_odd h hx := sq_odd (parity_odd h hx)

namespace Exterior

instance instAlgebraCarrier : Algebra R (Exterior R M) :=
  inferInstanceAs (Algebra R (ExteriorAlgebra R M))

variable {M} in
/-- Inclusion of generators. -/
def ι : M →ₗ[R] Exterior R M :=
  ExteriorAlgebra.ι R

variable {R M}

lemma mem_deg {n : ℕ} {x : Exterior R M} :
    x ∈ (Exterior R M).deg n ↔ x ∈ ⋀[R]^n M := Iff.rfl

lemma mem_deg_zero {x : Exterior R M} :
    x ∈ (Exterior R M).deg 0 ↔ ∃ r, algebraMap R _ r = x := by
  refine (mem_deg (n := 0)).trans ?_
  rw [ExteriorAlgebra.exteriorPower, pow_zero]
  exact Submodule.mem_one

lemma mem_deg_one {x : Exterior R M} :
    x ∈ (Exterior R M).deg 1 ↔ ∃ m, ι R m = x := by
  refine (mem_deg (n := 1)).trans ?_
  rw [ExteriorAlgebra.exteriorPower, pow_one]
  rfl

variable (M) in
@[simp] lemma algebraMap_mem (r : R) :
    algebraMap R _ r ∈ (Exterior R M).deg 0 := mem_deg_zero.mpr ⟨_, rfl⟩

variable (R) in
@[simp] lemma ι_mem (m : M) :
    ι R m ∈ (Exterior R M).deg 1 := mem_deg_one.mpr ⟨_, rfl⟩

@[simp] lemma sign_algebraMap (r : R) :
    (Exterior R M).sign (algebraMap R _ r) = algebraMap R _ r :=
  (Exterior R M).sign_deg_zero (algebraMap_mem M r)

@[simp] lemma sign_ι (m : M) : (Exterior R M).sign (ι R m) = -ι R m :=
  (Exterior R M).sign_deg_one (ι_mem R m)

@[elab_as_elim] lemma induction {p : Exterior R M → Prop} (x : Exterior R M)
    (algebraMap : ∀ r, p (algebraMap R _ r))
    (ι : ∀ m, p (ι R m))
    (mul : ∀ x y, p x → p y → p (x * y))
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  ExteriorAlgebra.induction algebraMap ι mul add x

lemma ι_mul_mem (m : M) {i : ℤ} {x : Exterior R M} (hx : x ∈ (Exterior R M).deg i) :
    ι R m * x ∈ (Exterior R M).deg (i + 1) :=
  (Exterior R M).mul_mem_of_add_eq (add_comm 1 i) (ι_mem R m) hx

@[elab_as_elim] lemma deg_induction
    {p : ∀ (i : ℤ) (x : Exterior R M), x ∈ (Exterior R M).deg i → Prop}
    {i x} (hx : x ∈ (Exterior R M).deg i)
    (zero : ∀ i, p i 0 (zero_mem _))
    (algebraMap : ∀ r, p 0 _ (algebraMap_mem M r))
    (ι_mul : ∀ m i x hx, p i x hx → p _ _ (ι_mul_mem m hx))
    (add : ∀ i x y hx hy, p i x hx → p i y hy → p i _ (add_mem hx hy)) :
    p i x hx := by
  cases i with
  | negSucc =>
    obtain rfl : x = 0 := hx
    exact zero _
  | ofNat n =>
    refine Submodule.pow_induction_on_left' _
      (C := fun n => p n) algebraMap (fun x y n => add n x y) ?_ hx
    rintro _ ⟨m, rfl⟩ k y hy ih
    exact ι_mul m k y hy ih

variable (R M)

/-- Degree zero equivalence. -/
def base : R ≃+* (Exterior R M).deg0 where
  __ := (Exterior R M).toDeg0 (algebraMap R _) (algebraMap_mem M)
  invFun x := ExteriorAlgebra.algebraMapInv x.val
  left_inv := ExteriorAlgebra.algebraMap_leftInverse M
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := mem_deg_zero.mp hx
    exact Piece.ext (congrArg (algebraMap R _) (ExteriorAlgebra.algebraMap_leftInverse M r))

@[simp] lemma coe_base (r : R) : (base R M r : Exterior R M) = algebraMap R _ r := rfl

variable {R M} {i : ℤ}

@[simp] lemma base_smul (r : R) (x : Exterior R M) : base R M r • x = r • x :=
  (Algebra.smul_def r x).symm

lemma smul_mem (r : R) {x : Exterior R M} (hx : x ∈ (Exterior R M).deg i) :
    r • x ∈ (Exterior R M).deg i := by
  rw [← base_smul]
  exact (Exterior R M).deg0_smul_mem _ hx

instance instSMulPiece : SMul R ((Exterior R M).Piece i) :=
  ⟨fun r x => ⟨_, smul_mem r x.property⟩⟩

@[simp, norm_cast] lemma coe_smul (r : R) (x : (Exterior R M).Piece i) :
    Piece.val (r • x) = r • x.val := rfl

instance instModulePiece : Module R ((Exterior R M).Piece i) :=
  Function.Injective.module _ ((Exterior R M).incl i) Piece.val_injective (fun _ _ => rfl)

@[simp] lemma base_smul_piece (r : R) (x : (Exterior R M).Piece i) :
    base R M r • x = r • x := Piece.ext (base_smul r x.val)

instance instAlgebraDeg0 : Algebra R (Exterior R M).deg0 where
  algebraMap := (base R M).toRingHom
  commutes' _ _ := mul_comm _ _
  smul_def' r x := (base_smul_piece r x).symm

@[simp] lemma algebraMap_deg0 :
    algebraMap R (Exterior R M).deg0 = (base R M).toRingHom := rfl

variable (R M)

/-- Generators are the degree-one piece. -/
def gen : M ≃ₗ[R] (Exterior R M).Piece 1 where
  toFun m := ⟨_, ι_mem R m⟩
  map_add' _ _ := Piece.ext (map_add (ι R) ..)
  map_smul' _ _ := Piece.ext (map_smul (ι R) ..)
  invFun x := ExteriorAlgebra.ιInv x.val
  left_inv := ExteriorAlgebra.ι_leftInverse
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨m, rfl⟩ := mem_deg_one.mp hx
    exact Piece.ext (congrArg (ι R) (ExteriorAlgebra.ι_leftInverse m))

@[simp] lemma coe_gen (m : M) : (gen R M m : Exterior R M) = ι R m := rfl

@[simp] lemma algebraMap_base_symm (x : (Exterior R M).deg0) :
    algebraMap R (Exterior R M) ((base R M).symm x) = x :=
  congrArg Piece.val ((base R M).apply_symm_apply x)

@[simp] lemma ι_gen_symm (x : (Exterior R M).Piece 1) :
    ι R ((gen R M).symm x) = x :=
  congrArg Piece.val ((gen R M).apply_symm_apply x)

/-- Semilinear version of the degree-one identification. -/
def genSL : M →ₛₗ[(base R M).toRingHom] (Exterior R M).Piece 1 where
  toFun := gen R M
  map_add' := map_add _
  map_smul' r x := (map_smul (gen R M) r x).trans (base_smul_piece _ _).symm

@[simp] lemma genSL_apply (m : M) : genSL R M m = gen R M m := rfl

/-- Identification with the exterior powers. -/
def power (n : ℕ) : (⋀[R]^n M) ≃ₗ[R] (Exterior R M).Piece n where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coe_power {n : ℕ} (x : ⋀[R]^n M) :
    (power R M n x : Exterior R M) = x.val := rfl

@[simp] lemma coe_power_symm {n : ℕ} (x : (Exterior R M).Piece n) :
    ((power R M n).symm x).val = x.val := rfl

/-! ## Universal property -/

variable {R M} {A : GA}

def ofRingHom (φ : Exterior R M →+* A)
    (h : ∀ r, φ (algebraMap R _ r) ∈ A.deg 0)
    (h' : ∀ m, φ (ι R m) ∈ A.deg 1) : Hom (Exterior R M) A where
  f := φ
  map_mem hx := by
    induction hx using deg_induction with
    | zero => simp
    | algebraMap => exact h _
    | add _ _ _ _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
    | ι_mul _ _ _ _ ih =>
      rw [map_mul]
      exact A.mul_mem_of_add_eq (add_comm 1 _) (h' _) ih
  map_sign x := by
    induction x using induction with
    | algebraMap => rw [sign_algebraMap, A.sign_deg_zero (h _)]
    | ι => rw [sign_ι, A.sign_deg_one (h' _), map_neg]
    | add _ _ ih ih' => simp only [map_add, ih, ih']
    | mul _ _ ih ih' => simp only [map_mul, ih, ih']

section Lift

variable (f : R →+* A.deg0) (g : M →ₛₗ[f] A.Piece 1)

lemma exists_lift : ∃ φ : Hom (Exterior R M) A,
    (∀ r, φ.f (algebraMap R _ r) = f r) ∧ (∀ m, φ.f (ι R m) = g m) := by
  let : Algebra R A := (A.incl0.comp f).toAlgebra' (fun r => A.comm_deg0 (f r))
  let l : M →ₗ[R] A := {
    toFun := fun m => (g m).val
    map_add' := fun x y => congrArg Piece.val (map_add g x y)
    map_smul' := fun r m => congrArg Piece.val (g.map_smulₛₗ r m) }
  have sq : ∀ m, l m * l m = 0 := fun m => A.mul_self_odd odd_one (g m).property
  let φ := ExteriorAlgebra.lift R ⟨l, sq⟩
  have h r : φ (algebraMap R _ r) = f r := φ.commutes r
  have k m : φ (ι R m) = g m := ExteriorAlgebra.lift_ι_apply R l sq m
  refine ⟨ofRingHom φ.toRingHom ?_ ?_, h, k⟩
  · intro r; exact (h r).symm ▸ (f r).property
  · intro m; exact (k m).symm ▸ (g m).property

/-- Extend generator images uniquely to a graded-algebra morphism. -/
def lift : Hom (Exterior R M) A := (exists_lift f g).choose

@[simp] lemma lift_algebraMap (r : R) :
    (lift f g).f (algebraMap R _ r) = f r := (exists_lift f g).choose_spec.1 r

@[simp] lemma lift_ι (m : M) :
    (lift f g).f (ι R m) = g m := (exists_lift f g).choose_spec.2 m

@[simp] lemma lift_base (r : R) :
    (lift f g).f0 (base R M r) = f r := Piece.ext (lift_algebraMap f g r)

@[simp] lemma lift_gen (m : M) :
    (lift f g).component 1 (gen R M m) = g m := Piece.ext (lift_ι f g m)

end Lift

/-! ## Functoriality -/

variable {S N T P : Type*}
  [CommRing S] [AddCommGroup N] [Module S N] {f : R →+* S}
  [CommRing T] [AddCommGroup P] [Module T P] {f' : S →+* T}

section
local instance triple : RingHomCompTriple f (base S N).toRingHom
    ((base S N).toRingHom.comp f) := ⟨rfl⟩

def map (g : M →ₛₗ[f] N) : Hom (Exterior R M) (Exterior S N) :=
  lift ((base S N).toRingHom.comp f) ((genSL S N).comp g)

@[simp] lemma map_algebraMap (g : M →ₛₗ[f] N) (r : R) :
    (map g).f (algebraMap R _ r) = algebraMap S _ (f r) :=
  lift_algebraMap ((base S N).toRingHom.comp f) ((genSL S N).comp g) r

@[simp] lemma map_ι (g : M →ₛₗ[f] N) (m : M) :
    (map g).f (ι R m) = ι S (g m) :=
  lift_ι ((base S N).toRingHom.comp f) ((genSL S N).comp g) m

@[simp] lemma map_base (g : M →ₛₗ[f] N) (r : R) :
    (map g).f0 (base R M r) = base S N (f r) := Piece.ext (map_algebraMap g r)

@[simp] lemma map_gen (g : M →ₛₗ[f] N) (m : M) :
    (map g).component 1 (gen R M m) = gen S N (g m) := Piece.ext (map_ι g m)
end

lemma map_f_smul (g : M →ₛₗ[f] N) (r : R) (x : Exterior R M) :
    (map g).f (r • x) = f r • (map g).f x := by
  rw [Algebra.smul_def, map_mul, map_algebraMap, Algebra.smul_def]

def component (g : M →ₛₗ[f] N) (i : ℤ) :
    (Exterior R M).Piece i →ₛₗ[f] (Exterior S N).Piece i where
  __ := (map g).component i
  map_smul' r x := Piece.ext (map_f_smul g r x.val)

@[simp] lemma coe_component (g : M →ₛₗ[f] N) (i : ℤ) (x : (Exterior R M).Piece i) :
    (component g i x : Exterior S N) = (map g).f x := rfl

/-! ## Directness of the grading -/

@[elab_as_elim] lemma add_induction {p : Exterior R M → Prop} (x : Exterior R M)
    (mem : ∀ i x, x ∈ (Exterior R M).deg i → p x)
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  DirectSum.Decomposition.inductionOn (M := ExteriorAlgebra R M) (fun n => ⋀[R]^n M) (motive := p)
    (mem 0 0 (zero_mem _)) (fun {n} m => mem n m.val m.property) add x

/-! ## Surjectivity and isomorphisms -/

end Exterior
end OAI.NumberTheory.Transcendence.GA
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Prelog
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pre-log structures

Root API for log differential forms. Multiplicative notation throughout.
`Prelog A` bundles a commutative monoid mapping to a given ring `A`.
`Prelog.IsLog` says units lift uniquely (no integrality assumptions implicit).
`Prelog.Hom P Q f` is a map over a given ring hom `f`; `.map` is the monoid map.

`PLRing`, `PLRing.Hom` are wrappers also bundling the ring component.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

/-- A pre-log structure on a ring. -/
structure Prelog (A : Type u) [CommRing A] where
  M : Type v
  [monoid : CommMonoid M]
  α : M →* A

attribute [instance] Prelog.monoid

namespace Prelog

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

@[ext]
structure Hom (P : Prelog A) (Q : Prelog B) (f : A →+* B) where
  map : P.M →* Q.M
  comm (m : P.M) : Q.α (map m) = f (P.α m)

attribute [simp] Hom.comm

/-- A log structure: every unit has a unique lift. -/
def IsLog (P : Prelog A) : Prop :=
  ∀ u : Aˣ, ∃! m : P.M, P.α m = u

namespace Hom

variable {P : Prelog A} {Q : Prelog B} {R : Prelog C}
variable {f : A →+* B} {g : B →+* C}

def id (P : Prelog A) : Hom P P (RingHom.id A) :=
  ⟨MonoidHom.id _, fun _ => rfl⟩

@[simp] lemma id_map (P : Prelog A) : (id P).map = MonoidHom.id _ := rfl

def comp (ψ : Hom Q R g) (φ : Hom P Q f) : Hom P R (g.comp f) :=
  ⟨ψ.map.comp φ.map, by intro; simp⟩

@[simp] lemma comp_map (ψ : Hom Q R g) (φ : Hom P Q f) :
    (ψ.comp φ).map = ψ.map.comp φ.map := rfl

def ofEq (φ : Hom P Q f) {f' : A →+* B} (h : f = f') : Hom P Q f' :=
  ⟨φ.map, h ▸ φ.comm⟩

@[simp] lemma ofEq_map (φ : Hom P Q f) {f' : A →+* B} (h : f = f') :
    (φ.ofEq h).map = φ.map := rfl

/-- Constructor of a pre-log hom from an underlying function into a submonoid prelog. -/
def ofInj (i : P.M → Q.M) (comm : ∀ m, Q.α (i m) = f (P.α m))
    (inj : Function.Injective Q.α) : Hom P Q f where
  map := {
    toFun := i
    map_one' := inj (by simp [comm])
    map_mul' := fun x y => inj (by simp [comm]) }
  comm := comm

@[simp] lemma ofInj_map_apply (i : P.M → Q.M) (comm inj) (x : P.M) :
    (ofInj (f := f) i comm inj).map x = i x := rfl

end Hom

namespace IsLog

variable {P : Prelog A} (h : P.IsLog)

include h in
lemma inj {x y : P.M} (hx : IsUnit (P.α x)) (e : P.α x = P.α y) : x = y :=
  (h hx.unit).unique hx.unit_spec.symm (e.symm.trans hx.unit_spec.symm)

/-- Unique lift of units. -/
def unit : Aˣ →* P.M where
  toFun u := (h u).exists.choose
  map_one' := (h 1).unique (h 1).exists.choose_spec (map_one _)
  map_mul' u v := (h (u*v)).unique (h (u*v)).exists.choose_spec (by
    rw [map_mul, (h u).exists.choose_spec, (h v).exists.choose_spec]; rfl)

@[simp] lemma α_unit (u : Aˣ) : P.α (h.unit u) = u := (h u).exists.choose_spec

lemma eq_unit {x : P.M} {u : Aˣ} (e : P.α x = u) : x = h.unit u :=
  (h u).unique e (h.α_unit u)

@[simp] lemma unit_of (x : P.M) (hx : IsUnit (P.α x)) : h.unit hx.unit = x :=
  (h.eq_unit hx.unit_spec.symm).symm

end IsLog

lemma Hom.map_unit {P : Prelog A} {Q : Prelog B} {f : A →+* B}
    (φ : Hom P Q f) (hp : P.IsLog) (hq : Q.IsLog) (u : Aˣ) :
    φ.map (hp.unit u) = hq.unit (Units.map f u) :=
  hq.eq_unit (by simp)

variable (A) in
/-- Initial pre-log structure. -/
abbrev triv : Prelog A where
  M := Unit
  α := 1

variable (A) in
/-- Units log structure. -/
abbrev units : Prelog A where
  M := Aˣ
  α := Units.coeHom A

@[simp] lemma units_α (u : Aˣ) : (units A).α u = u := rfl

variable (A) in
lemma units_isLog : (units A).IsLog :=
  fun u => ⟨u, rfl, fun _ h => Units.ext h⟩

def unitsHom {Q : Prelog B} (h : Q.IsLog) (f : A →+* B) : Hom (units A) Q f :=
  ⟨h.unit.comp (Units.map f), fun _ => h.α_unit _⟩

abbrev submonoid (S : Submonoid A) : Prelog A where
  M := S
  α := S.subtype

@[simp] lemma submonoid_α {S : Submonoid A} (x : S) : (submonoid S).α x = x := rfl

lemma submonoid_isLog {S : Submonoid A} (h : ∀ u : Aˣ, (u : A) ∈ S) :
    (submonoid S).IsLog :=
  fun u => ⟨⟨u, h u⟩, rfl, fun _ h' => Subtype.ext h'⟩

/-- Change rings (without logifying). -/
abbrev push (P : Prelog A) (f : A →+* B) : Prelog B where
  M := P.M
  α := (f : A →* B).comp P.α

def pushHom (P : Prelog A) (f : A →+* B) : Hom P (P.push f) f :=
  ⟨MonoidHom.id _, fun _ => rfl⟩

@[simp] lemma pushHom_map (P : Prelog A) (f : A →+* B) :
    (pushHom P f).map = MonoidHom.id _ := rfl

def Hom.push {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    Hom (P.push f) Q (RingHom.id B) :=
  ⟨φ.map, φ.comm⟩

@[simp] lemma Hom.push_map {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    φ.push.map = φ.map := rfl

end Prelog

/-- A pre-log ring. -/
structure PLRing where
  A : Type u
  [ring : CommRing A]
  log : Prelog.{u,v} A

attribute [instance] PLRing.ring

abbrev PLRing.M (P : PLRing) := P.log.M
abbrev PLRing.α (P : PLRing) := P.log.α

abbrev Prelog.bundle {A : Type*} [CommRing A] (P : Prelog A) : PLRing where
  A := A
  log := P

structure PLRing.Hom (P Q : PLRing) where
  ring : P.A →+* Q.A
  log : Prelog.Hom P.log Q.log ring

namespace PLRing.Hom

variable {P : PLRing} {Q : PLRing} {R : PLRing}

abbrev map (φ : P.Hom Q) : P.M →* Q.M := φ.log.map

lemma comm (φ : P.Hom Q) (x : P.M) : Q.α (φ.map x) = φ.ring (P.α x) := φ.log.comm x

@[ext]
lemma ext {φ ψ : P.Hom Q} (h : φ.ring = ψ.ring) (h' : φ.map = ψ.map) : φ = ψ := by
  cases φ; cases ψ; cases h; cases Prelog.Hom.ext h'; rfl

def id (P : PLRing) : P.Hom P :=
  ⟨RingHom.id _, Prelog.Hom.id _⟩

def comp (ψ : Q.Hom R) (φ : P.Hom Q) : P.Hom R :=
  ⟨ψ.ring.comp φ.ring, ψ.log.comp φ.log⟩

@[simp] lemma id_ring (P : PLRing) : (id P).ring = RingHom.id _ := rfl
@[simp] lemma id_map (P : PLRing) : (id P).map = MonoidHom.id _ := rfl

@[simp] lemma comp_ring (ψ : Q.Hom R) (φ : P.Hom Q) :
    (ψ.comp φ).ring = ψ.ring.comp φ.ring := rfl

@[simp] lemma comp_map (ψ : Q.Hom R) (φ : P.Hom Q) :
    (ψ.comp φ).map = ψ.map.comp φ.map := rfl

@[simp] lemma comp_id (φ : P.Hom Q) : φ.comp (id P) = φ := rfl
@[simp] lemma id_comp (φ : P.Hom Q) : (id Q).comp φ = φ := rfl

end PLRing.Hom

abbrev Prelog.Hom.bundle {A B : Type*} [CommRing A] [CommRing B]
    {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    PLRing.Hom P.bundle Q.bundle := ⟨f, φ⟩

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Assoc
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Associated log structure

`P.assoc` is initial among maps from `P` to log structures (also for maps
over varying rings). We give the explicit equation criterion
`assoc_eq` as well as a pushout elimination principle.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Prelog

open Function

variable {A B : Type*} [CommRing A] [CommRing B]
variable (P : Prelog A)
variable {N : Type*} [CommMonoid N]

def con : Con (P.M × Aˣ) where
  r p q := ∃ x y, IsUnit (P.α x) ∧ IsUnit (P.α y) ∧ p.1 * x = q.1 * y ∧
    (p.2 : A) * P.α y = (q.2 : A) * P.α x
  iseqv := {
    refl := fun _ => ⟨1, 1, by simp⟩
    symm := fun ⟨x,y,a,b,c,d⟩ => ⟨y,x,b,a,c.symm,d.symm⟩
    trans := by
      rintro p q r ⟨x,y,a,b,c,d⟩ ⟨u,v,h,k,e,s⟩
      refine ⟨x*u,y*v,by rw [map_mul]; exact a.mul h,by rw [map_mul]; exact b.mul k,?_,?_⟩
      · rw [← mul_assoc, c, mul_right_comm, e, mul_assoc, mul_comm v]
      · rw [map_mul, map_mul, ← mul_assoc, d, mul_right_comm, s, mul_assoc, mul_comm (P.α u)]
  }
  mul' := by
    rintro _ _ _ _ ⟨x,y,a,b,c,d⟩ ⟨u,v,h,k,e,s⟩
    refine ⟨x*u,y*v,by rw [map_mul]; exact a.mul h,by rw [map_mul]; exact b.mul k,?_,?_⟩
    · rw [Prod.fst_mul, Prod.fst_mul, mul_mul_mul_comm, c, e, mul_mul_mul_comm]
    · simp only [Prod.snd_mul, Units.val_mul, map_mul]
      rw [mul_mul_mul_comm, d, s, mul_mul_mul_comm]

def liftAux (f : P.M →* N) (g : Aˣ →* N)
    (h : ∀ x (u : Aˣ), P.α x = (u : A) → f x = g u) :
    P.con.Quotient →* N :=
  P.con.lift (f.coprod g) <| by
    rintro p q ⟨x,y,a,b,c,d⟩
    change f p.1 * g p.2 = f q.1 * g q.2
    have e : p.2 * b.unit = q.2 * a.unit := Units.ext (by simpa using d)
    -- p*x = q*y, s*y=t*x.
    apply ((Group.isUnit a.unit).map g).mul_left_inj.mp
    rw [mul_right_comm, ← h x _ a.unit_spec.symm, ← map_mul, c, map_mul, mul_assoc,
      h y _ b.unit_spec.symm, ← map_mul, mul_comm _ p.2, e, map_mul,
      ← h x _ a.unit_spec.symm, mul_assoc]

/-- Logification of a pre-log structure. -/
def assoc : Prelog A where
  M := P.con.Quotient
  α := P.liftAux P.α (Units.coeHom A) (fun _ _ h => h)

/-- The canonical map to the associated log structure. -/
def toAssoc : P.Hom P.assoc (RingHom.id A) where
  map := P.con.mk'.comp (MonoidHom.inl ..)
  comm x := show P.α x * 1 = P.α x from mul_one _

@[simp] lemma α_toAssoc (x) : P.assoc.α (P.toAssoc.map x) = P.α x :=
  P.toAssoc.comm x

def uMap : Aˣ →* P.assoc.M := P.con.mk'.comp (MonoidHom.inr ..)

lemma u_spec (u : Aˣ) : P.assoc.α (P.uMap u) = u :=
  show P.α 1 * (u : A) = u by rw [map_one, one_mul]

lemma assoc_isLog : P.assoc.IsLog := by
  intro u
  refine ⟨P.uMap u, P.u_spec u, ?_⟩
  rintro ⟨m,v⟩ e
  change P.α m * (v : A) = u at e
  have hm : IsUnit (P.α m) := v.isUnit.mul_right_iff.mp (e.symm ▸ u.isUnit)
  change P.con.mk' (m,v) = P.con.mk' (1,u)
  exact (Con.eq _).mpr ⟨1,m,by simpa [hm, mul_comm] using e⟩

lemma pair (m : P.M) (u : Aˣ) :
    P.toAssoc.map m * P.assoc_isLog.unit u = P.con.mk' (m,u) := by
  rw [← P.assoc_isLog.eq_unit (P.u_spec u)]
  change P.con.mk' (m,1) * P.con.mk' (1,u) = _
  rw [← map_mul]; simp

lemma assoc_surj (x : P.assoc.M) :
    ∃ m u, x = P.toAssoc.map m * P.assoc_isLog.unit u := by
  obtain ⟨m,u⟩ := x
  exact ⟨m,u,(P.pair ..).symm⟩

/-- Pushout elimination. -/
def assocLift (f : P.M →* N) (g : Aˣ →* N)
    (h : ∀ x (u : Aˣ), P.α x = u → f x = g u) :
    P.assoc.M →* N :=
  P.liftAux f g h

@[simp] lemma assocLift_toAssoc (f : P.M →* N) (g : Aˣ →* N) (h) (m) :
    P.assocLift f g h (P.toAssoc.map m) = f m :=
  show f m * g 1 = _ by rw [map_one, mul_one]

@[simp] lemma assocLift_unit (f : P.M →* N) (g : Aˣ →* N) (h) (u) :
    P.assocLift f g h (P.assoc_isLog.unit u) = g u := by
  rw [← P.assoc_isLog.eq_unit (P.u_spec u)]
  change f 1 * g u = _
  rw [map_one, one_mul]

section

variable {P} {Q : Prelog B} {f : A →+* B}

namespace Hom

def liftAssoc (φ : P.Hom Q f) (hq : Q.IsLog) : P.assoc.Hom Q f where
  map := P.assocLift φ.map (hq.unit.comp (Units.map f)) fun x u e =>
    hq.eq_unit (by simp [e])
  comm x := by
    obtain ⟨m,u,rfl⟩ := P.assoc_surj x
    simp

@[simp] lemma liftAssoc_toAssoc (φ : P.Hom Q f) (hq : Q.IsLog) (m) :
    (φ.liftAssoc hq).map (P.toAssoc.map m) = φ.map m :=
  by simp [liftAssoc]

lemma assoc_ext (hq : Q.IsLog) {φ ψ : P.assoc.Hom Q f}
    (h : ∀ m, φ.map (P.toAssoc.map m) = ψ.map (P.toAssoc.map m)) : φ = ψ := by
  ext x
  obtain ⟨m,u,rfl⟩ := P.assoc_surj x
  rw [map_mul, map_mul, h, φ.map_unit _ hq, ψ.map_unit _ hq]

def assoc (φ : P.Hom Q f) : P.assoc.Hom Q.assoc f :=
  (Q.toAssoc.comp φ).liftAssoc Q.assoc_isLog

@[simp] lemma assoc_toAssoc (φ : P.Hom Q f) (m) :
    φ.assoc.map (P.toAssoc.map m) = Q.toAssoc.map (φ.map m) :=
  liftAssoc_toAssoc ..

@[simp] lemma assoc_id (P : Prelog A) : (id P).assoc = id P.assoc :=
  assoc_ext (assoc_isLog _) (by simp)

end Hom

/-! ## Strict maps -/

namespace Hom

variable {C : Type*} [CommRing C] {R : Prelog C} {g : B →+* C}

def inv {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) : Q.Hom P (RingHom.id A) where
  map := (MulEquiv.ofBijective φ.map h).symm
  comm x := by
    let e := MulEquiv.ofBijective φ.map h
    change P.α (e.symm x) = Q.α x
    calc
      _ = Q.α (e (e.symm x)) := (φ.comm _).symm
      _ = _ := by rw [e.apply_symm_apply]

@[simp] lemma inv_apply {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) (m) : (φ.inv h).map (φ.map m) = m :=
  (MulEquiv.ofBijective φ.map h).symm_apply_apply m

@[simp] lemma apply_inv {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) (m) : φ.map ((φ.inv h).map m) = m :=
  (MulEquiv.ofBijective φ.map h).apply_symm_apply m

/-- Strictness: isomorphism on associated log structures after change of rings. -/
def IsStrict (φ : P.Hom Q f) : Prop := Bijective φ.push.assoc.map

def asPush (g : B →+* C) (τ : P.Hom R (g.comp f)) : (P.push f).Hom R g :=
  ⟨τ.map, τ.comm⟩

namespace IsStrict

variable {φ : P.Hom Q f}

lemma assoc_surj (h : φ.IsStrict) (x : Q.assoc.M) :
    ∃ m u, x = Q.toAssoc.map (φ.map m) * Q.assoc_isLog.unit u := by
  obtain ⟨y,rfl⟩ := h.2 x
  obtain ⟨m,u,rfl⟩ := (P.push f).assoc_surj y
  refine ⟨m,u,?_⟩
  rw [map_mul, assoc_toAssoc, map_unit _ _ Q.assoc_isLog]
  rfl

lemma ext (h : φ.IsStrict) (hr : R.IsLog) {ψ τ : Q.Hom R g}
    (e : ∀ m, ψ.map (φ.map m) = τ.map (φ.map m)) : ψ = τ := by
  ext x
  rw [← ψ.liftAssoc_toAssoc hr, ← τ.liftAssoc_toAssoc hr]
  obtain ⟨m,u,t⟩ := h.assoc_surj (Q.toAssoc.map x)
  rw [t, map_mul, map_mul, liftAssoc_toAssoc, liftAssoc_toAssoc, e,
    (ψ.liftAssoc hr).map_unit _ hr, (τ.liftAssoc hr).map_unit _ hr]

/-- Descent across a strict map. -/
def desc (h : φ.IsStrict) (hr : R.IsLog) (g : B →+* C) (τ : P.Hom R (g.comp f)) : Q.Hom R g :=
  ((τ.asPush g).liftAssoc hr).comp ((φ.push.assoc.inv h).comp Q.toAssoc)

@[simp] lemma desc_apply (h : φ.IsStrict) (hr : R.IsLog)
    (g : B →+* C) (τ : P.Hom R (g.comp f)) (m) :
    (h.desc hr g τ).map (φ.map m) = τ.map m := by
  change ((τ.asPush g).liftAssoc hr).map
    ((φ.push.assoc.inv h).map (Q.toAssoc.map (φ.push.map m))) = _
  erw [← assoc_toAssoc, inv_apply, liftAssoc_toAssoc]
  rfl

lemma criterion (inv : Q.Hom (P.push f).assoc (RingHom.id B))
    (s : ∀ m, inv.map (φ.map m) = (P.push f).toAssoc.map m)
    (e : ∀ ψ τ : Q.Hom Q.assoc (RingHom.id B),
      (∀ m, ψ.map (φ.map m) = τ.map (φ.map m)) → ψ = τ) :
    φ.IsStrict := by
  let i := inv.liftAssoc (assoc_isLog _)
  have a : i.comp φ.push.assoc = .id _ := by
    apply assoc_ext (assoc_isLog _)
    intro m
    change i.map (φ.push.assoc.map _) = _
    dsimp only [i]
    rw [assoc_toAssoc, liftAssoc_toAssoc]
    exact s _
  have b : φ.push.assoc.comp inv = Q.toAssoc := by
    apply e
    intro m
    change φ.push.assoc.map (inv.map _) = _
    rw [s, assoc_toAssoc]
    rfl
  have c : φ.push.assoc.comp i = .id _ := by
    apply assoc_ext (assoc_isLog _)
    intro m
    change φ.push.assoc.map (i.map _) = _
    dsimp only [i]
    rw [liftAssoc_toAssoc]
    exact congrArg (fun x => Hom.map x m) b
  have left : LeftInverse i.map φ.push.assoc.map :=
    fun m => congrArg (fun x => Hom.map x m) a
  have right : RightInverse i.map φ.push.assoc.map :=
    fun m => congrArg (fun x => Hom.map x m) c
  exact ⟨left.injective, right.surjective⟩

lemma comp {ψ : Q.Hom R g} (k : ψ.IsStrict) (h : φ.IsStrict) :
    (ψ.comp φ).IsStrict := by
  let τ := (P.push (g.comp f)).toAssoc.comp (P.pushHom (g.comp f))
  refine criterion (k.desc (assoc_isLog _) (RingHom.id C)
    (h.desc (assoc_isLog _) g τ)) ?_ ?_
  · intro m
    rw [comp_map, MonoidHom.comp_apply, desc_apply, desc_apply]
    rfl
  · intro r s e
    have v : r.comp ψ = s.comp ψ := h.ext (assoc_isLog _) e
    exact k.ext (assoc_isLog _) (fun x => congrArg (fun y => Hom.map y x) v)

lemma of_bijective (h : Bijective φ.map) : φ.IsStrict := by
  refine criterion ((P.push f).toAssoc.comp (φ.push.inv h)) ?_ ?_
  · intro m
    change (P.push f).toAssoc.map ((φ.push.inv h).map (φ.push.map m)) = _
    erw [inv_apply]
  · intro _ _ e
    ext x
    obtain ⟨m,rfl⟩ := h.2 x
    exact e _

end IsStrict

end Hom

lemma toAssoc_strict (P : Prelog A) : P.toAssoc.IsStrict := by
  let τ := (P.push (RingHom.id A)).toAssoc.comp (P.pushHom _)
  exact .criterion (τ.liftAssoc (assoc_isLog _)) (τ.liftAssoc_toAssoc _) (fun _ _ =>
    Hom.assoc_ext (assoc_isLog _))

lemma pushHom_strict (P : Prelog A) (f : A →+* B) : (P.pushHom f).IsStrict :=
  .of_bijective bijective_id

end

end OAI.NumberTheory.Transcendence.Prelog
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Diff
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict.desc_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.apply_inv _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_id _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.inv_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.liftAssoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_unit _root_.OAI.NumberTheory.Transcendence.Prelog.α_toAssoc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Presentations for modules of differential forms

`Diff P`, for `P : Prelog A`, specifies what sort of differential forms
we are considering. In addition to the standard Kähler and log relations,
it can require:

* vanishing of d on specified scalars, and dlog on specified monoid elements;
* specified chain rules in finitely many variables (admitting symmetric
  second derivatives).

These suffice for relative, analytic, and PD situations, retaining
a simple generators-and-relations description and enabling one construction
of the de Rham complex. The presentation need not be saturated.

`D.Omega` is the actual `A`-module. Its universal property, in semilinear form,
is `IsDeriv.lift` and `omega_ext`.
Functoriality: `D.Allows E φ` is the condition that a pre-log ring map
`φ` respects the relations (in the resulting module); it gives `.omegaMap`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

section

variable {A : Type*} [CommRing A]

/-- Extra relations for a theory of differential forms. -/
@[ext]
structure Diff (P : Prelog A) where
  const : A → Prop
  logConst : P.M → Prop
  /-- Impose `d u = ∑ du i • d (x i)`. -/
  chain (n : ℕ) (u : A) (x du : Fin n → A) : Prop
  dd {n u x du} : chain n u x du →
    ∃ h : Fin n → Fin n → A, (∀ i j, h i j = h j i) ∧ ∀ i, chain n (du i) x (h i)

end

namespace Diff

variable {A : Type u} [CommRing A] {P : Prelog.{u,v} A}
variable {B C : Type*} [CommRing B] [CommRing C] {f : A →+* B}
variable {N : Type*} [AddCommGroup N] [Module B N]
variable (D : Diff P)

structure IsDeriv (f : A →+* B) (δ : A → N) (τ : P.M → N) : Prop where
  add (x y) : δ (x+y) = δ x + δ y
  mul (x y) : δ (x*y) = f x • δ y + f y • δ x
  log_mul (x y) : τ (x*y) = τ x + τ y
  α (x) : δ (P.α x) = f (P.α x) • τ x
  const {x} : D.const x → δ x = 0
  logConst {x} : D.logConst x → τ x = 0
  chain {n u x du} : D.chain n u x du → δ u = ∑ i, f (du i) • δ (x i)

/- Module presentation -/
variable (P) in
abbrev Free := A ⊕ P.M →₀ A

def X (x : A) : Free P := Finsupp.single (.inl x) 1
def L (x : P.M) : Free P := Finsupp.single (.inr x) 1

inductive Rel : Free P → Free P → Prop
  | add (x y) : Rel (X (x+y)) (X x + X y)
  | mul (x y) : Rel (X (x*y)) (x • X y + y • X x)
  | log_mul (x y) : Rel (L (x*y)) (L x + L y)
  | alpha (x) : Rel (X (P.α x)) (P.α x • L x)
  | const {x} (h : D.const x) : Rel (X x) 0
  | logConst {x} (h : D.logConst x) : Rel (L x) 0
  | chain {n u x du} (h : D.chain n u x du) : Rel (X u) (∑ i, du i • X (x i))

def submodule : Submodule A (Free P) :=
  Submodule.span A {z | ∃ x y, D.Rel x y ∧ z = x - y}

lemma criterion (g : Free P →ₛₗ[f] N) :
    D.submodule ≤ g.ker ↔ D.IsDeriv f (fun x => g (X x)) (fun x => g (L x)) := by
  simp only [submodule, Submodule.span_le, Set.subset_def, Set.mem_ofPred, forall_exists_index,
    and_imp, SetLike.mem_coe, LinearMap.mem_ker]
  constructor
  · intro h
    have t {x y} (r : D.Rel x y) : g x = g y := by rw [← sub_eq_zero, ← map_sub]; exact h _ _ _ r rfl
    exact {
      add _ _ := by rw [t (.add ..), map_add]
      mul _ _ := by rw [t (.mul ..), map_add, g.map_smulₛₗ, g.map_smulₛₗ]
      log_mul _ _ := by rw [t (.log_mul ..), map_add]
      α _ := by rw [t (.alpha ..), g.map_smulₛₗ]
      const a := (t (.const a)).trans (map_zero _)
      logConst a := (t (.logConst a)).trans (map_zero _)
      chain a := by rw [t (.chain a), map_sum]; simp only [g.map_smulₛₗ]
    }
  · rintro h _ x y r rfl
    rw [map_sub, sub_eq_zero]
    cases r <;> simp only [map_add, g.map_smulₛₗ, map_zero, map_sum]
    · exact h.add _ _
    · exact h.mul _ _
    · exact h.log_mul _ _
    · exact h.α _
    case const a => exact h.const a
    case logConst a => exact h.logConst a
    case chain a => exact h.chain a

/- Packaging trick to have an abstract type and instances in the public interface. -/
structure OmegaPack (A : Type*) [CommRing A] where
  carrier : Type v
  [add : AddCommGroup carrier]
  [smul : Module A carrier]

def omegaPack : OmegaPack A where
  carrier := Free P ⧸ D.submodule

/-- Module of differential forms. -/
@[expose] def Omega : Type (max u v) := D.omegaPack.carrier

instance instAddCommGroupOmega : AddCommGroup D.Omega := D.omegaPack.add

instance instModuleOmega : Module A D.Omega := D.omegaPack.smul

def proj : Free P →ₗ[A] D.Omega := D.submodule.mkQ

lemma proj_isDeriv :
    D.IsDeriv (RingHom.id A) (fun x => D.proj (X x)) (fun x => D.proj (L x)) :=
  (D.criterion D.proj).mp (le_of_eq D.submodule.ker_mkQ.symm)

def dx : A →+ D.Omega :=
  AddMonoidHom.mk' (fun x => D.proj (X x)) D.proj_isDeriv.add

def dlog (x : P.M) : D.Omega := D.proj (L x)

lemma isDeriv : D.IsDeriv (RingHom.id A) D.dx D.dlog := D.proj_isDeriv

variable {D} {δ : A → N} {τ : P.M → N}
def freeLift (f : A →+* B) (δ : A → N) (τ : P.M → N) : Free P →ₛₗ[f] N :=
  Finsupp.lsum ℕ fun i => {
    toFun := fun a => f a • Sum.elim δ τ i
    map_add' := by intros; rw [map_add, add_smul]
    map_smul' := by intros; rw [smul_eq_mul, map_mul, mul_smul] }

lemma freeLift_X (x) : freeLift f δ τ (X x) = δ x := by
  rw [freeLift, X, Finsupp.lsum_single]; simp

lemma freeLift_L (x) : freeLift f δ τ (L x) = τ x := by
  rw [freeLift, L, Finsupp.lsum_single]; simp

def IsDeriv.lift (h : D.IsDeriv f δ τ) : D.Omega →ₛₗ[f] N :=
  D.submodule.liftQ (freeLift f δ τ) <| (D.criterion _).mpr <| by
    simpa only [freeLift_X, freeLift_L]

@[simp] lemma IsDeriv.lift_dx (h : D.IsDeriv f δ τ) (x) :
    h.lift (D.dx x) = δ x :=
  freeLift_X (f := f) (τ := τ) x

@[simp] lemma IsDeriv.lift_dlog (h : D.IsDeriv f δ τ) (x) :
    h.lift (D.dlog x) = τ x :=
  freeLift_L (f := f) (δ := δ) x
section

@[elab_as_elim]
lemma omega_induction {p : D.Omega → Prop} (w : D.Omega)
    (dx : ∀ x, p (D.dx x)) (dlog : ∀ x, p (D.dlog x))
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : A) x, p x → p (a • x)) : p w := by
  have surj : Function.Surjective D.proj := D.submodule.mkQ_surjective
  obtain ⟨w, rfl⟩ := surj w
  induction w using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using dx 0
  | add _ _ h k => rw [map_add]; exact add _ _ h k
  | single i a =>
    rw [← Finsupp.smul_single_one, map_smul]
    apply smul
    cases i
    case inl x => exact dx x
    case inr x => exact dlog x

namespace IsDeriv

variable (h : D.IsDeriv f δ τ)

include h

lemma one : δ 1 = 0 := by simpa using h.mul 1 1

lemma log_one : τ 1 = 0 := by simpa using h.log_mul 1 1

lemma map {N' : Type*} [AddCommGroup N'] [Module C N'] {g : B →+* C} (l : N →ₛₗ[g] N') :
    D.IsDeriv (g.comp f) (fun x => l (δ x)) (fun x => l (τ x)) where
  add _ _ := by rw [h.add, map_add]
  mul _ _ := by rw [h.mul, map_add, l.map_smulₛₗ, l.map_smulₛₗ]; rfl
  log_mul _ _ := by rw [h.log_mul, map_add]
  α _ := by rw [h.α, l.map_smulₛₗ]; rfl
  const a := by rw [h.const a, map_zero]
  logConst a := by rw [h.logConst a, map_zero]
  chain a := by rw [h.chain a, map_sum]; simp only [l.map_smulₛₗ, RingHom.comp_apply]

end IsDeriv

variable (D)

@[simp] lemma dx_one : D.dx 1 = 0 := D.isDeriv.one

lemma dx_mul (x y) : D.dx (x*y) = x • D.dx y + y • D.dx x :=
  D.isDeriv.mul ..

lemma dlog_mul (x y) : D.dlog (x*y) = D.dlog x + D.dlog y :=
  D.isDeriv.log_mul ..

@[simp] lemma dlog_one : D.dlog 1 = 0 := D.isDeriv.log_one

lemma dx_α (x) : D.dx (P.α x) = P.α x • D.dlog x := D.isDeriv.α ..

lemma dx_chain {n u x du} (a : D.chain n u x du) :
    D.dx u = ∑ i, du i • D.dx (x i) :=
  D.isDeriv.chain a

lemma dx_const {x} (a : D.const x) : D.dx x = 0 := D.isDeriv.const a

lemma dlog_const {x} (a : D.logConst x) : D.dlog x = 0 := D.isDeriv.logConst a

variable {Q : Prelog B} {R : Prelog C} {g : B →+* C}

/-- The given hom respects the relations. -/
structure Allows (E : Diff Q) (φ : P.Hom Q f) : Prop where
  const {x} : D.const x → E.dx (f x) = 0
  logConst {x} : D.logConst x → E.dlog (φ.map x) = 0
  chain {n u x du} : D.chain n u x du → E.dx (f u) = ∑ i, f (du i) • E.dx (f (x i))

variable {D} {E : Diff Q} {φ : P.Hom Q f} {F : Diff R} {ψ : Q.Hom R g}

namespace Allows

lemma isDeriv (h : D.Allows E φ) :
    D.IsDeriv f (fun x => E.dx (f x)) (fun x => E.dlog (φ.map x)) where
  add _ _ := by rw [map_add, map_add]
  mul _ _ := by rw [map_mul, dx_mul]
  log_mul _ _ := by rw [map_mul, dlog_mul]
  α _ := by rw [← φ.comm, dx_α]
  const := h.const
  logConst := h.logConst
  chain := h.chain

def omegaMap (h : D.Allows E φ) : D.Omega →ₛₗ[f] E.Omega := h.isDeriv.lift

@[simp] lemma omegaMap_dx (h : D.Allows E φ) (x) :
    h.omegaMap (D.dx x) = E.dx (f x) :=
  h.isDeriv.lift_dx x

@[simp] lemma omegaMap_dlog (h : D.Allows E φ) (x) :
    h.omegaMap (D.dlog x) = E.dlog (φ.map x) :=
  h.isDeriv.lift_dlog x

end Allows

/-! ## Basic presentations -/

/-- Just constants, no chain rules. -/
def constants (P : Prelog A) (c : A → Prop) (l : P.M → Prop) : Diff P where
  const := c
  logConst := l
  chain _ _ _ _ := False
  dd h := h.elim

/-- Relative pre-log differentials. -/
def rel (φ : P.Hom Q f) : Diff Q :=
  constants Q (Set.range f) (Set.range φ.map)

@[simp] lemma rel_dx (φ : P.Hom Q f) (x) :
    (rel φ).dx (f x) = 0 :=
  dx_const _ ⟨x,rfl⟩

@[simp] lemma rel_dlog (φ : P.Hom Q f) (x) :
    (rel φ).dlog (φ.map x) = 0 :=
  dlog_const _ ⟨x,rfl⟩

end

end Diff

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_LiftChart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recognizing log lift coordinates

* Strict base change with the target a localization of the tensor product.
* Strict maps with no coordinates (étale).
* Passing from ring coordinates to log coordinates when the base log structure
  is trivial and a free chart is given on the target.
-/

section
noncomputable section

universe w

namespace RingHom

variable {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*}

/-- Full chart testing against elementwise nil thickenings. -/
structure NilCoord (f : A →+* B) (z : ι → B) : Prop where
  lift {T S : Type w} [CommRing T] [CommRing S] {g : T →+* S}
      (hs : Function.Surjective g) (hn : ∀ a, g a = 0 → IsNilpotent a)
      {a : A →+* T} {b : B →+* S} (he : g.comp a = b.comp f)
      (t : ι → T) (ht : ∀ i, g (t i) = b (z i)) :
      ∃ c : B →+* T, g.comp c = b ∧ c.comp f = a ∧ ∀ i, c (z i) = t i
  ext {T S : Type w} [CommRing T] [CommRing S] {g : T →+* S}
      (hs : Function.Surjective g) (hn : ∀ a, g a = 0 → IsNilpotent a)
      {a b : B →+* T} (he : g.comp a = g.comp b)
      (h : a.comp f = b.comp f) (hz : ∀ i, a (z i) = b (z i)) :
      a = b

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Primitive_ValPair
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Valuation pairs

Building blocks of the primitive comparison theorem used to construct
p-adic periods in the proof of G and of V-period in paper 1.
A valuation pair consists of two comparable valuations of one algebraically
closed field. The more refined valuation will model a 'closed' specialization,
the other one marks a characteristic zero generization (not necessarily the
generic point of the valuation ring). Recording this mark allows a direct
primitive comparison for open varieties; it also supplies the strict
functoriality on Godement cochains needed for comparison applied to pairs.

This file defines valuation pairs and their points in the algebraic geometry
setting. It also collects some facts about arrows of schemes, in particular
finiteness properties needed to set up the site.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false in
lemma LocallyOfFinitePresentation.of_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hfg : LocallyOfFinitePresentation (f ≫ g)] [hg : LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  wlog h : IsAffine Z generalizing X Y Z
  · apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation)
        _ (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))).mpr
    intro U
    have H := IsZariskiLocalAtTarget.restrict (P := @LocallyOfFinitePresentation) hfg U.1
    rw [morphismRestrict_comp] at H
    exact @this _ _ _ _ _ H
      (IsZariskiLocalAtTarget.restrict (P := @LocallyOfFiniteType) hg U.1)
      inferInstance
  constructor
  intro U hU V hV e
  have hZ : IsAffineOpen (⊤ : Z.Opens) := isAffineOpen_top _
  apply RingHom.FinitePresentation.of_comp_finiteType (g.appLE ⊤ U le_top).hom
  · erw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
    exact LocallyOfFinitePresentation.finitePresentation_appLE _ hZ hV _
  · exact LocallyOfFiniteType.finiteType_appLE _ hZ hU _

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_ProjectiveLine_Global
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global sections and functor of points

Thin API to compute on global sections via unbundled points of schemes.
* `Sp.adj`: adjunction for affine schemes.
* `x.evalΓ`: evaluation of global sections at a point.
* `f.unitMap`: pullback of global units.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]

lemma Scheme.Hom.comp_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)) :
    (f ≫ g).appTop z = f.appTop (g.appTop z) := rfl

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Atlas
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building a terminal object from charts

Consider a property of test maps `Y → X` that is local on the source,
e.g. making a particular ideal Cartier. We want a terminal object among
tests. Sometimes it's easier to construct terminal objects on an atlas,
i.e., on each of a family of open conditions on tests.

We'll glue using Mathlib's colimit for locally directed systems of opens,
indexed by finite conjunctions of the conditions.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TerminalAtlas
universe u

variable {X Y Z W : Scheme.{u}}

variable {ι : Type u}

section gluing
variable [Preorder ι]

lemma isLocallyDirected (F : ι ⥤ Scheme.{u})
    [∀ {i j} (e : i ⟶ j), IsOpenImmersion (F.map e)]
    (h : ∀ {i j k} (ei : i ⟶ k) (ej : j ⟶ k) (x : F.obj i) (y : F.obj j),
      F.map ei x = F.map ej y →
      ∃ (l : ι) (a : l ⟶ i) (_ : l ⟶ j), x ∈ Set.range (F.map a)) :
    (F ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j k ei ej (x : F.obj i) (y : F.obj j) (he : F.map ei x = F.map ej y)
    obtain ⟨l,a,b,z,hz⟩ := h ei ej x y he
    refine ⟨l,a,b,z,hz,(F.map ej).isOpenEmbedding.injective ?_⟩
    change F.map ej (F.map b z) = _
    rw [← Scheme.Hom.comp_apply, ← F.map_comp, Subsingleton.elim (b ≫ ej) (a ≫ ei),
      F.map_comp, Scheme.Hom.comp_apply, hz, he]

end gluing

end OAI.NumberTheory.Transcendence.TerminalAtlas
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Basic
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stalks of ideal sheaves
* `Scheme.IdealSheafData.map_germOs_ideal`: on affine opens the stalk is
  obtained by extending the ideal of sections.
* `le_iff_stalk`: stalks detect inclusion of ideals (in particular equality).
* `ofStalk` constructor from locally presented stalks of ideals.
* Formula `stalk_comap` for stalks of pullbacks. Kernel formulas.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme

universe u
variable {X Y : Scheme.{u}}

open IdealSheafData

namespace IdealSheafData

variable (I : Y.IdealSheafData) (f : X ⟶ Y)

lemma comap_eq_bot_iff : I.comap f = ⊥ ↔ I ≤ f.ker := by
  rw [← le_bot_iff, ← le_map_iff_comap_le, map_bot]

end IdealSheafData

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Ring
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ring of a blowup chart

An API for the affine blowup algebra `R[I/a]`, characterized by
`IsBlowupRing I a φ`. We use fractions rather than graded algebras.
-/

section

open scoped nonZeroDivisors

namespace AlgebraicGeometry

variable {R B S : Type*} [CommRing R] [CommRing B] [CommRing S]

structure IsBlowupRing (I : Ideal R) (a : R) (φ : R →+* B) : Prop where
  mem : a ∈ I
  regular : φ a ∈ B⁰
  dvd (b : R) (hb : b ∈ I) : φ a ∣ φ b
  kernel {b : R} (h : φ b = 0) : ∃ n : ℕ, a ^ n * b = 0
  generated (T : Subring B)
    (h : ∀ b ∈ I, ∀ x : B, φ a * x = φ b → x ∈ T) : T = ⊤

namespace IsBlowupRing

variable {I : Ideal R} {a : R} {φ : R →+* B}

section graphs

variable (φ) (ψ : R →+* S) (a)

def graph : Subring (B × S) where
  carrier := {x | ∃ (n : ℕ) (b : R), φ a ^ n * x.1 = φ b ∧ ψ a ^ n * x.2 = ψ b}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨0,1,by simp⟩
  add_mem' := by
    rintro x y ⟨m,b,hx,hx'⟩ ⟨n,c,hy,hy'⟩
    refine ⟨m+n, a^n*b + a^m*c, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, ← hx, ← hy, Prod.fst_add, mul_add, pow_add]
      rw [mul_assoc _ _ x.1, mul_left_comm _ _ x.1, mul_assoc]
    · simp only [map_add, map_mul, map_pow, ← hx', ← hy', Prod.snd_add, mul_add, pow_add]
      rw [mul_assoc _ _ x.2, mul_left_comm _ _ x.2, mul_assoc]
  mul_mem' := by
    rintro x y ⟨m,b,hx,hx'⟩ ⟨n,c,hy,hy'⟩
    refine ⟨m+n, b*c, ?_, ?_⟩
    · rw [map_mul, ← hx, ← hy, Prod.fst_mul, pow_add, mul_mul_mul_comm]
    · rw [map_mul, ← hx', ← hy', Prod.snd_mul, pow_add, mul_mul_mul_comm]
  neg_mem' := by
    rintro x ⟨m,b,hx,hx'⟩
    exact ⟨m,-b,by simp [hx,hx']⟩

end graphs

lemma exists_map (h : IsBlowupRing I a φ) (ψ : R →+* S) (hψ : ψ a ∈ S⁰)
    (hd : ∀ b ∈ I, ψ a ∣ ψ b) :
    ∃ f : B →+* S, f.comp φ = ψ := by
  let T := graph a φ ψ
  let g := (RingHom.fst B S).comp T.subtype
  let k := (RingHom.snd B S).comp T.subtype
  have surj : Function.Surjective g := by
    rw [← RingHom.range_eq_top]
    refine h.generated _ fun b hb x e ↦ ?_
    obtain ⟨y,ey⟩ := hd b hb
    exact ⟨⟨(x,y),1,b,by rw [pow_one]; exact e,
      by rw [pow_one]; exact ey.symm⟩,rfl⟩
  have inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x,y⟩,n,b,hx,hy⟩ (e : x = 0)
    change φ a ^ n * x = φ b at hx
    change ψ a ^ n * y = ψ b at hy
    apply Subtype.ext
    refine Prod.ext e ?_
    change y = 0
    obtain ⟨m,hm⟩ := h.kernel (by rw [← hx, e, mul_zero])
    refine mem_nonZeroDivisors_iff_left.mp (pow_mem hψ (m+n)) y ?_
    rw [pow_add, mul_assoc, hy, ← map_pow, ← map_mul, hm, map_zero]
  let e := RingEquiv.ofBijective g ⟨inj,surj⟩
  refine ⟨k.comp e.symm.toRingHom, RingHom.ext fun b ↦ ?_⟩
  let t : T := ⟨(φ b, ψ b),0,b,by simp⟩
  change k (e.symm (e t)) = k t
  rw [RingEquiv.symm_apply_apply]

lemma unique (h : IsBlowupRing I a φ) {ψ : R →+* S} (hψ : ψ a ∈ S⁰)
    {f g : B →+* S} (hf : f.comp φ = ψ) (hg : g.comp φ = ψ) : f = g := by
  have hfg : f.eqLocus g = ⊤ := by
    refine h.generated _ fun b _ x hx ↦ ?_
    change f x = g x
    apply (mul_cancel_left_mem_nonZeroDivisors hψ).mp
    have hf' b : f (φ b) = ψ b := DFunLike.congr_fun hf _
    have hg' b : g (φ b) = ψ b := DFunLike.congr_fun hg _
    calc
      _ = ψ b := by rw [← hf', ← map_mul, hx, hf']
      _ = _ := by rw [← hg' a, ← map_mul, hx, hg']
  exact RingHom.ext fun _ ↦ hfg.ge trivial

section construct

variable (I a) (ψ : R →+* S)

/-- The subring generated by fractions `b/a`. Intended when `a` maps to a unit
and `a ∈ I`. -/
def subring : Subring S :=
  Subring.closure {x | ∃ b ∈ I, ψ a * x = ψ b}

variable {I a}

def toSubring (ha : a ∈ I) : R →+* subring I a ψ :=
  ψ.codRestrict _ fun r ↦ Subring.subset_closure
    ⟨a*r,I.mul_mem_right r ha,(map_mul ψ a r).symm⟩

lemma isBlowupRing_toSubring (ha : a ∈ I) (hu : IsUnit (ψ a))
    (hk : ∀ b, ψ b = 0 → ∃ n : ℕ, a ^ n * b = 0) :
    IsBlowupRing I a (toSubring ψ ha) where
  mem := ha
  regular := mem_nonZeroDivisors_iff_left.mpr fun _ e ↦ Subtype.ext <|
    hu.mul_right_inj.mp ((congrArg Subtype.val e).trans (mul_zero _).symm)
  dvd b hb := by
    obtain ⟨x,hx⟩ := (hu.dvd : ψ a ∣ ψ b)
    exact ⟨⟨x,Subring.subset_closure ⟨b,hb,hx.symm⟩⟩, Subtype.ext hx⟩
  kernel h := hk _ (congrArg Subtype.val h)
  generated T h := by
    have hle : subring I a ψ ≤ T.map (subring I a ψ).subtype := by
      refine Subring.closure_le.mpr ?_
      rintro x hx
      have hx' : x ∈ subring I a ψ := Subring.subset_closure hx
      obtain ⟨b,hb,e⟩ := hx
      exact ⟨⟨x,hx'⟩, h b hb _ (Subtype.ext e), rfl⟩
    refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨y,hy,e⟩ := hle x.2
    exact (show y = x from Subtype.ext e) ▸ hy

end construct

universe u

lemma existence {R : Type u} [CommRing R] (I : Ideal R) (a : R) (ha : a ∈ I) :
    ∃ (B : Type u) (_ : CommRing B) (φ : R →+* B), IsBlowupRing I a φ := by
  refine ⟨_,_,_,isBlowupRing_toSubring (algebraMap R (Localization.Away a)) ha
    (IsLocalization.Away.algebraMap_isUnit a) fun b hb ↦ ?_⟩
  obtain ⟨⟨_,n,rfl⟩,e⟩ := (IsLocalization.map_eq_zero_iff (.powers a) _ _).mp hb
  exact ⟨n,e⟩

lemma map_ideal (h : IsBlowupRing I a φ) : I.map φ = Ideal.span {φ a} := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun b hb ↦ Ideal.mem_span_singleton.mpr (h.dvd b hb)
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ h.mem))

end IsBlowupRing

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingDefs
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coordinates, ring definitions

AG foundation. Parameters in the smooth sense (not necessarily vanishing).
The coordinates need not be global coordinates: the map to affine space
is required to be formally smooth (formally étale for a full chart).
-/

section
noncomputable section

open scoped TensorProduct
open scoped KaehlerDifferential

namespace RingHom

variable {R A : Type*} [CommRing R] [CommRing A] {ι : Type*}

/-- Relative dimension, for formally smooth essentially finite type maps to a local ring.
Only intended in settings with a well-defined rank. -/
def rdim (f : R →+* A) : ℕ :=
  letI := f.toAlgebra
  Module.finrank A Ω[A⁄R]

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothness and coordinates on schemes: basics

Local algebra of `FPAt`, `SmoothAt`, `Coord`, `EtaleAt`, `Chart`.
Global smoothness (resp. étaleness) iff smoothness
(resp. étaleness) at all points. See also the `eventually` and
`nhds` lemmas for `SmoothAt` and `EtaleAt`; these identify the
former with the usual Zariski-locally-defined smooth/étale loci.

For composition, the scheme morphisms are taken in diagrammatic
order; the sum-type coordinates are listed as in the ring case,
i.e. coordinates pulled back from the base come first.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Scheme.Hom

variable {x : X}

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}

variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

section affine

variable {U : Y.Opens} {V : X.Opens}

lemma exists_affine_pair_nhds (f : X ⟶ Y) (x : X) :
    ∃ (U : Y.Opens) (V : X.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧
      V ≤ f ⁻¹ᵁ U ∧ x ∈ V := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ f ⁻¹ᵁ U from hx)
  exact ⟨U, V, hU, hV, e, hxV⟩

end affine

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingTangentDefs
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative tangent vectors for rings

A spelling of `Derivation` with explicit ring maps. Works at arbitrary
ring-valued points. We'll use it in particular on stalks.
-/

section
noncomputable section

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]

/-- The `k`-module of relative tangent vectors for `f` at `x`. -/
def Tangent (f : R →+* A) (x : A →+* k) :=
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  Derivation R A k

namespace Tangent

variable {f : R →+* A} {x : A →+* k}

instance instFunLike : FunLike (f.Tangent x) A k := by unfold Tangent; infer_instance
instance instAddMonoidHomClass : AddMonoidHomClass (f.Tangent x) A k := by unfold Tangent; infer_instance
instance instAddCommGroup : AddCommGroup (f.Tangent x) := by unfold Tangent; infer_instance
instance instModule : Module k (f.Tangent x) := by
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  change Module k (Derivation R A k)
  infer_instance

@[ext]
lemma ext {u v : f.Tangent x} (h : ∀ a, u a = v a) : u = v :=
  DFunLike.ext _ _ h

variable (v w : f.Tangent x)

@[simp] lemma zero_apply (a : A) : (0 : f.Tangent x) a = 0 := rfl
@[simp] lemma add_apply (a : A) : (v + w) a = v a + w a := rfl
@[simp] lemma neg_apply (a : A) : (-v) a = -v a := rfl
@[simp] lemma sub_apply (a : A) : (v - w) a = v a - w a := rfl
@[simp] lemma smul_apply (c : k) (a : A) : (c • v) a = c * v a := rfl

@[simp]
lemma base (r : R) : v (f r) = 0 := by
  let := f.toAlgebra
  let := x.toAlgebra
  let := (x.comp f).toAlgebra
  change Derivation R A k at v
  exact Derivation.map_algebraMap v r

lemma leibniz (a b : A) : v (a * b) = x a * v b + x b * v a := by
  let := f.toAlgebra
  let := x.toAlgebra
  let := (x.comp f).toAlgebra
  change Derivation R A k at v
  exact Derivation.leibniz v a b

@[simp]
lemma one : v 1 = 0 := by simpa using v.base 1

def mk (g : A → k) (add : ∀ a b, g (a + b) = g a + g b)
    (mul : ∀ a b, g (a * b) = x a * g b + x b * g a) (base : ∀ r, g (f r) = 0) :
    f.Tangent x := by
  letI := f.toAlgebra
  letI := x.toAlgebra
  letI := (x.comp f).toAlgebra
  change Derivation R A k
  exact
    { toFun := g
      map_add' := add
      map_smul' := fun r a ↦ show g (f r * a) = x (f r) * g a by
        rw [mul, base, mul_zero, add_zero]
      leibniz' := mul
      map_one_eq_zero' := show g 1 = 0 by simpa using base 1 }

@[simp]
lemma mk_apply (g add mul base) (a : A) : (mk g add mul base : f.Tangent x) a = g a := rfl

def eval (a : A) : f.Tangent x →ₗ[k] k where
  toFun v := v a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma eval_apply (a : A) : eval a v = v a := rfl

variable (f x) in
def evalPi {ι : Type*} (z : ι → A) : f.Tangent x →ₗ[k] (ι → k) where
  toFun v i := v (z i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma evalPi_apply {ι : Type*} (z : ι → A) (i : ι) : evalPi f x z v i = v (z i) := rfl

@[simp]
lemma sum_apply {ι : Type*} (s : Finset ι) (g : ι → f.Tangent x) (a : A) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a :=
  map_sum (eval a) _ _

section

variable [Algebra R A] [Algebra A k] [Algebra R k] [IsScalarTower R A k]

variable (R A k) in
def derivationEquiv :
    (algebraMap R A).Tangent (algebraMap A k) ≃ₗ[k] Derivation R A k where
  toFun v :=
    { toFun := v
      map_add' := map_add v
      map_smul' := fun r a ↦ by
        rw [Algebra.smul_def, leibniz, base, mul_zero, add_zero]
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R A k]
      leibniz' := fun a b ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]; exact v.leibniz ..
      map_one_eq_zero' := v.one }
  invFun D := mk D (map_add D)
    (fun a b ↦ by simpa only [Algebra.smul_def] using D.leibniz a b) D.map_algebraMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma derivationEquiv_apply (v) (a : A) : derivationEquiv R A k v a = v a := rfl

@[simp]
lemma derivationEquiv_symm_apply (D) (a : A) : (derivationEquiv R A k).symm D a = D a := rfl

end

variable {ℓ : Type*} [CommRing ℓ]

/-- Map tangent vectors along change of coefficients. -/
def map (e : k →+* ℓ) : f.Tangent x →ₛₗ[e] f.Tangent (e.comp x) where
  toFun v := mk (e ∘ v) (by simp) (by simp [leibniz]) (by simp)
  map_add' u v := ext fun a ↦ map_add e (u a) (v a)
  map_smul' c u := ext fun a ↦ map_mul e c (u a)

@[simp]
lemma map_apply (e : k →+* ℓ) (a : A) : map e v a = e (v a) := rfl

variable {S B : Type*} [CommRing S] [CommRing B] {g : S →+* B} {y : B →+* k}

/-- Functoriality under morphisms. -/
def push (a : S →+* R) (b : B →+* A) (h : b.comp g = f.comp a)
    (he : x.comp b = y) : f.Tangent x →ₗ[k] g.Tangent y where
  toFun v := mk (v ∘ b) (by simp) (by simp [leibniz, ← he]) (fun s ↦ by
    change v (b (g s)) = _
    rw [show b (g s) = f (a s) from RingHom.congr_fun h _, base])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma push_apply (a b) (h) (he) (c : B) :
    push (g := g) (y := y) a b h he v c = v (b c) := rfl

end RingHom.Tangent
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingTangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two descriptions of relative tangent vectors

Lifts to dual numbers, and the dual of the module of differentials
at the given point. Consequences including finite dimensionality and
compatibility with field extension in the essentially finite type case.
-/

section
noncomputable section

open Function

variable {R A k ℓ : Type*} [CommRing R] [CommRing A] [CommRing k] [CommRing ℓ]

section dualNumbers

open scoped DualNumber
open TrivSqZeroExt

namespace DualNumber

/-- Reduction modulo ε. -/
def red (k : Type*) [CommRing k] : k[ε] →+* k :=
  (fstHom k k k).toRingHom

@[simp] lemma red_algebraMap (a : k) : red k (algebraMap k k[ε] a) = a :=
  (fstHom k k k).commutes _

lemma red_surjective : Surjective (red k) :=
  fun x ↦ ⟨_, red_algebraMap x⟩

lemma red_nilpotent : IsNilpotent (RingHom.ker (red k)) :=
  ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩

def mapCoeff (e : k →+* ℓ) : k[ε] →+* ℓ[ε] where
  toFun a := ⟨e (fst a), e (snd a)⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp <;> rfl

@[simp] lemma fst_mapCoeff (e : k →+* ℓ) (a : k[ε]) :
    fst (mapCoeff e a) = e (fst a) := rfl
@[simp] lemma snd_mapCoeff (e : k →+* ℓ) (a : k[ε]) :
    snd (mapCoeff e a) = e (snd a) := rfl

@[simp] lemma fst_self_algebraMap (a : k) : fst (algebraMap k k[ε] a) = a := rfl
@[simp] lemma snd_self_algebraMap (a : k) : snd (algebraMap k k[ε] a) = 0 := rfl

end DualNumber

namespace RingHom

variable {f : R →+* A} {x : A →+* k}

namespace Tangent

/-- The dual-numbers lift associated to a tangent vector. -/
def dualHom (v : f.Tangent x) : A →+* k[ε] where
  toFun a := ⟨x a, v a⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · exact map_mul x a b
    · change v (a * b) = x a * v b + v a * x b
      rw [leibniz, mul_comm (v a)]

variable (v : f.Tangent x)

@[simp] lemma fst_dualHom (a : A) : TrivSqZeroExt.fst (v.dualHom a) = x a := rfl
@[simp] lemma snd_dualHom (a : A) : TrivSqZeroExt.snd (v.dualHom a) = v a := rfl

lemma red_comp_dualHom : (DualNumber.red k).comp v.dualHom = x := RingHom.ext fun _ ↦ rfl

lemma dualHom_comp : v.dualHom.comp f = (algebraMap k _).comp (x.comp f) := by
  ext <;> simp

lemma dualHom_injective : Injective (dualHom : f.Tangent x → _) :=
  fun _ _ h ↦ ext fun a ↦ congrArg TrivSqZeroExt.snd (RingHom.congr_fun h a)

lemma exists_dualHom (g : A →+* k[ε]) (hg : (DualNumber.red k).comp g = x)
    (h : g.comp f = (algebraMap k _).comp (x.comp f)) :
    ∃ v : f.Tangent x, v.dualHom = g := by
  have h1 (a) : TrivSqZeroExt.fst (g a) = x a := RingHom.congr_fun hg _
  have h2 (r) : g (f r) = algebraMap k _ (x (f r)) := RingHom.congr_fun h _
  refine ⟨mk (fun a ↦ TrivSqZeroExt.snd (g a)) (by simp) (by simp [h1, mul_comm]) (by simp [h2]), ?_⟩
  ext <;> simp [h1]

end Tangent

end RingHom

end dualNumbers

open scoped KaehlerDifferential TensorProduct
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingCriterion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Differential criteria for formal coordinates

Partial coordinates (over a formally smooth map) iff the differentials are
split independent; full charts iff basis. In particular existence of
charts in the essentially finite type smooth local case.
-/

section
noncomputable section

open Function KaehlerDifferential
open scoped TensorProduct

universe u v w

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  {ι κ : Type*} {f : R →+* A} {z : ι → A}

namespace RingHom
open Module

section Local

variable [IsLocalRing A]

open IsLocalRing
local notation "k" => ResidueField A

variable [Algebra R A] [Algebra.EssFiniteType R A]
    {K : Type*} [Field K] [Algebra A K] [IsLocalHom (algebraMap A K)]

/-- Nakayama in dual form. -/
lemma _root_.IsLocalRing.span_eq_top_of_dual_field {M : Type*}
    [AddCommGroup M] [Module A M] [Module.Finite A M] {v : ι → M}
    (h : ∀ l : M →ₗ[A] K, (∀ i, l (v i) = 0) → l = 0) :
    Submodule.span A (Set.range v) = ⊤ := by
  let N := Submodule.span A (Set.range v)
  rw [← Submodule.Quotient.subsingleton_iff, ← subsingleton_tensorProduct (R := A)]
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨x, rfl⟩ := ((TensorProduct.mk_surjective A (M ⧸ N) k
    Ideal.Quotient.mk_surjective).comp N.mkQ_surjective) x
  let b := Free.chooseBasis k (k ⊗[A] (M ⧸ N))
  apply b.repr.injective
  ext j
  let e : k →ₐ[A] K := ⟨ResidueField.lift (algebraMap A K), fun _ => rfl⟩
  have he := h (e.toLinearMap ∘ₗ ((b.coord j).restrictScalars A) ∘ₗ
    TensorProduct.mk A k _ 1 ∘ₗ N.mkQ) (fun i => by
      have : N.mkQ (v i) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr
        (Submodule.subset_span ⟨i, rfl⟩)
      simp only [LinearMap.comp_apply, this, map_zero])
  rw [map_zero, Finsupp.zero_apply]
  apply e.injective
  rw [map_zero]
  exact LinearMap.congr_fun he x

end Local

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Closed
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closed immersions and smooth coordinates

A closed immersion between smooth schemes is locally cut out by coordinates;
the number of these is the relative codimension computed from `rdim`.
Any generating family of this size is again a coordinate system.

In particular `f.SmoothIdeal I` is equivalent to smoothness of the
associated closed subscheme together with smoothness of the ambient at all
points on the support.

Also, finite presentation for a closed immersion is equivalent to FG
for the ideal.
-/

section
noncomputable section

open CategoryTheory Topology
namespace AlgebraicGeometry.Scheme

universe u

variable {Z X S : Scheme.{u}} {f : X ⟶ S}

namespace Hom

open IdealSheafData

section FP

variable {i : Z ⟶ X} [IsClosedImmersion i]

lemma fp_iff_fg {R T : Type*} [CommRing R] [CommRing T] (p : R →+* T)
    (hp : Function.Surjective p) : p.FinitePresentation ↔ (RingHom.ker p).FG := by
  refine ⟨fun h => ?_, RingHom.FinitePresentation.of_surjective _ hp⟩
  algebraize [p]
  exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R T) hp

lemma refine_affine {x : X} {P : X → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ y ∈ U.1, P y := by
  obtain ⟨t, ht, op, hx⟩ := mem_nhds_iff.mp h
  obtain ⟨U, hU, hx', hu⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨t,op⟩) hx
  exact ⟨⟨U,hU⟩, hx', fun _ hy => ht (hu hy)⟩

end FP
end Hom

variable {ι κ : Type*} {x : X}

namespace Hom
open IdealSheafData

variable {D : ι → X.IdealSheafData} {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}

lemma mem_support_image : i z ∈ i.ker.support :=
  i.support_ker.ge (subset_closure ⟨z,rfl⟩)

end Hom
end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Dim
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative dimension of blowup in smooth setting -/

section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

universe u

variable {X Y E S : Scheme.{u}} {f : X ⟶ S} {p : Y ⟶ X} {I : X.IdealSheafData}

lemma range_sum {ι κ R : Type*} (a : ι → R) (b : κ → R) :
    Set.range (fun i : Set.range Sum.inl => Sum.elim a b i.val) = Set.range a := by
  ext x
  constructor
  · rintro ⟨⟨_,i,rfl⟩, rfl⟩; exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨⟨_,i,rfl⟩,rfl⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Line
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective Cartier ideals to line bundles -/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

open OAI.NumberTheory.Transcendence

variable {X : Scheme.{0}} {I : X.IdealSheafData}

section

variable {A : Type*} [CommRing A] {a b : A}

lemma span_le_mul_iff (ha : a ∈ A⁰) :
    Ideal.span {a} ≤ Ideal.span {a * b} ↔ IsUnit b := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change a ∈ Ideal.span {a * b} ↔ _
  rw [Ideal.mem_span_singleton, isUnit_iff_exists_inv]
  exact exists_congr fun c ↦ by
    rw [mul_assoc]
    conv_rhs => rw [← mul_cancel_left_mem_nonZeroDivisors ha, mul_one]
    exact eq_comm

lemma exists_unit_of_span_eq (ha : a ∈ A⁰) (h : Ideal.span {a} = Ideal.span {b}) :
    ∃ u, IsUnit u ∧ u * a = b := by
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp
    (h.ge (Ideal.subset_span (Set.mem_singleton b)))
  exact ⟨c, (span_le_mul_iff ha).mp h.le, mul_comm ..⟩

end

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Colon
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideal quotients -/

section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Colon with denominator an ideal. -/
def quotBy (I J : Ideal R) : Ideal R := I.colon J

variable {I J K : Ideal R}

lemma mem_quotBy {a : R} : a ∈ I.quotBy J ↔ ∀ b ∈ J, a * b ∈ I :=
  Submodule.mem_colon

lemma mem_quotBy_span_singleton {a b : R} :
    a ∈ I.quotBy (span {b}) ↔ a * b ∈ I :=
  mem_colon_span_singleton

lemma le_quotBy_iff : K ≤ I.quotBy J ↔ K * J ≤ I :=
  ⟨fun h ↦ mul_le.mpr fun _ ha _ hb ↦ mem_quotBy.mp (h ha) _ hb,
   fun h _ ha ↦ mem_quotBy.mpr fun _ hb ↦ h (mul_mem_mul ha hb)⟩

variable (I J K)

lemma quotBy_sup : I.quotBy (J ⊔ K) = I.quotBy J ⊓ I.quotBy K :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_quotBy_iff, mul_sup, sup_le_iff,
    le_inf_iff, le_quotBy_iff, le_quotBy_iff]

lemma bot_quotBy_span_eq_bot (x : R) :
    (⊥ : Ideal R).quotBy (span {x}) = ⊥ ↔ x ∈ R⁰ := by
  rw [← le_bot_iff, mem_nonZeroDivisors_iff_right]
  exact ⟨fun h _ e ↦ h (mem_quotBy_span_singleton.mpr e),
    fun h _ e ↦ h _ (mem_quotBy_span_singleton.mp e)⟩

lemma _root_.IsLocalization.map_quotBy (M : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization M A] (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    (I.quotBy J).map (algebraMap R A) =
      (I.map (algebraMap R A)).quotBy (J.map (algebraMap R A)) := by
  induction J, hJ using Submodule.fg_induction with
  | singleton x =>
    change (I.quotBy (span {x})).map _ = (I.map _).quotBy ((span {x}).map _)
    rw [Ideal.map_span, Set.image_singleton]
    apply (Function.LeftInverse.injective (IsLocalization.map_under M A))
    ext y
    rw [mem_under, mem_under, mem_quotBy_span_singleton, ← map_mul,
      IsLocalization.algebraMap_mem_map_algebraMap_iff M,
      IsLocalization.algebraMap_mem_map_algebraMap_iff M]
    simp only [mem_quotBy_span_singleton, mul_assoc]
  | sup J₁ J₂ _ _ ih₁ ih₂ =>
    rw [Ideal.map_sup, quotBy_sup, quotBy_sup, IsLocalization.map_inf M, ih₁, ih₂]

end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {x : X}

/-- Ideal quotient (in quasi-coherent ideals); agrees stalkwise when the denominator is FG. -/
def quotBy (I J : X.IdealSheafData) : X.IdealSheafData :=
  ⨆ K : {K // K * J ≤ I}, K.val

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Proper
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projective embeddings of blowups

If sections of some line bundle generate a center, the corresponding
map of the blowup into relative projective space is a closed immersion.
We argue by identifying the scheme-theoretic image: the incidence equations
descend to the image, implying that the center pulls back to a locally
principal ideal; a schematic density argument using the annihilator of this
ideal then shows it's Cartier.

Consequently blowups with finite-type center are proper. -/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

variable {T U : Scheme.{0}}

namespace AlgebraicGeometry

open Scheme IdealSheafData

variable {ι : Type}

lemma ker_toImage {X Y : Scheme.{0}} (f : X ⟶ Y) : f.toImage.ker = ⊥ := by
  have ke : f.imageι.ker = f.ker := f.ker.ker_subschemeι
  let i := f.toImage.imageι
  have le : (i ≫ f.imageι).ker ≤ f.imageι.ker := by
    rw [ke]
    have e : f.toImage.toImage ≫ i ≫ f.imageι = f := by simp [i]
    exact (map_bot _).ge.trans (((map_gc _).monotone_u bot_le).trans
      ((Hom.ker_comp _ _).ge.trans (congrArg Hom.ker e).le))
  let a := IsClosedImmersion.lift _ _ le
  have e : a ≫ i = 𝟙 _ := by
    rw [← cancel_mono f.imageι, Category.assoc, Category.id_comp]
    exact IsClosedImmersion.lift_fac ..
  apply le_bot_iff.mp
  have ei : i.ker = f.toImage.ker := f.toImage.ker.ker_subschemeι
  rw [← ei, ← map_bot i]
  exact ((map_gc _).monotone_u bot_le).trans
    ((Hom.ker_comp a i).ge.trans (by rw [e, ← map_bot, IdealSheafData.map_id]))

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Basic
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concrete cochain complexes

This is a lightweight interface to ℤ-graded cochain complexes of abelian groups.
See the Mathlib bridge for compatibility with `CochainComplex` in Mathlib.
We represent them concretely to permit
* mixed-universe maps (e.g., between Godement resolutions resized to
  different universes),
* explicit cycle manipulations with low defeq overhead through many
  iterated complexes, cones, pushforwards and changes of scalars.

`d` is indexed by *both* degrees, and an equality rather than a support
condition; this convention is used throughout `OAI.NumberTheory.Transcendence.Cx`.

`X ⟶ₖ Y` is a cochain map; `X ⟶ Y` is available too (definitionally
the same) if universes align. Compositions are `g.comp f` (`f ≫ g`
also for aligned universes). `ext` for maps gives element-wise goals.

`X.Cycle`, `X.Bdry` are cocycle and coboundary predicates.
`X.H i` is the cohomology group (opaque API). Use `X.cl x` for the
class of a cocycle `x` (function totalized to permit rewriting).
For a cochain map `f` use `f.H i` for the induced map on cohomology;
`f.Qiso` says it's a quasi-isomorphism.
Given `a : X.H i` use `obtain ⟨x, hx, rfl⟩ := X.cl_surj a`.
`apply Cx.H_ext; intro x hx; simp [hx]` tests equality of two maps
from cohomology on such classes and simplifies (provide known
cocycles `hx` as simp arguments).
-/

section

open CategoryTheory

universe u v w u'

namespace OAI.NumberTheory.Transcendence

/-- A cochain complex of abelian groups. -/
structure Cx where
  /-- Terms. -/
  E : ℤ → AddCommGrpCat.{u}
  /-- Differential. -/
  d {i j} (h : i + 1 = j) : E i →+ E j
  /-- d² = 0. -/
  d_d {i j k} (h : i + 1 = j) (g : j + 1 = k) (x : E i) : d g (d h x) = 0

attribute [simp] Cx.d_d

/-- A cochain map, possibly between universes. -/
structure Cx.Hom (X : Cx.{u}) (Y : Cx.{v}) where
  /-- Component maps. -/
  f (i : ℤ) : X.E i →+ Y.E i
  /-- Commutation with d. -/
  comm {i j} (h : i + 1 = j) (x : X.E i) : Y.d h (f i x) = f j (X.d h x)

scoped infixr:10 " ⟶ₖ " => Cx.Hom

attribute [simp] Cx.Hom.comm

namespace Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}

namespace Hom

lemma f_injective : Function.Injective (f : (X ⟶ₖ Y) → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext]
lemma ext {f g : X ⟶ₖ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  f_injective (funext fun i => AddMonoidHom.ext (h i))

@[implicit_reducible] def id (X : Cx) : X ⟶ₖ X where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl

def comp (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) : X ⟶ₖ Z where
  f i := (g.f i).comp (f.f i)
  comm _ _ := by simp

@[simp] lemma id_f (i : ℤ) : (id X).f i = AddMonoidHom.id _ := rfl

@[simp] lemma comp_f (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) (i : ℤ) :
    (g.comp f).f i = (g.f i).comp (f.f i) := rfl

@[simp] lemma id_comp (f : X ⟶ₖ Y) : (id Y).comp f = f := rfl
@[simp] lemma comp_id (f : X ⟶ₖ Y) : f.comp (id X) = f := rfl
lemma comp_assoc (h : Z ⟶ₖ W) (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance instZero : Zero (X ⟶ₖ Y) := ⟨⟨0, by simp⟩⟩
instance instAdd : Add (X ⟶ₖ Y) := ⟨fun f g => ⟨f.f + g.f, by simp⟩⟩
instance instNeg : Neg (X ⟶ₖ Y) := ⟨fun f => ⟨-f.f, by simp⟩⟩
instance instSub : Sub (X ⟶ₖ Y) := ⟨fun f g => ⟨f.f - g.f, by simp⟩⟩
instance instSMulNat : SMul ℕ (X ⟶ₖ Y) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩
instance instSMulInt : SMul ℤ (X ⟶ₖ Y) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩

instance instAddCommGroup : AddCommGroup (X ⟶ₖ Y) :=
  Function.Injective.addCommGroup f f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_f (i : ℤ) : (0 : X ⟶ₖ Y).f i = 0 := rfl
@[simp] lemma add_f (f g : X ⟶ₖ Y) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : X ⟶ₖ Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : X ⟶ₖ Y) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : X ⟶ₖ Y) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : X ⟶ₖ Y) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl

@[simp] lemma comp_zero (g : Y ⟶ₖ Z) : g.comp (0 : X ⟶ₖ Y) = 0 := by ext; simp
@[simp] lemma zero_comp (f : X ⟶ₖ Y) : (0 : Y ⟶ₖ Z).comp f = 0 := by ext; simp
lemma add_comp (g h : Y ⟶ₖ Z) (f : X ⟶ₖ Y) :
    (g + h).comp f = g.comp f + h.comp f := by ext; simp
lemma comp_add (g : Y ⟶ₖ Z) (f h : X ⟶ₖ Y) :
    g.comp (f + h) = g.comp f + g.comp h := by ext; simp

end Hom

instance instCategory : Category.{u} Cx.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance instPreadditive : Preadditive Cx where
  homGroup _ _ := Hom.instAddCommGroup
  add_comp _ _ _ f g h := h.comp_add f g
  comp_add _ _ _ f g h := g.add_comp h f

@[simp] lemma id_f (i : ℤ) : Hom.f (𝟙 X) i = AddMonoidHom.id _ := rfl

@[simp] lemma comp_f {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).f i = (g.f i).comp (f.f i) := rfl

lemma comp_eq {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = g.comp f := rfl

section
variable {Y : Cx.{u}}

@[ext]
lemma cat_ext {f g : X ⟶ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  Hom.ext h

-- Syntactic variants of simp lemmas; allow `X ⟶ₖ Y` or `X ⟶ Y`.
@[simp] lemma zero_f (i : ℤ) : (0 : X ⟶ Y).f i = 0 := rfl
@[simp] lemma add_f (f g : X ⟶ Y) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : X ⟶ Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : X ⟶ Y) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl

end

variable {i j k : ℤ}

/-- Cocycles in `X.E i`. -/
def Cycle (X : Cx) (x : X.E i) : Prop := X.d rfl x = 0
/-- Coboundaries in `X.E i`. -/
def Bdry (X : Cx) (x : X.E i) : Prop :=
  ∃ y, X.d (sub_add_cancel i 1) y = x

lemma cycle_iff (h : i + 1 = j) (x : X.E i) : X.Cycle x ↔ X.d h x = 0 := by subst j; rfl

lemma bdry_iff (h : i + 1 = j) (x : X.E j) : X.Bdry x ↔ ∃ y, X.d h y = x := by
  obtain rfl : i = j - 1 := by omega
  rfl

lemma Cycle.d_zero {x : X.E i} (hx : X.Cycle x) (h : i + 1 = j) : X.d h x = 0 :=
  (cycle_iff h x).mp hx

lemma Bdry.cycle {x : X.E i} (hx : X.Bdry x) : X.Cycle x := by
  rcases hx with ⟨y, rfl⟩; exact d_d ..

@[simp] lemma bdry_d (h : i + 1 = j) (x : X.E i) : X.Bdry (X.d h x) :=
  (bdry_iff h _).mpr ⟨_, rfl⟩
@[simp] lemma cycle_d (h : i + 1 = j) (x : X.E i) : X.Cycle (X.d h x) :=
  d_d ..

def cycles (X : Cx) (i : ℤ) : AddSubgroup (X.E i) := (X.d rfl).ker
def boundaries (X : Cx) (i : ℤ) : AddSubgroup (X.E i) :=
  (X.d (sub_add_cancel i 1)).range

@[simp] lemma mem_cycles (x : X.E i) : x ∈ X.cycles i ↔ X.Cycle x := Iff.rfl
@[simp] lemma mem_boundaries (x : X.E i) : x ∈ X.boundaries i ↔ X.Bdry x := Iff.rfl

section
variable {x y : X.E i}

@[simp] lemma cycle_zero : X.Cycle (0 : X.E i) := (X.cycles i).zero_mem

lemma Cycle.add (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x + y) := (X.cycles i).add_mem hx hy
lemma Cycle.sub (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x - y) := (X.cycles i).sub_mem hx hy
lemma Cycle.neg (hx : X.Cycle x) : X.Cycle (-x) := (X.cycles i).neg_mem hx
lemma Cycle.zsmul (hx : X.Cycle x) (n : ℤ) : X.Cycle (n • x) := (X.cycles i).zsmul_mem hx n

@[simp] lemma bdry_zero : X.Bdry (0 : X.E i) := (X.boundaries i).zero_mem

lemma Cycle.map (hx : X.Cycle x) (f : X ⟶ₖ Y) : Y.Cycle (f.f i x) := by
  unfold Cycle; rw [f.comm, hx.d_zero, map_zero]

lemma Bdry.map (hx : X.Bdry x) (f : X ⟶ₖ Y) : Y.Bdry (f.f i x) := by
  obtain ⟨z, rfl⟩ := hx
  rw [← f.comm]
  exact bdry_d ..

end

end Cx
end OAI.NumberTheory.Transcendence

end

section
noncomputable section

open CategoryTheory
universe u v w u'

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
  {i j k : ℤ}

/-!
Implementation trick: keep H mostly opaque, for efficiency across many
layers of nested objects, but ensure `n •` with n : ℤ is definitionally
action by `n • id` (to avoid Module ℤ diamonds later).
The HCore names are internal.
-/
namespace HCore

def Ty (X : Cx) (i : ℤ) : Type _ :=
  X.cycles i ⧸ ((X.boundaries i).comap (X.cycles i).subtype)

@[implicit_reducible] def grp (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) := by
  unfold Ty
  infer_instance

attribute [local instance] grp

def map (f : X ⟶ₖ Y) (i : ℤ) : Ty X i →+ Ty Y i :=
  QuotientAddGroup.map _ _
    (((f.f i).comp (X.cycles i).subtype).codRestrict (Y.cycles i)
      (fun x => Cycle.map x.2 f))
    (fun _ hx => Bdry.map hx f)

lemma compat (n : ℤ) (a : Ty X i) : map (n • Hom.id X) i a = n • a := by rfl

@[expose, implicit_reducible] def reset {A : Type*} [g : AddCommGroup A]
    (f : ℤ → A → A) (eq : ∀ n a, f n a = n • a) : AddCommGroup A :=
  { g with
    zsmul := f
    zsmul_zero' := by
      intro a
      change f 0 a = 0
      rw [eq]
      exact SubNegMonoid.zsmul_zero' a
    zsmul_succ' := by
      intro n a
      change f n.succ a = f n a + a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_succ' n a
    zsmul_neg' := by
      intro n a
      change f (Int.negSucc n) a = -f n.succ a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_neg' n a }

@[expose, implicit_reducible] def group (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) :=
  reset (fun n a => map (n • Hom.id X) i a) compat

end HCore

/-- Cohomology group (concrete cycles modulo boundaries). -/
@[expose, implicit_reducible] def H (X : Cx) (i : ℤ) : AddCommGrpCat :=
  @AddCommGrpCat.of (HCore.Ty X i) (HCore.group X i)

def cyclesCl (X : Cx) (i : ℤ) : X.cycles i →+ X.H i :=
  QuotientAddGroup.mk' _

/-- Class in cohomology, for cocycles. Off cocycles we put 0 by convention
(this default lets us rewrite the argument of `cl` without dependent rewrites). -/
def cl (X : Cx) (x : X.E i) : X.H i := by
  classical exact if hx : X.Cycle x then X.cyclesCl i ⟨x, hx⟩ else 0

-- Smooth `simp` side conditions involving Cycle.
attribute [simp] Cycle.map Cycle.add Cycle.sub Cycle.neg Cycle.zsmul

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Residue
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Residue points

Notation close to `Point.Local`, adapted to field-valued points.
`X.ptRes x` is the canonical point with values in `X.residueField x`.
`a.evalRes` is the map on residue fields for a field-valued point.

Also the `Sp` bridges: `Sp.osEquiv`, `Sp.resEquiv` for stalks and
residue fields of affines, compatible with `.ptOs` and `.ptRes`.
And field-of-definition criteria, including for pullbacks.

As with maps on stalks, when specifying the point in a dependent
expression such as the domain of `evalRes`, try the primed version
to avoid depending on defeq at non-default transparency.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {K L : Type u} [Field K] [Field L]
variable {R A : Type u} [CommRing R] [CommRing A]

namespace Scheme

namespace Hom

variable (f : X ⟶ Y)

/-- Induced residue field map. -/
def mapRes (x : X) : Y.residueField (f x) →+* X.residueField x :=
  (f.residueFieldMap x).hom

end Hom

end Scheme

open Scheme.pt

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Dimension
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dimension and transcendence degree for schemes

`Order.height x` is dimension of the closure, `Order.coheight x`
dimension of stalk; both in ℕ∞. `topologicalKrullDim X = Order.krullDim X`,
supremum of heights or coheights in `WithBot ℕ∞`.

For schemes locally of finite type over a field:

* height equals residual transcendence degree;
* height plus codimension in any larger irreducible subset
  equals height of that subset;
* finite dimension if quasi-compact.
-/

section

noncomputable section

open CategoryTheory

namespace RingHom

universe u

variable {R A : Type*} [CommRing R] [CommRing A]

def trdegENat (f : R →+* A) : ℕ∞ :=
  letI := f.toAlgebra
  (Algebra.trdeg R A).toENat

lemma trdegENat_algebraMap (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (algebraMap R A).trdegENat = (Algebra.trdeg R A).toENat := by
  unfold trdegENat
  rw [toAlgebra_algebraMap]

lemma trdegENat_comp {B : Type*} [CommRing B] [Nontrivial R] [NoZeroDivisors B]
    (f : R →+* A) (g : A →+* B) (hf : Function.Injective f) (hg : Function.Injective g) :
    (g.comp f).trdegENat = f.trdegENat + g.trdegENat := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have h := congrArg Cardinal.toENat (lift_trdeg_add_eq R A B)
  simpa [trdegENat] using h.symm

variable {K L M : Type*} [Field K] [Field L] [Field M]

lemma trdegENat_comp_field (f : K →+* L) (g : L →+* M) :
    (g.comp f).trdegENat = f.trdegENat + g.trdegENat :=
  trdegENat_comp f g f.injective g.injective

lemma trdegENat_of_finite [Nontrivial R] {f : R →+* A} (h : f.Finite) : f.trdegENat = 0 := by
  let := f.toAlgebra
  have : Module.Finite R A := h
  simp [trdegENat, trdeg_eq_zero]

lemma trdegENat_of_surjective [Nontrivial R] {f : R →+* A} (h : Function.Surjective f) :
    f.trdegENat = 0 :=
  trdegENat_of_finite (Finite.of_surjective f h)

end RingHom

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A : Type u} [CommRing A] {k : Type u} [Field k]

namespace Scheme

lemma topologicalKrullDim_eq (X : Scheme.{u}) :
    topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints

lemma height_le_dim (x : X) : (Order.height x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  rw [topologicalKrullDim_eq]
  exact Order.height_le_krullDim x

lemma coheight_le_dim (x : X) : (Order.coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  rw [topologicalKrullDim_eq]
  exact Order.coheight_le_krullDim x

namespace Hom

lemma le_iff_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] {x y : X} :
    f x ≤ f y ↔ x ≤ y :=
  f.isEmbedding.isInducing.specializes_iff

lemma lt_iff_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] {x y : X} :
    f x < f y ↔ x < y := by
  simp only [lt_iff_le_not_ge, f.le_iff_of_isPreimmersion]

lemma strictMono_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] : StrictMono f :=
  fun _ _ => f.lt_iff_of_isPreimmersion.mpr

lemma height_le_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] (x : X) :
    Order.height x ≤ Order.height (f x) :=
  Order.height_le_height_apply_of_strictMono _ f.strictMono_of_isPreimmersion _

lemma height_of_isClosedImmersion (f : X ⟶ Y) [IsClosedImmersion f] (x : X) :
    Order.height (f x) = Order.height x := by
  refine (Order.height_eq_of_strictMono f f.strictMono_of_isPreimmersion ?_ x).symm
  intro a b h
  obtain ⟨c,rfl⟩ := (show f a ⤳ b from h.le).mem_closed f.isClosedEmbedding.isClosed_range
    (Set.mem_range_self a)
  exact ⟨c, f.lt_iff_of_isPreimmersion.mp h, rfl⟩

end Hom

end Scheme

lemma Scheme.dim_eq_height {x : X} (hx : ∀ y, y ≤ x) :
    topologicalKrullDim X = Order.height x := by
  refine le_antisymm ?_ (Scheme.height_le_dim x)
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
  exact iSup_le fun y => WithBot.coe_le_coe.mpr (Order.height_mono (hx y))

open Scheme.IdealSheafData TopologicalSpace

namespace Scheme.IdealSheafData

instance instIsReducedSubschemeVanishingIdeal_solutions (s : Closeds X) : IsReduced (vanishingIdeal s).subscheme := by
  rw [IsReduced.iff_of_openCover _ (vanishingIdeal s).subschemeCover.openCover]
  intro U
  apply (affine_isReduced_iff _).mpr
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)

lemma integral_vanishingIdeal {s : Closeds X} (h : IsIrreducible (s : Set X)) :
    IsIntegral (vanishingIdeal s).subscheme := by
  have : IrreducibleSpace (vanishingIdeal s).subscheme := by
    change IrreducibleSpace ((vanishingIdeal s).support : Set X)
    rw [coe_support_vanishingIdeal]
    exact isIrreducible_iff_irreducibleSpace.mp h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

instance instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions (x : X) : IsIntegral (vanishingIdeal (Closeds.closure {x})).subscheme :=
  integral_vanishingIdeal isIrreducible_singleton.closure

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Multiplicity
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicities for ideal sheaves

Colength in a stalk; finite precisely at a point outside support or generic
in support (locally noetherian case). Generic points in support of an
effective Cartier divisor have codimension one.
-/

section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

open IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X}

namespace Hom

variable (i : Y ⟶ X) [IsClosedImmersion i]

lemma mem_support_ker (x : X) : x ∈ i.ker.support ↔ x ∈ Set.range i := by
  change x ∈ (i.ker.support : Set X) ↔ _
  rw [support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]

end Hom

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Decompose
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decomposing Cartier divisors

A Cartier divisor supported in a finite union of integral effective Cartier
divisors is a product of their powers, exponents given by colengths at the
generic points (assuming no repeats).
-/

section

open CategoryTheory TopologicalSpace
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X : Scheme.{u}} {I J K : X.IdealSheafData} {ι : Type*}
variable {D : ι → X.IdealSheafData}

lemma mem_support_prod {s : Finset ι} {x : X} :
    x ∈ (∏ i ∈ s, D i).support ↔ ∃ i ∈ s, x ∈ (D i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact not_false
  | insert i s hi ih => simp [hi, ← ih]; rfl

lemma le_iff_support [IsReduced J.subscheme] : I ≤ J ↔ J.support ≤ I.support := by
  refine ⟨fun h => support_antitone h, fun h => ?_⟩
  calc I ≤ J.subschemeι.ker := by
        rw [← comap_eq_bot_iff, ← support_eq_top_iff, support_comap]
        exact eq_top_iff.mpr fun x _ => h (J.range_subschemeι.le (Set.mem_range_self _))
       _ = J := ker_subschemeι _

lemma vanishingIdeal_support_of_reduced (J : X.IdealSheafData) [IsReduced J.subscheme] :
    vanishingIdeal J.support = J :=
  le_antisymm (le_iff_support.mpr (SetLike.coe_injective (coe_support_vanishingIdeal _)).ge)
    (le_support_iff_le_vanishingIdeal.mp le_rfl)

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Forms
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# De Rham complex

For `D : Diff P` this constructs the differential on the exterior algebra of
`D.Omega` extending `D.dx` and killing `D.dlog`.

* `D.cdga : CDGA`
* Total ring `D.Forms`; generators `D.of`, `D.Dx`, `D.Dlog`.
* Degree 0 and 1 generators `D.base`, `D.dx₁`, `D.dlog₁`.
* Functoriality: `Allows.map`.
* Universal property maps to other CDGAs: `IsMap.lift`, `hom_ext`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff
open GA

variable {A : Type*} [CommRing A] {P : Prelog A} (D : Diff P)

/-! ## Building the differential -/

abbrev rawGA := Exterior A D.Omega

def delta : A →+ D.rawGA.Piece 1 :=
  (Exterior.gen _ _).toLinearMap.toAddMonoidHom.comp D.dx

def tau (x : P.M) : D.rawGA.Piece 1 := Exterior.gen _ _ (D.dlog x)

lemma deriv0 : D.IsDeriv (Exterior.base A D.Omega).toRingHom D.delta D.tau :=
  D.isDeriv.map (Exterior.genSL _ _)

@[elab_as_elim]
lemma raw_induction {p : D.rawGA → Prop} (w : D.rawGA)
    (of : ∀ x, p (algebraMap A _ x)) (Dx : ∀ x, p (D.delta x)) (Dlog : ∀ x, p (D.tau x))
    (mul : ∀ x y, p x → p y → p (x*y)) (add : ∀ x y, p x → p y → p (x+y)) : p w := by
  refine Exterior.induction w of ?_ mul add
  intro m
  refine omega_induction m Dx Dlog ?_ ?_
  · intro _ _ h k; rw [map_add]; exact add _ _ h k
  · intro _ _ h; rw [map_smul, Algebra.smul_def]; exact mul _ _ (of _) h

end OAI.NumberTheory.Transcendence.Diff
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semilinear scalar extension

`OAI.NumberTheory.Transcendence.IsBC σ f`: the module map `f` (even just given as a function)
exhibits base change along the ring hom `σ`.

This is a thin wrapper around the usual `IsBaseChange` condition, to ease
work with *varying* ring maps (e.g., to target stalks, different embeddings
of a number field, etc.). There is no need for an `Algebra` instance, nor
an action of the smaller ring on the target. Compositions, extensionality,
lifts, etc., work without mentioning tensor products or restricted scalars.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct

universe u v w

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

/-- The function `f` exhibits base change along the ring hom `σ`.

We quantify over `Algebra` structures (of which of course there is exactly
one compatible with `σ`) simply to avoid imposing a particular
implementation of the structure. -/
structure IsBC (σ : R →+* S) (f : M → N) : Prop where
  exists_equiv : ∀ [Algebra R S], algebraMap R S = σ →
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ x, e (1 ⊗ₜ[R] x) = f x

namespace IsBC

variable {σ : R →+* S} {f : M → N}

section Algebra
variable [alg : Algebra R S]

theorem of_equiv (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ x, e (1 ⊗ₜ[R] x) = f x) :
    IsBC (algebraMap R S) f where
  exists_equiv := by
    intro alg' ha
    have : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
    subst alg'
    exact ⟨e, he⟩

/-- Canonical base-change equivalence. -/
def equiv (h : IsBC (algebraMap R S) f) : S ⊗[R] M ≃ₗ[S] N :=
  (h.exists_equiv rfl).choose

theorem equiv_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv (1 ⊗ₜ[R] x) = f x :=
  (h.exists_equiv rfl).choose_spec x

@[simp] theorem equiv_tmul (h : IsBC (algebraMap R S) f) (s : S) (x : M) :
    h.equiv (s ⊗ₜ[R] x) = s • f x := by
  rw [← h.equiv_apply, ← _root_.map_smul, smul_tmul', smul_eq_mul, mul_one]

variable [Module R N] [IsScalarTower R S N]

theorem isBaseChange {f : M →ₗ[R] N} (h : IsBC (algebraMap R S) f) :
    IsBaseChange S f :=
  IsBaseChange.of_equiv _ h.equiv_apply

theorem _root_.IsBaseChange.isBC {f : M →ₗ[R] N} (h : IsBaseChange S f) :
    IsBC (algebraMap R S) f :=
  of_equiv h.equiv (fun x => (h.equiv_tmul _ _).trans (one_smul S (f x)))

theorem iff_isBaseChange (f : M →ₗ[R] N) :
    IsBC (algebraMap R S) f ↔ IsBaseChange S f :=
  ⟨isBaseChange, IsBaseChange.isBC⟩

end Algebra

protected theorem map_add (h : IsBC σ f) (x y : M) : f (x + y) = f x + f y := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, ← he y, tmul_add, map_add]

protected theorem map_smul (h : IsBC σ f) (r : R) (x : M) :
    f (r • x) = σ r • f x := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul]
  rfl

/-- `f` as a semilinear map. -/
def linearMap (h : IsBC σ f) : M →ₛₗ[σ] N where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul

@[simp] theorem linearMap_apply (h : IsBC σ f) (x : M) : h.linearMap x = f x := rfl

/-- Induct on elements of the target, writing them as sums of s-multiples of f x. -/
@[elab_as_elim]
theorem induction (h : IsBC σ f) (motive : N → Prop)
    (smul : ∀ (s : S) x, motive (s • f x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (y : N) : motive y := by
  let := σ.toAlgebra
  have h' : IsBC (algebraMap R S) f := h
  obtain ⟨z, rfl⟩ := h'.equiv.surjective y
  induction z with
  | zero => rw [map_zero]; simpa using smul 0 (Classical.arbitrary _)
  | tmul s x => rw [equiv_tmul]; exact smul s x
  | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh

theorem span_range (h : IsBC σ f) :
    Submodule.span S (Set.range f) = ⊤ := by
  refine top_unique (fun y hy => ?_)
  clear hy
  induction y using h.induction with
  | smul s x => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add _ _ hu hv => exact Submodule.add_mem _ hu hv

theorem ext {P : Type*} [AddCommMonoid P] [Module T P]
    {τ : S →+* T} (h : IsBC σ f) {u v : N →ₛₗ[τ] P}
    (hEq : ∀ x, u (f x) = v (f x)) : u = v := by
  ext y
  induction y using h.induction with
  | smul => rw [u.map_smulₛₗ, v.map_smulₛₗ, hEq]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh]

section Lift
variable {P : Type*} [AddCommMonoid P] [Module S P]

theorem exists_lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    ∃ u : N →ₗ[S] P, ∀ x, u (f x) = g x := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := Module.compHom P σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  have : IsScalarTower R S P := IsScalarTower.of_compHom R S P
  let f' : M →ₗ[R] N := ⟨⟨f, h.map_add⟩, h.map_smul⟩
  let g' : M →ₗ[R] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  have bc : IsBaseChange S f' := isBaseChange (f := f') h
  exact ⟨bc.lift g', bc.lift_eq g'⟩

/-- Universal property: extend a semilinear map to a linear one. -/
def lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (h.exists_lift g).choose

@[simp] theorem lift_apply (h : IsBC σ f) (g : M →ₛₗ[σ] P) (x : M) :
    h.lift g (f x) = g x :=
  (h.exists_lift g).choose_spec x

end Lift

section LiftSemi
variable {P : Type*} [AddCommMonoid P] [Module T P]

theorem exists_liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) :
    ∃ u : N →ₛₗ[τ] P, ∀ x, u (f x) = g x := by
  let := Module.compHom P τ
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  obtain ⟨u, hu⟩ := h.exists_lift g'
  exact ⟨⟨⟨u, map_add u⟩, u.map_smulₛₗ⟩, hu⟩

/-- Universal property for semilinear lifts, allowing the codomain
to be a module over yet another ring. -/
def liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) : N →ₛₗ[τ] P :=
  (h.exists_liftₛₗ τ g).choose

@[simp] theorem liftₛₗ_apply (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) (x : M) :
    h.liftₛₗ τ g (f x) = g x :=
  (h.exists_liftₛₗ τ g).choose_spec x

end LiftSemi

/-- Check base change by the universal property against all S-modules in
a sufficiently large universe. -/
theorem of_lift_unique {S : Type u} [CommSemiring S] {σ : R →+* S}
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module S N] (f : M →ₛₗ[σ] N)
    (h : ∀ (P : Type (max u v w)) [AddCommMonoid P] [Module S P] (g : M →ₛₗ[σ] P),
      ∃! u : N →ₗ[S] P, ∀ x, u (f x) = g x) :
    IsBC σ f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let f' : M →ₗ[R] N := ⟨⟨f, map_add f⟩, f.map_smulₛₗ⟩
  change IsBC (algebraMap R S) f'
  apply IsBaseChange.isBC
  apply IsBaseChange.of_lift_unique
  intro P _ _ _ _ g
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, fun r x =>
    (g.map_smul r x).trans (IsScalarTower.algebraMap_smul S _ _).symm⟩
  obtain ⟨u, hu, huniq⟩ := h P g'
  exact ⟨u, LinearMap.ext hu, fun _ e => huniq _ (DFunLike.congr_fun e)⟩

theorem congr {g : M → N} {τ : R →+* S} (h : IsBC σ f) (e : σ = τ)
    (he : ∀ x, f x = g x) : IsBC τ g := by
  rw [← e, ← funext he]
  exact h

section Comp
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {τ : S →+* T}

theorem comp {g : N → P} (hg : IsBC τ g) (hf : IsBC σ f) :
    IsBC (τ.comp σ) (fun x => g (f x)) := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  let F : M →ₛₗ[τ.comp σ] P := hg.linearMap.comp hf.linearMap
  apply of_lift_unique F
  intro Q _ _ k
  obtain ⟨a, ha⟩ := hf.exists_liftₛₗ τ k
  obtain ⟨b, hb⟩ := hg.exists_lift a
  refine ⟨b, fun x => (hb (f x)).trans (ha x), fun c hc => ?_⟩
  refine hg.ext fun y => ?_
  have eq : c.comp hg.linearMap = a := hf.ext fun x => (hc x).trans (ha x).symm
  exact (DFunLike.congr_fun eq y).trans (hb y).symm

theorem of_comp (hf : IsBC σ f) (g : N →ₛₗ[τ] P)
    (h : IsBC (τ.comp σ) (fun x => g (f x))) : IsBC τ g := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  apply of_lift_unique
  intro Q _ _ k
  obtain ⟨a, ha⟩ := h.exists_lift (k.comp hf.linearMap)
  have e : a.comp g = k := hf.ext ha
  refine ⟨a, DFunLike.congr_fun e, fun b hb => ?_⟩
  exact h.ext fun x => (hb (f x)).trans (ha x).symm

theorem comp_iff (hf : IsBC σ f) (g : N →ₛₗ[τ] P) :
    IsBC (τ.comp σ) (fun x => g (f x)) ↔ IsBC τ g :=
  ⟨of_comp hf g, fun h => h.comp hf⟩

end Comp

theorem ringHom (σ : R →+* S) : IsBC σ σ := by
  let := σ.toAlgebra
  exact (IsBaseChange.linearMap R S).isBC

theorem tensor (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] :
    IsBC (algebraMap R S) (TensorProduct.mk R S M 1) :=
  (TensorProduct.isBaseChange R M S).isBC

theorem surjective (h : IsBC σ f) (hσ : Function.Surjective σ) :
    Function.Surjective f := by
  intro y
  induction y using h.induction with
  | smul s x => obtain ⟨r, rfl⟩ := hσ s; exact ⟨_, h.map_smul r x⟩
  | add _ _ ih jh =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨y, rfl⟩ := jh
    exact ⟨_, h.map_add x y⟩

theorem bijective (h : IsBC σ f) (hσ : Function.Bijective σ) :
    Function.Bijective f := by
  let e := RingEquiv.ofBijective σ hσ
  let τ := e.symm.toRingHom
  let g : M →ₛₗ[τ.comp σ] M := ⟨⟨id, fun _ _ => rfl⟩, fun r x =>
    congrArg (· • x) (e.symm_apply_apply r).symm⟩
  obtain ⟨u, hu⟩ := h.exists_liftₛₗ τ g
  have hu' : Function.LeftInverse u f := hu
  exact ⟨hu'.injective, h.surjective hσ.2⟩

theorem of_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Surjective σ)
    (hf : Function.Bijective f) : IsBC σ f := by
  apply of_lift_unique
  intro P _ _ g
  let e := Equiv.ofBijective f hf
  let u : N → P := fun y => g (e.symm y)
  have hu (x : M) : u (f x) = g x := congrArg g (e.symm_apply_apply x)
  let U : N →ₗ[S] P := {
    toFun := u
    map_add' := by
      rintro x y
      obtain ⟨x, rfl⟩ := hf.2 x
      obtain ⟨y, rfl⟩ := hf.2 y
      rw [← map_add, hu, hu, hu, map_add]
    map_smul' := by
      intro s y
      obtain ⟨r, rfl⟩ := hσ s
      obtain ⟨x, rfl⟩ := hf.2 y
      change u (σ r • f x) = σ r • u (f x)
      rw [← f.map_smulₛₗ, hu, hu, g.map_smulₛₗ]
  }
  refine ⟨U, hu, fun v hv => LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf.2 y
  exact (hv x).trans (hu x).symm

theorem iff_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Bijective σ) :
    IsBC σ f ↔ Function.Bijective f :=
  ⟨fun h => h.bijective hσ, of_bijective f hσ.2⟩

theorem iff_bijective_id {P : Type*} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P) :
    IsBC (RingHom.id R) f ↔ Function.Bijective f :=
  iff_bijective _ Function.bijective_id

/-- To test base change, compare to another instance. -/
theorem iff_lift_bijective {P : Type*} [AddCommMonoid P] [Module S P]
    (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    IsBC σ g ↔ Function.Bijective (h.lift g) := by
  rw [← iff_bijective_id, ← h.comp_iff]
  simp

end IsBC

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Pull
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pullback modules

We show existence of `IsBC` maps using the coaction construction.
In fact there is a module sheaf structure on *any* family of
base-changed modules. We get in particular `φ.pullMod N`, with
`φ.unitMod N` the `IsBC` map.

This also gives the converse universal property result: a universal
map is `IsBC`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

universe u v w

namespace RingSh.Map

/-- A choice of base-changed module. -/
structure BCModel {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (M : Type*) [AddCommGroup M] [Module R M] where
  carrier : Type w
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module S carrier]
  unitMap : M →ₛₗ[σ] carrier
  isBC : IsBC σ unitMap

attribute [instance] BCModel.instAddCommGroup BCModel.instModule

namespace BCModel

def tensor {R : Type*} {S : Type u} [CommRing R] [CommRing S]
    (σ : R →+* S) (M : Type v) [AddCommGroup M] [Module R M] :
    BCModel.{max u v} σ M :=
  letI := σ.toAlgebra
  have h : IsBC σ (TensorProduct.mk R S M 1) := IsBC.tensor R S M
  { carrier := TensorProduct R S M
    unitMap := h.linearMap
    isBC := h }

end BCModel

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Base-changing projective and quasi-projective morphisms -/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X Y S X' S' : Scheme.{0}}

section BaseChange

variable {f : X ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X} {b : S' ⟶ S}

lemma isPullback_prodLift_of_isPullback (sq : IsPullback a f' f b) (g : X ⟶ Y) :
    IsPullback a (prod.lift f' (a ≫ g)) (prod.lift f g) (prod.map b (𝟙 Y)) := by
  refine IsPullback.of_bot (v₂₁ := prod.fst) (v₂₂ := prod.fst) (h₃₁ := b) ?_ ?_ ?_
  · rw [prod.lift_fst, prod.lift_fst]; exact sq
  · ext <;> simp [sq.w]
  · refine IsPullback.of_right ?_ (prod.map_fst ..) (IsPullback.of_hasBinaryProduct' S Y).flip
    rw [prod.map_snd, Category.comp_id, terminal.comp_from]
    exact (IsPullback.of_hasBinaryProduct' S' Y).flip

end BaseChange

variable (f : X ⟶ Y) (g : Y ⟶ S)

lemma IsQuasiProjective.of_comp [QuasiSeparated g] [h : IsQuasiProjective (f ≫ g)] :
    IsQuasiProjective f where
  embedding := by
    obtain ⟨ι, _, u, hu⟩ := h.embedding
    have : IsImmersion (prod.lift f u ≫ prod.map g (𝟙 _)) := by
      convert hu using 1
      all_goals try with_reducible_and_instances rfl
      ext <;> simp
    exact ⟨ι, ‹_›, u, IsImmersion.of_comp _ (prod.map g (𝟙 _))⟩
  quasiCompact :=
    letI := h.quasiCompact
    QuasiCompact.of_comp f g

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Ample
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ample line bundles

Ample and globally generated are absolute notions; very ample is relative
to a base, and uses an immersion into a **finite trivial** projective space.

Basic properties, such as the characterization of ample: some power is the
pullback of O(1) by an **affine** morphism to projective space (in particular
X is separated). We also include the characterization of quasi-affineness by
ampleness of the trivial bundle.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {X Y Z S : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {ι : Type}

theorem finite_cover [CompactSpace X] (U : X → X.Opens)
    (h : ∀ x, x ∈ U x) : ∃ t : Finset X, ∀ x : X, ∃ i : t, x ∈ U i := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, h x⟩)
  refine ⟨t, fun x => ?_⟩
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, hx⟩

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Extension
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local-to-global extension lemma

On a qcqs open, suppose that on sufficiently small qc opens the restriction of
sections to the part lying in `D` is bijective after passing to the colimit over
"multiplication by f" (application of a fixed stalkwise family of transition
maps, possibly changing the sheaf between stages). Then the same holds globally.

Used with quasi-coherent modules and their twists by powers of a line bundle,
transition maps multiplication by a section of that line, and `D` its nonvanishing
set.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] {A : X → Type*}

theorem compactOpenInduction {U : Set X} (hc : IsCompact U)
    (p : Set X → Prop) (he : p ∅)
    (hu : ∀ V W : Set X, IsOpen V → IsOpen W → IsCompact V → IsCompact W →
      V ⊆ U → W ⊆ U → p V → p W → p (V ∪ W))
    (hl : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ U ∧ x ∈ V ∧ p V) : p U := by
  suffices ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ U ∧ p V ∧ U ⊆ V by
    obtain ⟨V, -, -, h₁, hp, h₂⟩ := this
    rwa [Set.Subset.antisymm h₂ h₁]
  refine hc.induction_on
    (p := fun T => ∃ V : Set X, IsOpen V ∧ IsCompact V ∧ V ⊆ U ∧ p V ∧ T ⊆ V)
    ⟨∅, isOpen_empty, isCompact_empty, Set.empty_subset _, he, le_rfl⟩
    ?_ ?_ ?_
  · rintro _ _ sub ⟨_, ho, h, hi, hp, hi'⟩
    exact ⟨_, ho, h, hi, hp, sub.trans hi'⟩
  · rintro _ _ ⟨_, o, c, i, hp, j⟩ ⟨_, o', c', i', hp', j'⟩
    exact ⟨_, o.union o', c.union c', Set.union_subset i i',
      hu _ _ o o' c c' i i' hp hp', Set.union_subset_union j j'⟩
  · intro x hx
    obtain ⟨V, o, c, i, m, hp⟩ := hl x hx
    exact ⟨V, mem_nhdsWithin_of_mem_nhds <| o.mem_nhds m, _, o, c, i, hp, le_rfl⟩

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Free
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free sheaf API

Maps from a free sheaf are regular iff their columns are regular.
We include a criterion for testing properties of germs on generators.
Then basic generator/presentation methods including changing universes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]
variable {x : X} {U : Set X} {ι κ ι' κ' : Type*}

namespace QC

variable {A P : Type*} [Semiring A] [AddCommMonoid P]

lemma free_ext {B : Type*} [Semiring B] [Module B P] {σ : A →+* B}
    {f g : (ι →₀ A) →ₛₗ[σ] P}
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) :
    f = g := by
  ext i
  exact h i

variable [Module A P]

lemma linearCombination_columns (f : (ι →₀ A) →ₗ[A] P) :
    Finsupp.linearCombination A (fun i ↦ f (Finsupp.single i 1)) = f :=
  free_ext fun _ ↦ by simp

lemma span_columns (f : (ι →₀ A) →ₗ[A] P) :
    Submodule.span A (Set.range (fun i ↦ f (Finsupp.single i 1))) = LinearMap.range f := by
  rw [← Finsupp.range_linearCombination, linearCombination_columns]

lemma span_columns_top {f : (ι →₀ A) →ₗ[A] P} (hf : Surjective f) :
    Submodule.span A (Set.range (fun i ↦ f (Finsupp.single i 1))) = ⊤ := by
  rwa [span_columns, LinearMap.range_eq_top]

lemma span_generators :
    Submodule.span A (Set.range (fun i : ι ↦ Finsupp.single i (1 : A))) = ⊤ :=
  span_columns_top (f := LinearMap.id) surjective_id

end QC

open QC

/-! ## Changing generator and relation sets -/

namespace QC

lemma exact_post_of_exact_pre {A B C D : Type*} [Zero D]
    {f : A → B} {p : B → C} {g : C → D}
    (hp : Surjective p) (h : Exact f (g ∘ p)) :
    Exact (p ∘ f) g := by
  rintro c
  constructor
  · obtain ⟨b, rfl⟩ := hp c
    intro e
    obtain ⟨a, rfl⟩ := (h b).mp e
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact h.apply_apply_eq_zero a

lemma surjective_lmapDomain (A : Type*) [Semiring A] {e : ι → κ} (h : Surjective e) :
    Surjective (Finsupp.lmapDomain A A e) :=
  Finsupp.mapDomain_surjective h

end QC

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_BaseChangeExact
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact sequences and scalar extension

Five lemma, cokernels and friends in terms of `IsBC`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IsBC

open Function TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]

section Algebra
variable [Algebra R S]

def extend (f : M₁ →ₛₗ[algebraMap R S] N₁) : S ⊗[R] M₁ →ₗ[S] N₁ :=
  (tensor R S M₁).lift f

theorem iff_extend (f : M₁ →ₛₗ[algebraMap R S] N₁) :
    IsBC (algebraMap R S) f ↔ Bijective (extend f) :=
  (tensor R S M₁).iff_lift_bijective f

theorem extend_square {i₁ : M₁ →ₛₗ[algebraMap R S] N₁}
    {i₂ : M₂ →ₛₗ[algebraMap R S] N₂}
    {f₁ : M₁ →ₗ[R] M₂} {g₁ : N₁ →ₗ[S] N₂} (comm : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) :
    g₁.comp (extend i₁) = (extend i₂).comp (f₁.baseChange S) := by
  apply (tensor R S M₁).ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mk_apply, LinearMap.baseChange_tmul]
  simpa only [extend, ← mk_apply, lift_apply] using comm x

end Algebra

variable {σ : R →+* S}

section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃) (f₃ : M₃ →ₗ[R] M₄) (f₄ : M₄ →ₗ[R] M₅)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃) (g₃ : N₃ →ₗ[S] N₄) (g₄ : N₄ →ₗ[S] N₅)
variable (i₁ : M₁ →ₛₗ[σ] N₁) (i₂ : M₂ →ₛₗ[σ] N₂) (i₃ : M₃ →ₛₗ[σ] N₃)
variable (i₄ : M₄ →ₛₗ[σ] N₄) (i₅ : M₅ →ₛₗ[σ] N₅)

theorem of_right_exact
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (su : Surjective f₂) (v : Exact g₁ g₂) (sv : Surjective g₂)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (lTensor_exact S u su) v
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂)
    (LinearMap.baseChange_surjective S su) sv

end

section Basis
variable {ι : Type*} {i : M₁ → N₁}

/-- Transport a basis across scalar extension. -/
def basis (h : IsBC σ i) (b : Module.Basis ι R M₁) : Module.Basis ι S N₁ :=
  letI := σ.toAlgebra
  (b.baseChange S).map (equiv (show IsBC (algebraMap R S) i from h))

@[simp] theorem basis_apply (h : IsBC σ i) (b : Module.Basis ι R M₁) (j : ι) :
    h.basis b j = i (b j) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  change (b.baseChange S).map H.equiv j = _
  simp

theorem of_basis (b : Module.Basis ι R M₁) (c : Module.Basis ι S N₁)
    (i : M₁ →ₛₗ[σ] N₁) (h : ∀ j, i (b j) = c j) : IsBC σ i := by
  let := σ.toAlgebra
  let e := (b.baseChange S).equiv c (Equiv.refl ι)
  have heq : extend i = e.toLinearMap := by
    apply (b.baseChange S).ext
    intro j
    have he : e.toLinearMap (b.baseChange S j) = c j := Module.Basis.equiv_apply _ _ _ _
    rw [he, Module.Basis.baseChange_apply, ← h]
    exact (tensor R S M₁).lift_apply i _
  apply (iff_extend i).mpr
  rw [heq]
  exact e.bijective

theorem finsupp (σ : R →+* S) (ι : Type*) :
    IsBC σ (Finsupp.mapRange (α := ι) σ (map_zero σ)) := by
  let f : R →ₛₗ[σ] S := (ringHom σ).linearMap
  apply of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne (Finsupp.mapRange.linearMap f)
  intro j
  simp [f]

end Basis

end OAI.NumberTheory.Transcendence.IsBC
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_AffineModel
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Explicit affine sheaf criterion

Suppose `X` has been identified homeomorphically with Spec A. Suppose a sheaf
of A-modules is given together with a map from an A-module D to its global
sections which identifies each stalk with the appropriate localization.
Then this map identifies D with global sections; moreover every section on
a basic open has the expected description with an allowed denominator.
We also record the two-set Mayer--Vietoris exactness calculation (on basic
opens), for use in affine cohomology vanishing.

The results of the first part are stated in terms of **raw** sections, to keep the
calculations elementary and readily applicable regardless of conventions
on representing actual sections. The argument does not require the action
by a ring *sheaf* to be given. See `QC.AffineModel`.

The second part treats modules `M` on a ringed space. Over an open, a module
over the ring of sections *models* `M` if `M` is obtained from it by extension
of scalars (`ModSh.Models`). This implies quasi-coherence. Conversely if
`M` admits a presentation on a compact open then we get such a model. On
an affine open the model is unique up to canonical isomorphism (by the
first part): the module of sections itself models `M` (`ModSh.SecModels`).
We also show equivalence there with the corollary on clearing denominators
(`ModSh.Extends`). This will be the key to local-to-global on affine schemes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC

variable {X : Type} [TopologicalSpace X]
variable {A : Type*} [CommRing A]

section

variable (p : X ≃ₜ PrimeSpectrum A)

/-- Basic open set in a space identified with Spec. -/
def basic (a : A) : Opens X :=
  Opens.comap ⟨p, p.continuous⟩ (PrimeSpectrum.basicOpen a)

lemma mem_basic (x : X) (a : A) : x ∈ basic p a ↔ a ∉ (p x).asIdeal :=
  PrimeSpectrum.mem_basicOpen ..

lemma basic_mul (a b : A) : basic p (a * b) = basic p a ⊓ basic p b := by
  unfold basic
  rw [PrimeSpectrum.basicOpen_mul]; rfl

lemma mem_basic_mul (x : X) (a b : A) :
    x ∈ basic p (a * b) ↔ x ∈ basic p a ∧ x ∈ basic p b := by
  rw [basic_mul]; rfl

lemma basic_one : basic p 1 = ⊤ := by
  unfold basic
  rw [PrimeSpectrum.basicOpen_one]; rfl

lemma basic_zero : basic p 0 = ⊥ := by
  unfold basic
  rw [PrimeSpectrum.basicOpen_zero]; rfl

lemma basic_le_pow (a : A) (n : ℕ) : basic p a ≤ basic p (a ^ n) :=
  fun _ hx ↦ PrimeSpectrum.le_basicOpen_pow _ _ hx

lemma exists_basic {x : X} {W : Set X} (h : W ∈ 𝓝 x) :
    ∃ a, x ∈ basic p a ∧ ↑(basic p a) ⊆ W := by
  have h' : p.symm ⁻¹' W ∈ 𝓝 (p x) :=
    p.symm.continuous.continuousAt (by simpa)
  obtain ⟨_, ⟨a, rfl⟩, hx, ha⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp h'
  refine ⟨a, hx, fun y hy ↦ ?_⟩
  simpa using ha (a := p y) hy

lemma exists_pow_mem {I : Ideal A} {a : A}
    (h : ∀ x ∈ basic p a, ∃ b ∈ I, x ∈ basic p b) :
    ∃ n : ℕ, a ^ n ∈ I := by
  rw [← Ideal.mem_radical_iff, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨hle, hj⟩
  by_contra hnot
  let q : PrimeSpectrum A := ⟨J, hj⟩
  simp only [mem_basic] at h
  specialize h (p.symm q)
  rw [p.apply_symm_apply] at h
  obtain ⟨_, hb, hq⟩ := h hnot
  exact hq (hle hb)

end

/-- Binary-cover local-to-global principle on basic opens. The
property should pass to smaller basic opens. It may implicitly include,
say, containment in a larger open where the relevant datum lives. -/
lemma basic_binary (p : X ≃ₜ PrimeSpectrum A) (P : Opens X → Prop)
    {a : A} (empty : P ⊥)
    (mono : ∀ b c, basic p c ≤ basic p b → P (basic p b) → P (basic p c))
    (union : ∀ b c d, basic p b = basic p c ⊔ basic p d →
      P (basic p c) → P (basic p d) → P (basic p b))
    (loc : ∀ x ∈ basic p a, ∃ b, x ∈ basic p b ∧ P (basic p b)) :
    P (basic p a) := by
  have mul (b c : A) : P (basic p c) → P (basic p (b * c)) :=
    mono _ _ (by rw [basic_mul]; exact inf_le_right)
  have add (b c : A) (hb : P (basic p b)) (hc : P (basic p c)) :
      P (basic p (b + c)) := by
    refine union _ _ _ ?_ (mul (b + c) _ hb) (mul (b + c) _ hc)
    rw [basic_mul, basic_mul, ← inf_sup_left, eq_comm, inf_eq_left]
    intro x hx
    change x ∈ basic p b ∨ x ∈ basic p c
    rw [mem_basic] at hx
    simp only [mem_basic]
    by_cases h : b ∈ (p x).asIdeal
    · exact .inr (fun h' ↦ hx (Ideal.add_mem _ h h'))
    · exact .inl h
  let I : Ideal A :=
    { carrier := {b | P (basic p b)}
      zero_mem' := show P (basic p 0) from by rwa [basic_zero]
      add_mem' := fun hb hc ↦ add _ _ hb hc
      smul_mem' := fun _ _ ↦ mul _ _ }
  obtain ⟨n, h⟩ := exists_pow_mem (I := I) (a := a) p (fun x hx ↦ by
    obtain ⟨b, hx, hb⟩ := loc x hx
    exact ⟨b, hb, hx⟩)
  exact mono (a ^ n) a (basic_le_pow p a n) h

end QC

/-! ## Models of sheaves on ringed spaces -/

universe u v w


/-! ## Affine opens of a ringed space -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Scheme
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quasi-coherence on affine opens

* `IsAffineOpen.affineData`: the homeomorphism to Spec of
  our concrete section ring and localization property.
* `ModSh.extends_of_qcAt`: clear denominators of sections over qcqs.
* `ModSh.secModels_iff_qcAt`: on an affine, quasi-coherence is
  equivalent to being modeled by the module of sections.
* As consequences: exactness of sections and detection of exactness;
  finite generation; pullback and scalar extension; stability under
  kernels and cokernels. On locally Noetherian schemes we characterize
  finite presentation too.

All uses of affineness of a scheme open, and of local Noetherianity,
use the Mathlib definitions. We start with a couple of lemmas for the
ringed space generality.
-/

section
noncomputable section

open TopologicalSpace Filter Topology Function OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence
namespace ModSh

open AlgebraicGeometry
variable {X : Scheme.{0}}
  {x : X}

lemma exists_affine {W : Set X} (h : W ∈ 𝓝 x) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ↑V ⊆ W := by
  obtain ⟨V, hV, hx, hVW⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨_, isOpen_interior⟩) (mem_interior_iff_mem_nhds.mpr h)
  exact ⟨V, hV, hx, hVW.trans interior_subset⟩

end ModSh

/-! ## Uniqueness and functoriality of models -/

open AlgebraicGeometry CategoryTheory
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Projective
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Properties of projective and quasi-projective morphisms

Composition via Segre; finite-type morphisms of affines are quasi-projective.
-/

section
noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasFiniteLimits C] {X Y Z W : C}

lemma IsPullback.of_prod_snd_with_id (f : X ⟶ Y) (Z : C) :
    IsPullback prod.snd (prod.map (𝟙 Z) f) f prod.snd := by
  refine IsPullback.of_bot ?_ (prod.map_snd ..).symm (IsPullback.of_hasBinaryProduct' Z Y).flip
  rw [prod.map_fst, Category.comp_id, terminal.comp_from]
  exact (IsPullback.of_hasBinaryProduct' Z X).flip

lemma MorphismProperty.prod_map_mem (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] {f : X ⟶ Y} {g : Z ⟶ W} (hf : P f) (hg : P g) :
    P (prod.map f g) := by
  have : prod.map f g = prod.map f (𝟙 Z) ≫ prod.map (𝟙 Y) g := by ext <;> simp
  rw [this]
  exact P.comp_mem _ _
    (of_isPullback (IsPullback.of_prod_fst_with_id f Z) hf)
    (of_isPullback (IsPullback.of_prod_snd_with_id g Y) hg)

end CategoryTheory

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {ι : Type} (f : X ⟶ Y) (g : Y ⟶ S)

/-! ## Affine morphisms and affine space -/

theorem exists_isClosedImmersion_affineSpace [IsAffine X] [IsAffine Y]
    [LocallyOfFiniteType f] :
    ∃ (σ : Type) (_ : Finite σ) (g : X ⟶ 𝔸(σ; Y)),
      g ≫ 𝔸(σ; Y) ↘ Y = f ∧ IsClosedImmersion g := by
  let := f.appTop.hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, ⊤) Γ(X, ⊤) :=
    HasRingHomProperty.appTop @LocallyOfFiniteType f inferInstance
  obtain ⟨s, hs⟩ := this.out
  let g := AffineSpace.homOfVector f (fun i : s => i.val)
  have hg : g ≫ 𝔸(↥s; Y) ↘ Y = f := AffineSpace.homOfVector_over ..
  refine ⟨s, inferInstance, g, hg, IsClosedImmersion.of_surjective_of_isAffine g ?_⟩
  let A : Subalgebra Γ(Y, ⊤) Γ(X, ⊤) :=
    { g.appTop.hom.range with
      algebraMap_mem' := fun a =>
        ⟨(𝔸(↥s; Y) ↘ Y).appTop a,
          show g.appTop _ = f.appTop a by
            rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hg]⟩ }
  have : ⊤ ≤ A := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact fun a ha => ⟨AffineSpace.coord Y (⟨a, ha⟩ : s),
      AffineSpace.homOfVector_appTop_coord ..⟩
  exact fun _ => this trivial

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_VeryAmple
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Very ampleness criterion using generators of affine section rings

Also: immersion if immersion locally around each point in the image.
Tensor products and powers of very ample line bundles.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

theorem IsClosedImmersion.restrict_of_affine {X Y : Scheme} (f : X ⟶ Y)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : U = f ⁻¹ᵁ V) (h : Function.Surjective (f.appLE V U e.le)) :
    IsClosedImmersion (f ∣_ V) := by
  subst U
  have : IsAffine V := hV
  have : IsAffine (f ⁻¹ᵁ V) := hU
  apply of_surjective_of_isAffine
  rw [morphismRestrict_appTop]
  rw [Scheme.Hom.appLE_eq_app] at h
  have h' : Function.Surjective (f.app (V.ι ''ᵁ ⊤)) := by rwa [Scheme.Opens.ι_image_top]
  suffices ∀ {A : CommRingCat} (g : _ ⟶ A), IsIso g →
      Function.Surjective (f.app (V.ι ''ᵁ ⊤) ≫ g) by
    exact this _ (inferInstanceAs (IsIso (X.presheaf.map (eqToHom _).op)))
  intro A g hg
  exact (ConcreteCategory.bijective_of_isIso g).2.comp h'

variable {X Y S : Scheme.{0}}

/-- A set of generators of the section algebra over the base. -/
def Scheme.Hom.SectionGenerators (f : X ⟶ S) (U : X.Opens) (B : Set Γ(X, U)) : Prop :=
  ∀ A : Subring Γ(X, U), (∀ a, f.appLE ⊤ U le_top a ∈ A) → B ⊆ A → ∀ b, b ∈ A

theorem Scheme.Hom.exists_sectionGenerators (f : X ⟶ S) [LocallyOfFiniteType f] [IsAffine S]
    {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ B : Finset Γ(X, U), f.SectionGenerators U B := by
  let := (f.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, ⊤) Γ(X, U) := f.finiteType_appLE (isAffineOpen_top _) hU _
  obtain ⟨B, e⟩ := Algebra.FiniteType.out (R := Γ(S, ⊤)) (A := Γ(X, U))
  refine ⟨B, fun A hA hB b => ?_⟩
  let D : Subalgebra Γ(S, ⊤) Γ(X, U) := { A with algebraMap_mem' := hA }
  have : ⊤ ≤ D := by rw [← e]; exact Algebra.adjoin_le hB
  exact this Algebra.mem_top

theorem Scheme.Hom.mem_range_appLE_comp (p : X ⟶ Y) (q : Y ⟶ S) {f : X ⟶ S}
    {W : S.Opens} {V : Y.Opens} {U : X.Opens} (hv : V ≤ q ⁻¹ᵁ W) (hu : U ≤ p ⁻¹ᵁ V)
    (e : p ≫ q = f) (hw : U ≤ f ⁻¹ᵁ W) (a : Γ(S, W)) :
    f.appLE W U hw a ∈ (p.appLE V U hu).hom.range := by
  subst f
  exact ⟨q.appLE W V hv a, ConcreteCategory.congr_hom (p.appLE_comp_appLE q W V U hv hu) a⟩

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_AmplePowers
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Powers of ample line bundles

Basis of opens, immersion pullback, very ample powers.
-/

section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

open Filter Topology

theorem compact_eventually {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    {l : Filter ι} {P : ι → X → Prop}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U, P i y) :
    ∀ᶠ i in l, ∀ y, P i y := by
  have : ∀ᶠ z in l ×ˢ 𝓝ˢ (Set.univ : Set X), P z.1 z.2 := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ => ?_
    obtain ⟨U, hx, h⟩ := h x
    exact mem_prod_iff.mpr ⟨_, h, U, hx, fun _ hz => hz.1 _ hz.2⟩
  exact this.curry.mono fun _ hi y => hi.self_of_nhdsSet y (Set.mem_univ y)

theorem eventually_of_progressions {p : ℕ → Prop} {d : ℕ} (hd : 0 < d)
    (h : ∀ r : ℕ, ∀ᶠ n in atTop, p (d*n+r)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (eventually_all.mpr fun r : Fin d => h r)
  filter_upwards [eventually_ge_atTop (k*d)] with n hn
  simpa [Nat.div_add_mod] using hk (n/d) ((Nat.le_div_iff_mul_le hd).mpr hn)
    ⟨n % d, Nat.mod_lt n hd⟩

/-! ## Very ample powers -/

end OAI.NumberTheory.Transcendence.LineBundle
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_ProjectiveClopen
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projectivity on clopen pieces

Both projectivity and quasi-projectivity can be glued in the source across
a finite clopen cover (over an arbitrary base).

Extend the projective embeddings on the pieces to global maps. Add markers
so that we remember the pieces. Taking the product of the resulting maps
gives an immersion into a scheme projective over the base. In the projective
case the image of each piece in the target is closed, hence so is the whole.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}}

theorem Scheme.exists_glue_disjoint {ι : Type*} (U : ι → X.Opens)
    (cover : ∀ x : X, ∃ i, x ∈ U i) (disj : ∀ x i j, x ∈ U i → x ∈ U j → i = j)
    (a : ∀ i, (U i : Scheme) ⟶ Y) :
    ∃ g : X ⟶ Y, ∀ i, (U i).ι ≫ g = a i := by
  let 𝒰 := X.openCoverOfIsOpenCover U (top_unique fun x _ =>
    TopologicalSpace.Opens.mem_iSup.mpr (cover x))
  have e (i j) :
      pullback.fst (U i).ι (U j).ι ≫ a i = pullback.snd (U i).ι (U j).ι ≫ a j := by
    by_cases h : i = j
    · subst j
      rw [(cancel_mono (U i).ι).mp pullback.condition]
    have : IsEmpty ↥(pullback (U i).ι (U j).ι) := isEmpty_of_commSq ⟨pullback.condition⟩ (by
      rw [(U i).range_ι, (U j).range_ι]
      exact Set.disjoint_left.mpr fun _ hi hj => h (disj _ i j hi hj))
    exact isInitialOfIsEmpty.hom_ext _ _
  exact ⟨_, fun i => 𝒰.ι_glueMorphisms a e i⟩

/-- A map out of a clopen piece extends if we already have *some*
map on the whole source. -/
theorem Scheme.exists_extension_clopen {V : X.Opens} (hc : IsClosed (V : Set X))
    (a : (V : Scheme) ⟶ Y) (b : X ⟶ Y) : ∃ g, V.ι ≫ g = a := by
  classical
  let W : X.Opens := ⟨_, hc.isOpen_compl⟩
  let U : Bool → X.Opens := Bool.rec V W
  have cov (x : X) : ∃ i, x ∈ U i :=
    if h : x ∈ V then ⟨false,h⟩ else ⟨true,h⟩
  have disj (x : X) (i j) (hi : x ∈ U i) (hj : x ∈ U j) : i = j := by
    cases i <;> cases j
    · rfl
    · exact (hj hi).elim
    · exact (hi hj).elim
    · rfl
  obtain ⟨g, hg⟩ := exists_glue_disjoint U cov disj (Bool.rec a (W.ι ≫ b))
  exact ⟨g, hg false⟩

open OAI.NumberTheory.Transcendence

/-!
## Partial witnesses

A map over S into a projective S-scheme witnesses a set of pieces, if
each piece is the preimage of an open in the target and is immersed.
-/

def Sees (g : X ⟶ Y) (V : X.Opens) : Prop :=
  (∃ W, g ⁻¹ᵁ W = V) ∧ IsImmersion (V.ι ≫ g)

theorem Sees.factor {V : X.Opens} {g : X ⟶ Y} (h : Sees g V)
    {p : X ⟶ S} {q : S ⟶ Y} (e : p ≫ q = g) : Sees p V := by
  subst g
  obtain ⟨⟨W, hw⟩, hi⟩ := h
  rw [← Category.assoc] at hi
  exact ⟨⟨q ⁻¹ᵁ W, hw⟩, .of_comp _ q⟩

theorem Sees.local_immersion {V : X.Opens} {g : X ⟶ Y} (h : Sees g V)
    {x : X} (hx : x ∈ V) : ∃ W : Y.Opens, g x ∈ W ∧ IsImmersion (g ∣_ W) := by
  obtain ⟨⟨W, rfl⟩, hi⟩ := h
  rw [← (isPullback_morphismRestrict g W).w] at hi
  exact ⟨W, hx, .of_comp _ W.ι⟩

/-! ## Finite clopen gluing -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_FP
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Morphisms of finite presentation

Terminology as in Stacks: locally of finite presentation + quasi-compact + quasi-separated.
-/

section
noncomputable section
open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- Finite presentation (including quasi-separatedness). -/
@[mk_iff]
class IsFP (f : X ⟶ Y) : Prop extends
    QuasiCompact f, QuasiSeparated f, LocallyOfFinitePresentation f

attribute [instance 100] IsFP.toQuasiCompact IsFP.toQuasiSeparated IsFP.toLocallyOfFinitePresentation

namespace IsFP

lemma eq_inf : @IsFP =
    (@QuasiCompact ⊓ (@QuasiSeparated ⊓ @LocallyOfFinitePresentation)
     : MorphismProperty Scheme) := by
  ext X Y f
  exact isFP_iff f

set_option backward.isDefEq.respectTransparency.types false in
instance : MorphismProperty.IsStableUnderBaseChange @IsFP := by
  rw [eq_inf]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
instance : IsZariskiLocalAtTarget @IsFP := by
  rw [eq_inf]
  infer_instance

instance instIdScheme : IsFP (𝟙 X) where

instance instCompScheme (f : X ⟶ Y) (g : Y ⟶ Z) [IsFP f] [IsFP g] : IsFP (f ≫ g) where

instance instIsMultiplicativeScheme : MorphismProperty.IsMultiplicative @IsFP where
  id_mem _ := inferInstance
  comp_mem _ _ _ _ := inferInstance

instance instFstScheme (f : X ⟶ Z) (g : Y ⟶ Z) [IsFP g] : IsFP (pullback.fst f g) where

instance instSndScheme (f : X ⟶ Z) (g : Y ⟶ Z) [IsFP f] : IsFP (pullback.snd f g) where

lemma lfp_of_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation (f ≫ g)] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f :=
  LocallyOfFinitePresentation.of_comp f g

lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsFP (f ≫ g)]
    [QuasiSeparated g] [LocallyOfFiniteType g] :
    IsFP f where
  toQuasiCompact := QuasiCompact.of_comp f g
  toQuasiSeparated := QuasiSeparated.of_comp f g
  toLocallyOfFinitePresentation := lfp_of_comp f g

instance instHasOfPostcompPropertyScheme : MorphismProperty.HasOfPostcompProperty @IsFP @IsFP where
  of_postcomp f g _ _ := of_comp f g

end IsFP

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Regular
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular local rings: parameters, domains and quotients

`IsLocalRing.embeddingDim` is embedding dimension, the dimension of
`CotangentSpace`. `Ideal.cotangentImage` is the image of an ideal in
this vector space. Its dimension counts the independent linear
constraints on tangent vectors; for a quotient of a Noetherian local ring
it is exactly the drop in embedding dimension.

* A quotient of a regular local ring by equations independent in m/m²
  is regular of the predicted dimension.
* `IsRegularLocalRing.isDomain`.
* A regular quotient of a regular local ring is cut out by
  equations independent in m/m².
-/

section
noncomputable section

open IsLocalRing

section
variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable {ι : Type*}

/-- Embedding dimension, intended for Noetherian local rings. -/
def IsLocalRing.embeddingDim (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R) (CotangentSpace R)

/-- Represent a local equation in the cotangent space. -/
abbrev IsLocalRing.jet (R : Type*) [CommRing R] [IsLocalRing R] :
    maximalIdeal R →ₗ[R] CotangentSpace R :=
  (maximalIdeal R).toCotangent

namespace Ideal

/-- Image of an ideal in m/m² (if I=⊤, use m). -/
def cotangentImage (I : Ideal R) : Submodule (IsLocalRing.ResidueField R) (CotangentSpace R) :=
  Submodule.span _ ((Submodule.comap (maximalIdeal R).subtype I).map (jet R) : Set (CotangentSpace R))

lemma restrictScalars_cotangentImage (I : Ideal R) :
    I.cotangentImage.restrictScalars R =
      (Submodule.comap (maximalIdeal R).subtype I).map (jet R) := by
  rw [cotangentImage, Submodule.restrictScalars_span, Submodule.span_eq]
  exact residue_surjective

lemma mem_cotangentImage {I : Ideal R} {v : CotangentSpace R} :
    v ∈ I.cotangentImage ↔ ∃ x : maximalIdeal R, x.val ∈ I ∧ jet R x = v := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_cotangentImage]
  rfl

abbrev cotangentRank (I : Ideal R) :=
  Module.finrank (IsLocalRing.ResidueField R) I.cotangentImage

lemma cotangentImage_span (s : Set (maximalIdeal R)) :
    (span ((maximalIdeal R).subtype '' s)).cotangentImage =
      Submodule.span _ (jet R '' s) := by
  apply Submodule.restrictScalars_injective R
  rw [restrictScalars_cotangentImage, span, ← Submodule.map_span,
    Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _),
    Submodule.restrictScalars_span, Submodule.map_span]
  exact residue_surjective

lemma cotangentImage_span_range (x : ι → maximalIdeal R) :
    (span (Set.range fun i => (x i).val)).cotangentImage =
      Submodule.span _ (Set.range fun i => jet R (x i)) := by
  simpa only [← Set.range_comp] using! cotangentImage_span (Set.range x)

lemma cotangentRank_span_singleton {x : R}
    (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2) :
    (span {x}).cotangentRank = 1 := by
  let v : maximalIdeal R := ⟨x,hx⟩
  have e := cotangentImage_span ({v})
  rw [Set.image_singleton, Set.image_singleton] at e
  rw [cotangentRank, show x = (maximalIdeal R).subtype v from rfl, e]
  exact finrank_span_singleton ((toCotangent_eq_zero _ v).not.mpr hx')

end Ideal

namespace IsLocalRing

lemma jet_length (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Module.length R (CotangentSpace R) = embeddingDim R := by
  rw [Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
    Module.length_eq_finrank]
  rfl

lemma embeddingDim_eq [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    embeddingDim R = (RingHom.ker f).cotangentRank + embeddingDim S := by
  let := f.toAlgebra
  have halg : Function.Surjective (algebraMap R S) := hf
  have he : (maximalIdeal S).comap (algebraMap R S) = maximalIdeal R :=
    ((local_hom_TFAE _).out (1-1) (5-1)).mp (IsLocalHom.of_surjective _ halg)
  have hk : RingHom.ker (algebraMap R S) ≤ maximalIdeal R := by
    rw [← he]
    exact Ideal.comap_mono bot_le
  have he' := he.trans (sup_eq_right.mpr hk).symm
  let T := (RingHom.ker f).cotangentImage
  have hlen := Module.length_eq_add_of_exact (T.restrictScalars R).subtype _
    (Submodule.injective_subtype _) (Ideal.mapCotangent_surjective_of_comap_eq halg he') (by
      rw [LinearMap.exact_iff, Ideal.mapCotangent_ker_of_surjective halg he',
        Submodule.range_subtype, inf_eq_left.mpr hk]
      exact (Ideal.restrictScalars_cotangentImage _).symm)
  change _ = Module.length R T + Module.length R (CotangentSpace S) at hlen
  rw [jet_length, Module.length_eq_of_surjective (M := CotangentSpace S) halg, jet_length,
    Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
    Module.length_eq_finrank] at hlen
  exact_mod_cast hlen

lemma embeddingDim_quotient [IsNoetherianRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    embeddingDim R = I.cotangentRank + embeddingDim (R ⧸ I) := by
  rw [embeddingDim_eq (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, Ideal.mk_ker]

lemma embeddingDim_quotient_singleton [IsNoetherianRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    embeddingDim R = 1 + embeddingDim (R ⧸ Ideal.span {x}) := by
  rw [embeddingDim_quotient (Ideal.span {x}), Ideal.cotangentRank_span_singleton hx hx']

lemma embeddingDim_eq_spanFinrank (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : embeddingDim R = (maximalIdeal R).spanFinrank :=
  (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace _).symm

lemma height_le_embeddingDim (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    (maximalIdeal R).height ≤ embeddingDim R := by
  rw [embeddingDim_eq_spanFinrank]
  exact Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top'

lemma regular_iff (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    IsRegularLocalRing R ↔ (maximalIdeal R).height = embeddingDim R := by
  rw [isRegularLocalRing_iff R, ← maximalIdeal_height_eq_ringKrullDim,
    embeddingDim_eq_spanFinrank, ← WithBot.coe_natCast, WithBot.coe_eq_coe]
  exact eq_comm

lemma height_le_height_add_spanFinrank [IsNoetherianRing R]
    (f : R →+* S) (hf : Function.Surjective f) :
    (maximalIdeal R).height ≤ (maximalIdeal S).height + (RingHom.ker f).spanFinrank := by
  rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_natCast,
    maximalIdeal_height_eq_ringKrullDim (R := S),
    ← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)]
  exact height_le_ringKrullDim_quotient_add_spanFinrank
    (le_maximalIdeal (RingHom.ker_ne_top f))

lemma quotient_of_ne_top (I : Ideal R) (h : I ≠ ⊤) : IsLocalRing (R ⧸ I) := by
  have := Ideal.Quotient.nontrivial_iff.mpr h
  exact .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end IsLocalRing

end

namespace IsRegularLocalRing

variable {ι : Type*} {R S : Type*} [CommRing R] [CommRing S]

variable [IsRegularLocalRing R]

lemma of_surjective [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (h : (RingHom.ker f).spanFinrank ≤ (RingHom.ker f).cotangentRank) :
    IsRegularLocalRing S := by
  have := isNoetherianRing_of_surjective R S f hf
  rw [regular_iff]
  refine le_antisymm (height_le_embeddingDim _) ?_
  have g := height_le_height_add_spanFinrank f hf
  rw [(regular_iff _).mp ‹_›, embeddingDim_eq f hf, Nat.cast_add, add_comm] at g
  exact (ENat.add_le_add_iff_right (by simp)).mp
    (g.trans (add_le_add le_rfl (Nat.cast_le.mpr h)))

lemma quotient (I : Ideal R) (hI : I ≠ ⊤) (h : I.spanFinrank ≤ I.cotangentRank) :
    IsRegularLocalRing (R ⧸ I) := by
  have := quotient_of_ne_top _ hI
  apply of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rwa [Ideal.mk_ker]

lemma quotient_singleton {x : R} (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  apply quotient _ (ne_top_of_le_ne_top Ideal.IsPrime.ne_top'
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  rw [Ideal.cotangentRank_span_singleton hx hx', ← Set.ncard_singleton x]
  exact Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)

lemma quotient_span [Finite ι] (x : ι → maximalIdeal R)
    (h : LinearIndependent (ResidueField R) (fun i => jet R (x i))) :
    IsRegularLocalRing (R ⧸ Ideal.span (Set.range fun i => (x i).val)) := by
  let := Fintype.ofFinite ι
  apply quotient _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => (x i).property)))
  rw [Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card h]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

end IsRegularLocalRing

namespace IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

lemma embeddingDim_eq_zero_iff : embeddingDim R = 0 ↔ IsField R :=
  finrank_cotangentSpace_eq_zero_iff

lemma exists_jet_avoiding (hR : ¬ IsField R) (s : Set (Ideal R))
    (hs : s.Finite) (hp : ∀ p ∈ s, p.IsPrime)
    (hne : maximalIdeal R ∉ s) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R)^2 ∧ ∀ p ∈ s, x ∉ p := by
  let m := maximalIdeal R
  let q := m^2
  have hmq : ¬ m ≤ q := by
    intro h
    have : m = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m m.fg_of_isNoetherianRing
        (by simpa [q,sq] using h)
        (jacobson_eq_maximalIdeal _ bot_ne_top).ge
    exact hR (isField_iff_maximalIdeal_eq.mpr this)
  have h : ¬ (m : Set R) ⊆ ⋃ p ∈ insert q s, (p : Set R) := by
    rw [Ideal.subset_union_prime_finite (hs.insert _) (f := fun p => p) q q
      (fun i hi hi' _ => hp i (Or.resolve_left hi hi'))]
    rintro ⟨p, rfl|hp', hmp⟩
    · exact hmq hmp
    · exact hne ((maximalIdeal.isMaximal R).eq_of_le (hp _ hp').ne_top hmp ▸ hp')
  simpa [Set.subset_def,q,m] using h

end IsLocalRing

namespace IsRegularLocalRing

variable (R : Type*) [CommRing R] [IsRegularLocalRing R]

lemma exists_parameter (hR : ¬ IsField R) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R)^2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  refine exists_jet_avoiding R hR _ (Ideal.finite_minimalPrimes_of_isNoetherianRing R ⊥)
    (fun p hp => hp.1.1) ?_
  rw [← Ideal.height_eq_zero_iff, (regular_iff R).mp ‹_›, Nat.cast_eq_zero,
    embeddingDim_eq_zero_iff]
  exact hR

/-- Regular local rings are domains. Not an instance, to avoid loops. -/
theorem isDomain : IsDomain R := by
  induction hn : embeddingDim R using Nat.strong_induction_on generalizing R with
  | h n IH =>
    by_cases hR : IsField R
    · exact hR.isDomain
    obtain ⟨x,hx,hx',hav⟩ := exists_parameter R hR
    let J := Ideal.span ({x} : Set R)
    have : IsRegularLocalRing (R ⧸ J) := quotient_singleton hx hx'
    have hlt : embeddingDim (R ⧸ J) < n := by
      rw [← hn, embeddingDim_quotient_singleton x hx hx']
      exact Nat.lt_add_of_pos_left Nat.one_pos
    have dom := IH _ hlt (R ⧸ J) rfl
    have : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp dom
    obtain ⟨p,hp,hpJ⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ J)
    have hp0 : p = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
        p.fg_of_isNoetherianRing _ (jacobson_eq_maximalIdeal _ bot_ne_top).ge
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hpJ ha)
      exact Ideal.mul_mem_mul hx ((hp.1.1.mem_or_mem ha).resolve_left (hav _ hp))
    have : NoZeroDivisors R :=
      ⟨fun {a b} e => (show (⊥ : Ideal R).IsPrime from hp0 ▸ hp.1.1).mem_or_mem e⟩
    exact NoZeroDivisors.to_isDomain _

lemma dim_eq : ringKrullDim R = embeddingDim R := by
  rw [← maximalIdeal_height_eq_ringKrullDim, (regular_iff R).mp ‹_›, WithBot.coe_natCast]

end IsRegularLocalRing
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RegularSmooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Smoothness, dimension and regularity over fields

For essentially finite type local rings over a field: formally smooth
implies regular; converse if residual extension formally smooth, e.g.
over a perfect field. Also `rdim = d + t`, with d the Krull dimension
and t the residual transcendence degree.
-/

section
noncomputable section

open IsLocalRing

namespace RingHom

section Cotangent

variable {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    {f : R →+* A} {ι : Type*}

lemma Tangent.exists_jetDual (v : f.Tangent (residue A)) :
    ∃ d : CotangentSpace A →ₗ[ResidueField A] ResidueField A,
      ∀ x : maximalIdeal A, d (jet A x) = v x := by
  let g : maximalIdeal A →ₗ[A] ResidueField A := {
    toFun := fun x => v x
    map_add' := fun _ _ => map_add v _ _
    map_smul' := fun r x => by
      change v (r * x.val) = _
      rw [v.leibniz, (residue_eq_zero_iff _).mpr x.property, zero_mul, add_zero]
      rfl }
  let d := Ideal.Cotangent.lift g (fun x y => by
    change v (x.val * y.val) = 0
    rw [v.leibniz, (residue_eq_zero_iff _).mpr x.property,
      (residue_eq_zero_iff _).mpr y.property, zero_mul, zero_mul, add_zero])
  refine ⟨⟨d.toAddHom, fun c z => ?_⟩, fun x => ?_⟩
  · obtain ⟨r,rfl⟩ := residue_surjective c
    change d (algebraMap _ _ r • z) = algebraMap _ _ r • d z
    rw [algebraMap_smul, algebraMap_smul, map_smul]
  · rfl

end Cotangent

end RingHom

namespace RingHom

lemma surjective_residueField_map {P A : Type*} [CommRing P] [CommRing A]
    [IsLocalRing P] [IsLocalRing A] (g : P →+* A) [IsLocalHom g] (hs : Function.Surjective g) :
    Function.Surjective (ResidueField.map g) := by
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  obtain ⟨y,rfl⟩ := hs x
  exact ⟨_, ResidueField.map_residue g y⟩

section Field

variable {k A : Type*} [Field k] [CommRing A] {f : k →+* A}

lemma FormallySmooth.of_perfectField {L : Type*} [Field L] [PerfectField k] {u : k →+* L}
    (ft : u.EssFiniteType) : u.FormallySmooth :=
  letI := u.toAlgebra
  have : Algebra.EssFiniteType k L := ft
  show Algebra.FormallySmooth k L from .of_perfectField

end Field

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Spectral_Basic
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral spaces via ultrafilters

Helpers for spectral spaces and their inverse limits. In a spectral space each
ultrafilter has a unique limit in the patch (constructible) topology, characterized
by compact opens. Conversely one can show a space is spectral by exhibiting would-be
patch limits satisfying this characterization at least on a subbasis.

This elementwise presentation is also handy to show a patch-closed subset or an
inverse limit is spectral. We offer a basic API for patch-closed sets, always on the
same carrier to limit the amount of type-changing.

We work primarily over spectral spaces (can localize on the base first).
-/

section
noncomputable section

open Topology TopologicalSpace Set Filter

namespace OAI.NumberTheory.Transcendence.Spectral

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The patch-topology limit. -/
def IsLimit (u : Ultrafilter X) (x : X) : Prop :=
  ∀ ⦃s : Set X⦄, IsOpen s → IsCompact s → (x ∈ s ↔ s ∈ u)

theorem isLimit_iff {u : Ultrafilter X} {x : X} :
    IsLimit u x ↔ (u : Filter X) ≤ @nhds X (constructibleTopology X) x := by
  rw [constructibleTopology, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff, Ultrafilter.mem_coe]
  constructor
  · rintro h s ⟨hx, (⟨ho, hc⟩|⟨ho, hc⟩)⟩
    · exact (h ho hc).1 hx
    · simpa using Ultrafilter.compl_mem_iff_notMem.mpr ((h ho.isOpen_compl hc).not.mp (not_not.mpr hx))
  · intro h s ho hc
    refine ⟨fun hx => h s ⟨hx, .inl ⟨ho, hc⟩⟩, not_imp_not.mp fun hx => ?_⟩
    exact Ultrafilter.compl_mem_iff_notMem.mp
      (h _ ⟨hx, .inr ⟨ho.isClosed_compl, by rwa [compl_compl]⟩⟩)

theorem IsLimit.le_nhds [PrespectralSpace X] {u : Ultrafilter X} {x : X}
    (h : IsLimit u x) : (u : Filter X) ≤ 𝓝 x :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => (h ho hc).mp hx

theorem IsLimit.specializes [PrespectralSpace X] {u : Ultrafilter X} {x y : X}
    (h : IsLimit u x) (hy : (u : Filter X) ≤ 𝓝 y) : x ⤳ y :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => ho.mem_nhds ((h ho hc).mpr (hy (ho.mem_nhds hx)))

theorem IsLimit.unique [PrespectralSpace X] [T0Space X] {u : Ultrafilter X} {x y : X}
    (hx : IsLimit u x) (hy : IsLimit u y) : x = y :=
  ((hx.specializes hy.le_nhds).antisymm (hy.specializes hx.le_nhds)).eq

theorem compactSpace_constructibleTopology [SpectralSpace X] :
    @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace _ _ _ (constructibleTopology X) _
    (WithTopology.continuous_ofTopology _) compactSpace_withConstructibleTopology
    (WithTopology.ofTopology_surjective _)

/-- Patch-topology limit. -/
def lim (u : Ultrafilter X) : X :=
  @Ultrafilter.lim _ (constructibleTopology X) u

theorem isLimit_lim [SpectralSpace X] (u : Ultrafilter X) : IsLimit u (lim u) :=
  isLimit_iff.mpr (@Ultrafilter.le_nhds_lim _ (constructibleTopology X) compactSpace_constructibleTopology u)

/-! ## Patch-closed sets -/

/-- Closed for the constructible topology. -/
def IsPatchClosed (s : Set X) : Prop := IsClosed[constructibleTopology X] s

theorem isPatchClosed_iff {s : Set X} :
    IsPatchClosed s ↔ ∀ (x : X) (u : Ultrafilter X), IsLimit u x → s ∈ u → x ∈ s := by
  simp only [isLimit_iff]
  exact @isClosed_iff_ultrafilter _ _ (constructibleTopology X)

theorem isPatchClosed_iff_lim [SpectralSpace X] {s : Set X} :
    IsPatchClosed s ↔ ∀ u : Ultrafilter X, s ∈ u → lim u ∈ s := by
  rw [isPatchClosed_iff]
  exact ⟨fun h u => h _ _ (isLimit_lim u),
    fun h x u hx => hx.unique (isLimit_lim u) ▸ h u⟩

theorem isPatchClosed_of_isOpen {s : Set X} (ho : IsOpen s) (hc : IsCompact s) :
    IsPatchClosed s := isPatchClosed_iff.mpr fun _ _ hx => (hx ho hc).mpr

theorem IsPatchClosed.mem_closure_iff [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    {x : X} : x ∈ closure s ↔ ∃ y ∈ s, y ⤳ x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_ultrafilter.mp hx
    exact ⟨_, isPatchClosed_iff_lim.mp hs u hu, (isLimit_lim u).specializes hx⟩
  · rintro ⟨_, hy, h⟩
    exact h.mem_closed isClosed_closure (subset_closure hy)

end OAI.NumberTheory.Transcendence.Spectral
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_DimensionSmooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularity and relative dimension of smooth schemes

For points over fields: smooth implies regular; converse over perfect fields.
Relative dimension equals dimension plus codimension.

Also:
* coordinate-vs-cotangent-space criterion;
* relative dimension formula over more general noetherian bases;
* irreducible components of smooth schemes are open.
-/

section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {x : X} {ι : Type*}
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

namespace Scheme

section Components

open TopologicalSpace Topology

lemma isMax_iff_generic : IsMax x ↔ x ∈ genericPoints X := by
  refine ⟨fun hm => ⟨isIrreducible_singleton.closure, ?_⟩, fun h y hy =>
    specializes_iff_closure_subset.mpr (h.2 isIrreducible_singleton.closure
      (specializes_iff_closure_subset.mp hy))⟩
  intro s hs hx
  have he : closure {hs.genericPoint} = closure s := hs.isGenericPoint_genericPoint_closure
  have hle : x ≤ hs.genericPoint :=
    specializes_iff_closure_subset.mpr (hx.trans (subset_closure.trans he.ge))
  exact subset_closure.trans (he.ge.trans (specializes_iff_closure_subset.mp (hm hle)))

lemma component_iff {s : Set X} :
    s ∈ irreducibleComponents X ↔ ∃ η, IsMax η ∧ closure {η} = s := by
  constructor
  · intro h
    have e := h.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ h)
    exact ⟨_,isMax_iff_generic.mpr (show closure _ ∈ _ from e ▸ h),e⟩
  · rintro ⟨η,hη,rfl⟩; exact isMax_iff_generic.mp hη

open OAI.NumberTheory.Transcendence.Spectral in
lemma mem_closure_open_iff [IsLocallyNoetherian X] {s : Set X} (hs : IsOpen s) :
    x ∈ closure s ↔ ∃ y ∈ s, x ≤ y := by
  refine ⟨?_,fun ⟨y,hy,hxy⟩ => (show y ⤳ x from hxy).mem_closed isClosed_closure
    (subset_closure hy)⟩
  intro hx
  obtain ⟨i,a,rfl⟩ := X.affineCover.exists_eq x
  let f := X.affineCover.f i
  have : IsNoetherian (X.affineCover.X i) := {}
  have : SpectralSpace (X.affineCover.X i) := ⟨⟩
  have ha : a ∈ closure (f ⁻¹' s) := by
    rw [← f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage f.continuous]
    exact hx
  obtain ⟨b,hb,h⟩ := (isPatchClosed_of_isOpen (hs.preimage f.continuous)
    (NoetherianSpace.isCompact _)).mem_closure_iff.mp ha
  exact ⟨_,hb,h.map f.continuous⟩

variable [IsLocallyNoetherian X]

lemma mem_interior_closed_iff {s : Set X} (hs : IsClosed s) :
    x ∈ interior s ↔ ∀ y, x ≤ y → y ∈ s := by
  rw [← Set.notMem_compl_iff, ← closure_compl, mem_closure_open_iff hs.isOpen_compl]
  simp only [Set.mem_compl_iff, not_exists]
  exact forall_congr' fun _ => by tauto

end Components

end Scheme
end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_NilLift
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extension to nil thickenings

Smooth coordinates lift along nil thickenings, not necessarily
nilpotent. Étale coordinates give uniqueness; in fact two lifts
agree as soon as their reductions agree modulo an ideal contained
in the Jacobson radical.

Finally, a global lifting result for étale morphisms through any
universal homeomorphism. The proof is topological: a section after
base change is open. Thus its image comes from an open downstairs;
this open is itself isomorphic to the base by Mathlib's results on
universal injectivity, unramified morphisms and flat monomorphisms.
-/

section
noncomputable section

namespace RingHom

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {p : B →+* C} {ι : Type*} {z : ι → A}

open MvPolynomial

/-- A solution of a finite presentation modulo a kernel
descends modulo a finitely generated subideal. -/
lemma FinitePresentation.exists_lift_fg (fp : f.FinitePresentation)
    (surj : Function.Surjective p)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ (I : Ideal B) (_ : I.FG) (g : B ⧸ I →+* C),
      g.comp (Ideal.Quotient.mk I) = p ∧
      ∃ b : A →+* B ⧸ I, g.comp b = a ∧ b.comp f = (Ideal.Quotient.mk I).comp r := by
  let := f.toAlgebra
  have : Algebra.FinitePresentation R A := fp
  obtain ⟨n, e, se, fg⟩ := Algebra.FinitePresentation.out (R := R) (A := A)
  let q := e.toRingHom
  have qf : q.comp MvPolynomial.C = f := e.comp_algebraMap
  choose v hv using fun i ↦ surj (a (q (X i)))
  let t := eval₂Hom r v
  have tf : t.comp MvPolynomial.C = r := eval₂Hom_comp_C ..
  have pt : p.comp t = a.comp q := by
    refine ringHom_ext' (by rw [RingHom.comp_assoc, RingHom.comp_assoc, qf, tf, h])
      fun i ↦ ?_
    simpa [t] using hv i
  let I := (ker q).map t
  have hi : I ≤ ker p := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    change (p.comp t) x = 0
    rw [pt, comp_apply, mem_ker.mp hx, map_zero]
  let k := Ideal.Quotient.mk I
  let g := Ideal.Quotient.lift I p (fun _ hx ↦ hi hx)
  have gk : g.comp k = p := rfl
  have hk : ker q ≤ ker (k.comp t) :=
    fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let b := q.liftOfSurjective se ⟨k.comp t, hk⟩
  have bq : b.comp q = k.comp t := q.liftOfSurjective_comp ..
  refine ⟨I, Ideal.FG.map fg t, g, gk, b, (cancel_right (f := q) se).mp ?_, ?_⟩
  · rw [RingHom.comp_assoc, bq, ← RingHom.comp_assoc, gk, pt]
  · rw [← qf, ← RingHom.comp_assoc, bq, RingHom.comp_assoc, tf]

lemma local_of_nil (surj : Function.Surjective p) (hp : ker p ≤ nilradical B) :
    IsLocalHom p := by
  constructor
  intro x hx
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  obtain ⟨b, rfl⟩ := surj y
  have h : IsNilpotent (1 - x * b) :=
    mem_nilradical.mp (hp (by rw [mem_ker, map_sub, map_one, map_mul, hy, sub_self]))
  have hu : IsUnit (x * b) := by simpa using h.isUnit_one_sub
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  exact .of_mul_eq_one (b * c) (by rwa [← mul_assoc])

lemma localization_lift [Algebra R A] (M : Submonoid R) [IsLocalization M A]
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp (algebraMap R A)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp (algebraMap R A) = r := by
  have := local_of_nil surj hp
  have hr (x : M) : IsUnit (r x) := by
    rw [← isUnit_map_iff p, ← comp_apply, h]
    exact (IsLocalization.map_units _ x).map a
  let b : A →+* B := IsLocalization.lift hr
  have hb : b.comp (algebraMap R A) = r := RingHom.ext (IsLocalization.lift_eq hr)
  exact ⟨b, IsLocalization.ringHom_ext M (by rw [RingHom.comp_assoc, hb, h]), hb⟩

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

set_option exponentiation.threshold 6000

abbrev p := (10:ℕ)^1300

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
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

variable (X) [IsIntegral X]

variable {X}

namespace Hom

lemma genericPoint_map {X : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec Y)

open Scheme.pt

end Hom
end AlgebraicGeometry.Scheme
end
end
end


