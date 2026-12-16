-- Prove2me | Definitions.hex_ec.hex_79.Def_OAIQ843VT010
-- name    : OAIQ843VT010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T23:55:39.589634+00:00
-- url     : https://prove2.me/theorems/ec79cb07-92ec-5f1b-b2bf-5bd9e9b4c746
-- title:
--   Definitions bundle OAIQ843VT010 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 910 declarations of OpenAI's Lean: 291 definitions, 17 inductive types or structures, 55 instances and 547 theorems. The definitions and types are `AlgebraicGeometry.Scheme.Hom.coordDir`, `AlgebraicGeometry.Scheme.Hom.derivRaw`, `AlgebraicGeometry.Scheme.Hom.spSections`, `AlgebraicGeometry.Scheme.Hom.spStalk`, `AlgebraicGeometry.Scheme.pt.prodHomeomorph`, `AlgebraicGeometry.Scheme.pt.prodPair`, `CategoryTheory.IsPullback.ptHomeomorph`, `OAI.NumberTheory.Transcendence.AbSh.Arrow`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.comp`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.const`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.d0`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.id`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.liftSub`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.ofHom`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.restrict`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.sky`, `OAI.NumberTheory.Transcendence.AbSh.D0`, `OAI.NumberTheory.Transcendence.AbSh.D1`, `OAI.NumberTheory.Transcendence.AbSh.Hom.Linear`, `OAI.NumberTheory.Transcendence.AbSh.Hom.arrow`, `OAI.NumberTheory.Transcendence.AbSh.Hom.comp`, `OAI.NumberTheory.Transcendence.AbSh.Hom.d0`, `OAI.NumberTheory.Transcendence.AbSh.Hom.d1`, `OAI.NumberTheory.Transcendence.AbSh.Hom.id`, `OAI.NumberTheory.Transcendence.AbSh.Hom.kernel`, `OAI.NumberTheory.Transcendence.AbSh.Hom.sky`, `OAI.NumberTheory.Transcendence.AbSh.IsOpenSub`, `OAI.NumberTheory.Transcendence.AbSh.Scalar`, `OAI.NumberTheory.Transcendence.AbSh.Subgroups`, `OAI.NumberTheory.Transcendence.AbSh.coact`, `OAI.NumberTheory.Transcendence.AbSh.compHom`, `OAI.NumberTheory.Transcendence.AbSh.scalarInt`, `OAI.NumberTheory.Transcendence.AbSh.sky`, `OAI.NumberTheory.Transcendence.AbSh.sub`, `OAI.NumberTheory.Transcendence.AbSh.subtype`, `OAI.NumberTheory.Transcendence.CDGA.Hom.cx`, `OAI.NumberTheory.Transcendence.CDGA.cup`, `OAI.NumberTheory.Transcendence.CDGA.cx`, `OAI.NumberTheory.Transcendence.CDGA.only.ofSingle`, `OAI.NumberTheory.Transcendence.Cx.Hom.inverse` and 268 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Deep_CDGA_Cx`, `Transcendence_Deep_Comonad_Algebra`, `Transcendence_Deep_Comonad_Geom`, `Transcendence_Geo_An_Eval`, `Transcendence_Geo_An_Plots`, `Transcendence_Geo_An_Polynomial`, `Transcendence_Geo_An_Proper`, `Transcendence_Geo_An_Separated`, `Transcendence_Geo_Cx_Actions`, `Transcendence_Geo_Cx_Basic`, `Transcendence_Geo_Cx_Exact`, `Transcendence_Geo_Cx_Fiber`, `Transcendence_Geo_Cx_Ops`, `Transcendence_Geo_Cx_Pairing`, `Transcendence_Geo_Cx_SemiBase`, `Transcendence_Geo_Cx_Shift`, `Transcendence_Geo_Cx_Tower`, `Transcendence_Geo_ModSh_BC`, `Transcendence_Geo_ModSh_Coact`, `Transcendence_Geo_ModSh_IsPush`, `Transcendence_Geo_ModSh_Pull`, `Transcendence_Geo_ModSh_Push`, `Transcendence_Geo_Point_Local`, `Transcendence_Geo_Proj_UnitOpen`, `Transcendence_Geo_QC_Push`, `Transcendence_Geo_QC_Scalar`, `Transcendence_Geo_Smooth_Affine`, `Transcendence_Geo_Smooth_Closed`, `Transcendence_Geo_Smooth_Difference`, `Transcendence_Geo_Smooth_Dimension`, `Transcendence_Geo_Smooth_DimensionSmooth`, `Transcendence_Geo_Topos_AbArrow`, `Transcendence_Geo_Topos_AssocCx`, `Transcendence_Geo_Topos_CxSh`, `Transcendence_Geo_Topos_GIter`, `Transcendence_Geo_Topos_Linear`, `Transcendence_Geo_Topos_Push`, `Transcendence_Geo_Topos_PushCx`, `Transcendence_Geo_Topos_Step`, `Transcendence_ToposInterop_Sheaves`.
--
--   **Imports.** It imports the bundles `OAIQ843VT005` and `OAIQ843VT006` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ843VT014`, `OAIQ843VT015` and `OAIQ843VT016`; the proofs of `OAI_NumberTheory_Vojta_Geometry_integralFiniteness` and `OAI_NumberTheory_Vojta_Geometry_thresholds_valid`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_35.hex_c6.Def_OAIQ843VT005
import Definitions.hex_73.hex_76.Def_OAIQ843VT006

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Cx.moduleH _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

section
variable {x y : X.E i}

lemma cl_eq_cl (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl x = X.cl y ↔ X.Bdry (x - y) := by
  rw [← sub_eq_zero, ← cl_sub hx hy, cl_eq_zero (hx.sub hy)]

end

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Actions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar actions on Cx and natural transformations

* `X.Scalar R`, `Cx.ScalarF R P` give module structures on complexes,
  respectively diagrams of complexes. They supply the instance on
  terms and cohomology. When constructing instances take care about
  definitional compatibility with the canonical ℤ-module when R=ℤ.
  The canonical instance `X.scalarInt` can be activated locally;
  `moduleH` is defeq-compatible for this instance. Avoid *assuming*
  an abstract `[X.Scalar ℤ]` (would create a diamond).
* `f.Linear R`, `f.Semilinear σ` each unfold to ∀ i r x, ... .
  Use `rw [h]` or `simp [h.map_smul, h.H_smul]`. Use `f.HLinear h i`
  for the induced linear map.
* `NatX P Q` for mixed-universe natural transformations.

-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {i j : ℤ} {R S T : Type*} [Ring R] [Ring S] [Ring T]

section
variable [X.Scalar R]

instance moduleHComm [X.Scalar S] [SMulCommClass R S (X.E i)] :
    SMulCommClass R S (X.H i) where
  smul_comm r s a := by
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    simp only [← cl_smul _ hx, ← cl_smul _ (hx.smul _)]
    rw [smul_comm r s x]

end

namespace Hom

variable {f : X ⟶ₖ Y}

section
variable [X.Scalar R] [Y.Scalar R]

lemma Linear.H_smul (h : f.Linear R) (r : R) (a : X.H i) :
    f.H i (r • a) = r • f.H i a :=
  h.semi.H_smul _ _

end

end Hom

variable {C D : Type*} [Category* C] [Category* D]

@[implicit_reducible]
def ScalarF.comp (R : Type*) [Ring R] (F : D ⥤ C) (P : C ⥤ Cx) [ScalarF R P] :
    ScalarF R (F ⋙ P) where
  scalar i := inferInstanceAs ((P.obj (F.obj i)).Scalar R)
  linear f := ScalarF.linear (F.map f)

@[simp] lemma linear_map (P : C ⥤ Cx) [ScalarF R P] {i j : C} (f : i ⟶ j) :
    (P.map f).Linear R := ScalarF.linear f

/-- A natural transformation between diagrams, possibly in different universes. -/
structure NatX (P : C ⥤ Cx.{u}) (Q : C ⥤ Cx.{v}) where
  app (i : C) : P.obj i ⟶ₖ Q.obj i
  naturality {i j : C} (f : i ⟶ j) :
    (Q.map f).comp (app i) = (app j).comp (P.map f)

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}}

namespace NatX

lemma naturality_apply (α : NatX P Q) {a b : C} (f : a ⟶ b) (x : (P.obj a).E i) :
    (Q.map f).f i ((α.app a).f i x) = (α.app b).f i ((P.map f).f i x) :=
  congrArg (fun g => g.f i x) (α.naturality f)

lemma app_injective : Function.Injective (app : NatX P Q → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext]
lemma ext {α β : NatX P Q} (h : ∀ a, α.app a = β.app a) : α = β :=
  app_injective (funext h)

def id (P : C ⥤ Cx) : NatX P P where
  app _ := Hom.id _
  naturality _ := rfl

def comp (β : NatX Q V) (α : NatX P Q) : NatX P V where
  app i := (β.app i).comp (α.app i)
  naturality f := by rw [← Hom.comp_assoc, β.naturality, Hom.comp_assoc, α.naturality, ← Hom.comp_assoc]

@[simp] lemma id_app (i : C) : (id P).app i = Hom.id _ := rfl
@[simp] lemma comp_app (β : NatX Q V) (α : NatX P Q) (i : C) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_comp (α : NatX P Q) : (id Q).comp α = α := rfl
@[simp] lemma comp_id (α : NatX P Q) : α.comp (id P) = α := rfl

instance instZero : Zero (NatX P Q) := ⟨⟨0, by simp⟩⟩
instance instAdd : Add (NatX P Q) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance instNeg : Neg (NatX P Q) :=
  ⟨fun α => ⟨-α.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance instSub : Sub (NatX P Q) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance instSMulNat : SMul ℕ (NatX P Q) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance instSMulInt : SMul ℤ (NatX P Q) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp [naturality_apply]⟩⟩

@[simp] lemma zero_app (i : C) : (0 : NatX P Q).app i = 0 := rfl
@[simp] lemma add_app (α β : NatX P Q) (i : C) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : NatX P Q) (i : C) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : NatX P Q) (i : C) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : NatX P Q) (i : C) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : NatX P Q) (i : C) : (n • α).app i = n • α.app i := rfl

def whisker (α : NatX P Q) (F : D ⥤ C) : NatX (F ⋙ P) (F ⋙ Q) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)

@[simp] lemma whisker_app (α : NatX P Q) (F : D ⥤ C) (i : D) :
    (α.whisker F).app i = α.app (F.obj i) := rfl

section
variable {Q : C ⥤ Cx.{u}}

def toNatTrans (α : NatX P Q) : P ⟶ Q where
  app := α.app
  naturality _ _ f := (α.naturality f).symm

def ofNatTrans (α : P ⟶ Q) : NatX P Q where
  app := α.app
  naturality f := (α.naturality f).symm

@[simp] lemma toNatTrans_app (α : NatX P Q) (i : C) :
    α.toNatTrans.app i = α.app i := rfl
@[simp] lemma ofNatTrans_app (α : P ⟶ Q) (i : C) : (ofNatTrans α).app i = α.app i := rfl
@[simp] lemma of_toNatTrans (α : NatX P Q) : ofNatTrans α.toNatTrans = α := rfl
@[simp] lemma to_ofNatTrans (α : P ⟶ Q) : (ofNatTrans α).toNatTrans = α := rfl

end

end NatX

attribute [local instance] scalarInt

lemma Hom.linear_int (f : X ⟶ₖ Y) : f.Linear ℤ :=
  fun i => map_zsmul (f.f i)

@[implicit_reducible]
def ScalarF.int (P : C ⥤ Cx) : ScalarF ℤ P where
  linear _ := Hom.linear_int _

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Pairing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pairings of complexes

`Pairing X Y Z` consists of bi-additive operations indexed by three
degrees, with Leibniz rule. Use `p.f h x y`, `p.leibniz h hi hj hk x y`
where h : i+j=k and hi : i+1 = i', etc.
The induced pairing `p.H h` on cohomology satisfies `p.H_cl`.
Naturality `p.Maps q a b c` and associativity `p.Assoc q r s`
descend to cohomology (`.H` methods).
`p.flip` is the Koszul transpose; graded commutativity means
`p.flip = p`. Also: pre/post-composition, bilinearity over scalars,
DGA laws, pairings of diagrams (`PairingF`).

`Cx.biAdd` makes a bi-additive map `A →+ B →+ C` from bi-additivity.
`Cx.sign : ℤ → ℤ` is (-1)^i; use `sign i • ...`.
-/

section
noncomputable section

open CategoryTheory
universe u v w u' v' w'

namespace OAI.NumberTheory.Transcendence.Cx

/-- (-1)^i. -/
def sign (i : ℤ) : ℤ := i.negOnePow

variable {i j k : ℤ}

@[simp] lemma sign_zero : sign 0 = 1 := rfl
@[simp] lemma sign_one : sign 1 = -1 := rfl
lemma sign_add (i j : ℤ) : sign (i+j) = sign i * sign j :=
  congrArg Units.val (Int.negOnePow_add i j)
lemma sign_sub (i j : ℤ) : sign (i-j) = sign i * sign j :=
  congrArg Units.val (Int.negOnePow_sub i j)
@[simp] lemma sign_neg (i : ℤ) : sign (-i) = sign i :=
  congrArg Units.val (Int.negOnePow_neg i)
@[simp] lemma sign_add_one (i : ℤ) : sign (i+1) = -sign i :=
  congrArg Units.val (Int.negOnePow_succ i)
@[simp] lemma sign_sub_one (i : ℤ) : sign (i-1) = -sign i := by simp [sign_sub]
lemma sign_eq_of_even (h : Even (i-j)) : sign i = sign j :=
  congrArg Units.val ((Int.negOnePow_eq_iff i j).mpr h)
@[simp] lemma sign_mul_self (i : ℤ) : sign i * sign i = 1 := by
  rw [← sign_sub, sub_self, sign_zero]

section
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

@[simp] lemma sign_smul_sign_smul (i : ℤ) (x : A) : sign i • sign i • x = x := by
  rw [← mul_smul, sign_mul_self, one_smul]

@[simp] lemma sign_smul_eq_zero (i : ℤ) (x : A) : sign i • x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← sign_smul_sign_smul i x, h, smul_zero], by rintro rfl; simp⟩

/-- Constructor from bi-additivity. -/
@[implicit_reducible] def biAdd (f : A → B → C)
    (left : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (right : ∀ x y y', f x (y + y') = f x y + f x y') :
    A →+ B →+ C where
  toFun x := {
    toFun := f x
    map_add' := right x
    map_zero' := by simpa using (right x 0 0).symm }
  map_add' x x' := AddMonoidHom.ext (left x x')
  map_zero' := AddMonoidHom.ext fun y => show f 0 y = 0 by
    simpa using (left 0 0 y).symm

@[simp] lemma biAdd_apply (f : A → B → C) (left right) (x y) :
    biAdd f left right x y = f x y := rfl

end

/-- Bi-additive cup operation, with Koszul sign Leibniz rule. -/
structure Pairing (X : Cx.{u}) (Y : Cx.{v}) (Z : Cx.{w}) where
  f {i j k : ℤ} (h : i + j = k) : X.E i →+ Y.E j →+ Z.E k
  leibniz {i j k i' j' k' : ℤ} (h : i + j = k) (hi : i+1 = i') (hj : j+1 = j') (hk : k+1 = k')
    (x : X.E i) (y : Y.E j) :
    Z.d hk (f h x y) =
      f (by omega) (X.d hi x) y + sign i • f (by omega) x (Y.d hj y)

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}} {Z' : Cx.{w'}}

namespace Pairing

@[ext] lemma ext {p q : Pairing X Y Z}
    (h : ∀ i j k (e : i + j = k) x y, p.f e x y = q.f e x y) : p = q := by
  cases p; cases q; congr
  funext i j k e
  exact AddMonoidHom.ext fun x => AddMonoidHom.ext (h _ _ _ e x)

section
variable (p : Pairing X Y Z) (h : i + j = k)

@[simp] lemma cycle {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    Z.Cycle (p.f h x y) := by
  unfold Cycle; rw [p.leibniz h rfl rfl, hx.d_zero, hy.d_zero]; simp

lemma bdry_left {x : X.E i} {y : Y.E j} (hx : X.Bdry x) (hy : Y.Cycle y) :
    Z.Bdry (p.f h x y) := by
  obtain ⟨x, rfl⟩ := hx
  refine ⟨p.f (by omega) x y, ?_⟩
  rw [p.leibniz _ (sub_add_cancel _ _) rfl, hy.d_zero]
  simp

lemma bdry_right {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Bdry y) :
    Z.Bdry (p.f h x y) := by
  obtain ⟨y, rfl⟩ := hy
  refine ⟨sign i • p.f (by omega) x y, ?_⟩
  rw [map_zsmul, p.leibniz _ rfl (sub_add_cancel _ _), hx.d_zero]
  simp

-- First descend on the right, for left cycles.
open Classical in
def rightH (p : Pairing X Y Z) (h : i + j = k) (x : X.E i) : Y.H j →+ Z.H k :=
  if hx : X.Cycle x then
    Y.desc (fun y => Z.cl (p.f h x y))
      (by intro y y' hy hy'; simp [hx, hy, hy'])
      (by
        intro y hy
        have b := p.bdry_right h hx hy
        exact (cl_eq_zero b.cycle).mpr b)
  else 0

lemma rightH_cl {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    p.rightH h x (Y.cl y) = Z.cl (p.f h x y) := by
  rw [rightH, dite_eq_left hx, desc_cl _ _ _ hy]

/-- Induced pairing in cohomology. -/
def H (p : Pairing X Y Z) (h : i + j = k) : X.H i →+ Y.H j →+ Z.H k :=
  X.desc (p.rightH h)
    (by
      intro x x' hx hx'
      apply H_ext
      intro y hy
      simp [rightH_cl, hx, hx', hy])
    (by
      intro x hx
      apply H_ext
      intro y hy
      have b := p.bdry_left h hx hy
      rw [rightH_cl _ _ hx.cycle hy]
      exact (cl_eq_zero b.cycle).mpr b)

@[simp] lemma H_cl {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    p.H h (X.cl x) (Y.cl y) = Z.cl (p.f h x y) := by
  rw [H, desc_cl _ _ _ hx, rightH_cl _ _ hx hy]

/-- Koszul transpose. -/
def flip (p : Pairing X Y Z) : Pairing Y X Z where
  f {i j _} h := sign (i*j) • (p.f ((add_comm j i).trans h)).flip
  leibniz {i j k i' j' _} h hi hj hk y x := by
    subst i'; subst j'
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.flip_apply, map_zsmul]
    rw [p.leibniz _ rfl rfl, add_mul, one_mul, mul_add, mul_one,
      sign_add, sign_add, smul_add, add_comm]
    simp only [mul_smul]
    rw [smul_comm (sign i), sign_smul_sign_smul]

@[simp] lemma flip_f_apply (y : Y.E i) (x : X.E j) :
    p.flip.f h y x = sign (i*j) • p.f (by omega) x y := rfl

@[simp] lemma flip_flip : p.flip.flip = p := by
  ext i j k h x y
  simp [mul_comm i j]

@[simp] lemma flip_H_apply (y : Y.H i) (x : X.H j) :
    p.flip.H h y x = sign (i*j) • p.H (by omega) x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

/-- Naturality square. -/
def Maps (p : Pairing X Y Z) (q : Pairing X' Y' Z')
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (c : Z ⟶ₖ Z') : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) x y,
    c.f k (p.f h x y) = q.f h (a.f i x) (b.f j y)

section
variable {p} {q : Pairing X' Y' Z'} {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} {c : Z ⟶ₖ Z'}

lemma Maps.flip (m : p.Maps q a b c) : p.flip.Maps q.flip b a c := by
  intro i j k h y x
  rw [flip_f_apply, flip_f_apply, map_zsmul, m]

lemma Maps.comp {X'' : Cx} {Y'' : Cx} {Z'' : Cx} {r : Pairing X'' Y'' Z''}
    {a' : X' ⟶ₖ X''} {b' : Y' ⟶ₖ Y''} {c' : Z' ⟶ₖ Z''}
    (n : q.Maps r a' b' c') (m : p.Maps q a b c) :
    p.Maps r (a'.comp a) (b'.comp b) (c'.comp c) := by
  intro i j k h x y
  simp only [Hom.comp_f, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [m, n]

end

def pre (p : Pairing X Y Z) (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y) : Pairing X' Y' Z where
  f h := biAdd (fun x y => p.f h (a.f _ x) (b.f _ y)) (by simp) (by simp)
  leibniz h hi hj hk x y := by
    simp only [biAdd_apply]
    rw [p.leibniz h hi hj, a.comm, b.comm]

@[simp] lemma pre_f_apply (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y) (x : X'.E i) (y : Y'.E j) :
    (p.pre a b).f h x y = p.f h (a.f i x) (b.f j y) := rfl

def post (p : Pairing X Y Z) (c : Z ⟶ₖ Z') : Pairing X Y Z' where
  f h := biAdd (fun x y => c.f _ (p.f h x y)) (by simp) (by simp)
  leibniz h hi hj hk x y := by
    simp only [biAdd_apply]
    rw [c.comm, p.leibniz h hi hj, map_add, map_zsmul]

@[simp] lemma post_f_apply (c : Z ⟶ₖ Z') (x : X.E i) (y : Y.E j) :
    (p.post c).f h x y = c.f k (p.f h x y) := rfl

@[simp] lemma pre_H_apply (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y) (x : X'.H i) (y : Y'.H j) :
    (p.pre a b).H h x y = p.H h (a.H i x) (b.H j y) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

@[simp] lemma post_H_apply (c : Z ⟶ₖ Z') (x : X.H i) (y : Y.H j) :
    (p.post c).H h x y = c.H k (p.H h x y) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

end

def LeftLinear (p : Pairing X Y Z) (R : Type*) [Ring R] [X.Scalar R] [Z.Scalar R] : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) (r : R) x y, p.f h (r • x) y = r • p.f h x y

def RightLinear (p : Pairing X Y Z) (R : Type*) [Ring R] [Y.Scalar R] [Z.Scalar R] : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) (r : R) x y, p.f h x (r • y) = r • p.f h x y

structure Bilinear (p : Pairing X Y Z) (R : Type*)
    [Ring R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R] : Prop where
  left : p.LeftLinear R
  right : p.RightLinear R

section
variable {R : Type*} [Ring R] [Z.Scalar R] {p : Pairing X Y Z}

lemma LeftLinear.H [X.Scalar R] (hp : p.LeftLinear R) (h : i+j=k) (r : R)
    (x : X.H i) (y : Y.H j) :
    p.H h (r • x) y = r • p.H h x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [← cl_smul _ hx, H_cl _ _ (hx.smul r) hy, H_cl _ _ hx hy, hp, cl_smul _ (p.cycle h hx hy)]

lemma RightLinear.H [Y.Scalar R] (hp : p.RightLinear R) (h : i+j=k) (r : R)
    (x : X.H i) (y : Y.H j) :
    p.H h x (r • y) = r • p.H h x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [← cl_smul _ hy, H_cl _ _ hx (hy.smul r), H_cl _ _ hx hy, hp, cl_smul _ (p.cycle h hx hy)]

end

section
variable {R : Type*} [CommRing R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

def fLinear (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k) :
    X.E i →ₗ[R] Y.E j →ₗ[R] Z.E k :=
  LinearMap.mk₂ R (fun x y => p.f h x y) (by simp) (hp.left h) (by simp) (hp.right h)

def HLinear (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k) :
    X.H i →ₗ[R] Y.H j →ₗ[R] Z.H k :=
  LinearMap.mk₂ R (fun x y => p.H h x y) (by simp) (hp.left.H h) (by simp) (hp.right.H h)

@[simp] lemma fLinear_apply (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k)
    (x : X.E i) (y : Y.E j) : p.fLinear hp h x y = p.f h x y := rfl

@[simp] lemma HLinear_apply (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k)
    (x : X.H i) (y : Y.H j) : p.HLinear hp h x y = p.H h x y := rfl

end

end Pairing

variable {C D : Type*} [Category* C] [Category* D]

/-- Natural pairing of diagrams. -/
@[ext] structure PairingF (P : C ⥤ Cx.{u}) (Q : C ⥤ Cx.{v}) (V : C ⥤ Cx.{w}) where
  app (i : C) : Pairing (P.obj i) (Q.obj i) (V.obj i)
  naturality {i j : C} (f : i ⟶ j) :
    (app i).Maps (app j) (P.map f) (Q.map f) (V.map f)

namespace PairingF

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}}
  {P' : C ⥤ Cx.{u'}} {Q' : C ⥤ Cx.{v'}} {V' : C ⥤ Cx.{w'}}

def flip (p : PairingF P Q V) : PairingF Q P V where
  app i := (p.app i).flip
  naturality f := (p.naturality f).flip

@[simp] lemma flip_app (p : PairingF P Q V) (i : C) : p.flip.app i = (p.app i).flip := rfl
@[simp] lemma flip_flip (p : PairingF P Q V) : p.flip.flip = p := by ext; simp

def pre (p : PairingF P Q V) (a : NatX P' P) (b : NatX Q' Q) : PairingF P' Q' V where
  app i := (p.app i).pre (a.app i) (b.app i)
  naturality f := by
    intro i j k h x y
    rw [Pairing.pre_f_apply, Pairing.pre_f_apply, p.naturality,
      a.naturality_apply, b.naturality_apply]

@[simp] lemma pre_app (p : PairingF P Q V) (a : NatX P' P) (b : NatX Q' Q) (i : C) :
    (p.pre a b).app i = (p.app i).pre (a.app i) (b.app i) := rfl

def post (p : PairingF P Q V) (c : NatX V V') : PairingF P Q V' where
  app i := (p.app i).post (c.app i)
  naturality f := by
    intro i j k h x y
    rw [Pairing.post_f_apply, Pairing.post_f_apply, c.naturality_apply, p.naturality]

@[simp] lemma post_app (p : PairingF P Q V) (c : NatX V V') (i : C) :
    (p.post c).app i = (p.app i).post (c.app i) := rfl

def whisker (p : PairingF P Q V) (F : D ⥤ C) : PairingF (F ⋙ P) (F ⋙ Q) (F ⋙ V) where
  app i := p.app (F.obj i)
  naturality f := p.naturality (F.map f)

@[simp] lemma whisker_app (p : PairingF P Q V) (F : D ⥤ C) (i : D) :
    (p.whisker F).app i = p.app (F.obj i) := rfl

end PairingF
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Ops
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic constructions: products, single

* `X.prod Y`: use `prod.fst`, `prod.snd`, `prod.mk`, not `.1` or raw
  pairs. Thus `ext` + `simp` works on the projections.
  `prod.π₁` and `prod.π₂` are the corresponding cochain maps.
* `pi X`: likewise `pi.eval`, `pi.mk`.
* `single n A`: `A` concentrated in degree `n`. Use `single.val`
  (coordinate, defined any degree), `single.mk n` (in degree n).
  `single.lift` for mapping into, `single.desc` for mapping out.

Cohomology computed by `HEquiv` in each namespace (`prod`, `pi`,
`single`).
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {R S : Type*} [Ring R] [Ring S] {i j k : ℤ}

/-! ## Binary product -/

@[implicit_reducible] def prod (X : Cx) (Y : Cx) : Cx where
  E i := .of (X.E i × Y.E i)
  d h := (X.d h).prodMap (Y.d h)
  d_d _ _ x := Prod.ext (X.d_d _ _ x.1) (Y.d_d _ _ x.2)

instance instScalarProd [X.Scalar R] [Y.Scalar R] : (X.prod Y).Scalar R where
  inst i := inferInstanceAs (Module R (X.E i × Y.E i))
  d_smul _ _ _ := Prod.ext (d_smul ..) (d_smul ..)

namespace prod

def mk (x : X.E i) (y : Y.E i) : (X.prod Y).E i := (x,y)

def fst : (X.prod Y).E i →+ X.E i := AddMonoidHom.fst _ _
def snd : (X.prod Y).E i →+ Y.E i := AddMonoidHom.snd _ _

@[ext]
lemma ext {x y : (X.prod Y).E i} (h₁ : fst x = fst y) (h₂ : snd x = snd y) : x = y :=
  Prod.ext h₁ h₂

@[simp] lemma fst_mk (x : X.E i) (y : Y.E i) : fst (mk x y) = x := rfl
@[simp] lemma snd_mk (x : X.E i) (y : Y.E i) : snd (mk x y) = y := rfl
@[simp] lemma mk_eta (x : (X.prod Y).E i) : mk (fst x) (snd x) = x := rfl

@[simp] lemma fst_d (h : i+1=j) (x : (X.prod Y).E i) :
    fst ((X.prod Y).d h x) = X.d h (fst x) := rfl
@[simp] lemma snd_d (h : i+1=j) (x : (X.prod Y).E i) :
    snd ((X.prod Y).d h x) = Y.d h (snd x) := rfl

@[simp] lemma fst_smul [X.Scalar R] [Y.Scalar R] (r : R) (x : (X.prod Y).E i) :
    fst (r • x) = r • fst x := rfl
@[simp] lemma snd_smul [X.Scalar R] [Y.Scalar R] (r : R) (x : (X.prod Y).E i) :
    snd (r • x) = r • snd x := rfl

def π₁ (X : Cx) (Y : Cx) : X.prod Y ⟶ₖ X where
  f _ := fst
  comm _ _ := rfl
def π₂ (X : Cx) (Y : Cx) : X.prod Y ⟶ₖ Y where
  f _ := snd
  comm _ _ := rfl

@[simp] lemma π₁_f : (π₁ X Y).f i = fst := rfl
@[simp] lemma π₂_f : (π₂ X Y).f i = snd := rfl

@[simp] lemma cycle_fst {x : (X.prod Y).E i} (hx : (X.prod Y).Cycle x) : X.Cycle (fst x) :=
  hx.map (π₁ X Y)
@[simp] lemma cycle_snd {x : (X.prod Y).E i} (hx : (X.prod Y).Cycle x) : Y.Cycle (snd x) :=
  hx.map (π₂ X Y)

lemma cycle_iff (x : (X.prod Y).E i) :
    (X.prod Y).Cycle x ↔ X.Cycle (fst x) ∧ Y.Cycle (snd x) :=
  ⟨fun h => ⟨cycle_fst h, cycle_snd h⟩, fun h => ext h.1 h.2⟩

@[simp] lemma cycle_mk (x : X.E i) (y : Y.E i) :
    (X.prod Y).Cycle (mk x y) ↔ X.Cycle x ∧ Y.Cycle y :=
  cycle_iff _

def lift (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) : Z ⟶ₖ X.prod Y where
  f i := (f.f i).prod (g.f i)
  comm h x := ext (f.comm h x) (g.comm h x)

@[simp] lemma lift_f_apply (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) (z : Z.E i) :
    (lift f g).f i z = mk (f.f i z) (g.f i z) := rfl
@[simp] lemma π₁_lift (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) : (π₁ _ _).comp (lift f g) = f := rfl
@[simp] lemma π₂_lift (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) : (π₂ _ _).comp (lift f g) = g := rfl

def inl (X : Cx) (Y : Cx) : X ⟶ₖ X.prod Y := lift (Hom.id X) 0
def inr (X : Cx) (Y : Cx) : Y ⟶ₖ X.prod Y := lift 0 (Hom.id Y)

@[simp] lemma inl_f_apply (x : X.E i) : (inl X Y).f i x = mk x 0 := rfl
@[simp] lemma inr_f_apply (y : Y.E i) : (inr X Y).f i y = mk 0 y := rfl

def map {X' : Cx} {Y' : Cx} (f : X ⟶ₖ X') (g : Y ⟶ₖ Y') :
    X.prod Y ⟶ₖ X'.prod Y' :=
  lift (f.comp (π₁ _ _)) (g.comp (π₂ _ _))

@[simp] lemma fst_map {X' : Cx} {Y' : Cx} (f : X ⟶ₖ X') (g : Y ⟶ₖ Y') (z : (X.prod Y).E i) :
    fst ((map f g).f i z) = f.f i (fst z) := rfl
@[simp] lemma snd_map {X' : Cx} {Y' : Cx} (f : X ⟶ₖ X') (g : Y ⟶ₖ Y') (z : (X.prod Y).E i) :
    snd ((map f g).f i z) = g.f i (snd z) := rfl

section
variable [X.Scalar R] [Y.Scalar R]

@[simp] lemma linear_π₁ : (π₁ X Y).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_π₂ : (π₂ X Y).Linear R := fun _ _ _ => rfl

end

end prod

/-! ## Products -/

variable {ι : Type*}

@[implicit_reducible] def pi (X : ι → Cx) : Cx where
  E i := .of (∀ a, (X a).E i)
  d h := AddMonoidHom.pi (fun a => ((X a).d h).comp (Pi.evalAddMonoidHom _ a))
  d_d _ _ _ := funext (fun _ => d_d ..)

namespace pi

variable {X : ι → Cx.{u}}

instance instScalar [∀ a, (X a).Scalar R] : (pi X).Scalar R where
  inst i := inferInstanceAs (Module R (∀ a, (X a).E i))
  d_smul _ _ _ := funext (fun _ => d_smul ..)

def mk (x : ∀ a, (X a).E i) : (pi X).E i := x

def eval (a : ι) : (pi X).E i →+ (X a).E i := Pi.evalAddMonoidHom _ a

@[ext] lemma ext {x y : (pi X).E i} (h : ∀ a, eval a x = eval a y) : x = y := funext h

@[simp] lemma eval_mk (x : ∀ a, (X a).E i) (a : ι) : eval a (mk x) = x a := rfl
@[simp] lemma mk_eta (x : (pi X).E i) : mk (fun a => eval a x) = x := rfl

@[simp] lemma eval_d (h : i+1=j) (x : (pi X).E i) (a : ι) :
    eval a ((pi X).d h x) = (X a).d h (eval a x) := rfl
@[simp] lemma eval_smul [∀ a, (X a).Scalar R] (r : R) (x : (pi X).E i) (a : ι) :
    eval a (r • x) = r • eval a x := rfl

def π (X : ι → Cx) (a : ι) : pi X ⟶ₖ X a where
  f _ := eval a
  comm _ _ := rfl
@[simp] lemma π_f (a : ι) : (π X a).f i = eval a := rfl

def lift (f : ∀ a, Y ⟶ₖ X a) : Y ⟶ₖ pi X where
  f i := AddMonoidHom.pi (fun a => (f a).f i)
  comm h x := ext fun a => (f a).comm h x

@[simp] lemma eval_lift (f : ∀ a, Y ⟶ₖ X a) (x : Y.E i) (a : ι) :
    eval a ((lift f).f i x) = (f a).f i x := rfl
@[simp] lemma π_lift (f : ∀ a, Y ⟶ₖ X a) (a : ι) : (π X a).comp (lift f) = f a := rfl

def map {X' : ι → Cx} (f : ∀ a, X a ⟶ₖ X' a) : pi X ⟶ₖ pi X' :=
  lift fun a => (f a).comp (π X a)

@[simp] lemma eval_map {X' : ι → Cx} (f : ∀ a, X a ⟶ₖ X' a) (x : (pi X).E i) (a : ι) :
    eval a ((map f).f i x) = (f a).f i (eval a x) := rfl

section
variable [∀ a, (X a).Scalar R]

@[simp] lemma linear_π (a : ι) : (π X a).Linear R := fun _ _ _ => rfl

end

@[simp] lemma cycle_eval {x : (pi X).E i} (hx : (pi X).Cycle x) (a : ι) :
    (X a).Cycle (eval a x) :=
  hx.map (π X a)

lemma cycle_iff (x : (pi X).E i) :
    (pi X).Cycle x ↔ ∀ a, (X a).Cycle (eval a x) :=
  ⟨cycle_eval, fun h => ext h⟩

lemma bdry_iff (x : (pi X).E i) :
    (pi X).Bdry x ↔ ∀ a, (X a).Bdry (eval a x) := by
  refine ⟨fun h a => h.map (π X a), fun h => ?_⟩
  choose y hy using h
  exact ⟨mk y, ext hy⟩

def HEquiv (X : ι → Cx) (i : ℤ) : (pi X).H i ≃+ (∀ a, (X a).H i) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun a => (π X a).H i) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro m
      obtain ⟨x, hx, rfl⟩ := cl_surj m
      intro h
      rw [cl_eq_zero hx, bdry_iff]
      intro a
      rw [← cl_eq_zero (cycle_eval hx a)]
      exact ((π X a).H_cl hx).symm.trans (congrFun h a)
    · intro m
      choose x hx hx' using fun a => cl_surj (m a)
      have hc : (pi X).Cycle (mk x) := (cycle_iff _).mpr hx
      exact ⟨(pi X).cl (mk x), funext fun a => ((π X a).H_cl hc).trans (hx' a)⟩)

@[simp] lemma HEquiv_apply (m : (pi X).H i) (a : ι) :
    HEquiv X i m a = (π X a).H i m := rfl

@[simp] lemma π_lift_H (f : ∀ a, Y ⟶ₖ X a) (m : Y.H i) (a : ι) :
    (π X a).H i ((lift f).H i m) = (f a).H i m := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_lift]

@[simp] lemma π_map_H {X' : ι → Cx} (f : ∀ a, X a ⟶ₖ X' a) (m : (pi X).H i) (a : ι) :
    (π X' a).H i ((map f).H i m) = (f a).H i ((π X a).H i m) := by simp [map]

end pi

/-! ## Single -/

/-- Support subgroup (all if p, zero otherwise). -/
@[implicit_reducible] def supported (p : Prop) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ¬p → x = 0}
  zero_mem' := fun _ => rfl
  add_mem' hx hy hn := by rw [hx hn, hy hn, add_zero]
  neg_mem' hx hn := by rw [hx hn, neg_zero]

@[implicit_reducible] def supportedSubmodule (R : Type*) [Ring R]
    (p : Prop) (A : Type*) [AddCommGroup A] [Module R A] : Submodule R A where
  __ := supported p A
  smul_mem' _ _ hx hn := by rw [hx hn, smul_zero]

/-- A group in degree n. -/
@[implicit_reducible] def single (n : ℤ) (A : Type*) [AddCommGroup A] : Cx where
  E i := .of (supported (i = n) A)
  d _ := 0
  d_d _ _ _ := rfl

namespace single

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {n : ℤ}

instance instScalarOfModule [Module R A] : (single n A).Scalar R where
  inst i := inferInstanceAs (Module R (supportedSubmodule R (i=n) A))
  d_smul _ r _ := Subtype.ext (smul_zero (A := A) r).symm

/-- Coordinate, valid any degree. -/
def val : (single n A).E i →+ A := (supported (i = n) A).subtype

lemma val_zero_of_ne (x : (single n A).E i) (h : i ≠ n) : val x = 0 := x.2 h

@[ext]
lemma ext {x y : (single n A).E i} (h : val x = val y) : x = y := Subtype.ext h

@[simp] lemma val_smul [Module R A] (r : R) (x : (single n A).E i) :
    val (r • x) = r • val x := rfl

lemma subsingleton (h : i ≠ n) : Subsingleton ((single n A).E i) :=
  ⟨fun x y => ext ((val_zero_of_ne x h).trans (val_zero_of_ne y h).symm)⟩

def mk' (x : A) (h : i ≠ n → x = 0) : (single n A).E i := ⟨x, h⟩
@[simp] lemma val_mk' (x : A) (h : i ≠ n → x = 0) : val (mk' x h) = x := rfl

def mk (n : ℤ) : A →+ (single n A).E n where
  toFun x := mk' x fun hn => (hn rfl).elim
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma val_mk (n : ℤ) (x : A) : val (mk n x) = x := rfl
@[simp] lemma mk_val (x : (single n A).E n) : mk n (val x) = x := rfl

@[simp] lemma d (h : i+1=j) : (single n A).d h = 0 := rfl
@[simp] lemma cycle (x : (single n A).E i) : (single n A).Cycle x := rfl
@[simp] lemma bdry (x : (single n A).E i) : (single n A).Bdry x ↔ x = 0 := by
  simp [Bdry, eq_comm]

def map (n : ℤ) (f : A →+ B) : single n A ⟶ₖ single n B where
  f _ := {
    toFun := fun x => mk' (f (val x)) (fun h => by rw [val_zero_of_ne x h, map_zero])
    map_zero' := ext (map_zero f)
    map_add' _ _ := ext (map_add f _ _) }
  comm _ _ := by ext; simp

@[simp] lemma val_map (f : A →+ B) (x : (single n A).E i) :
    val ((map n f).f i x) = f (val x) := rfl
@[simp] lemma map_mk (f : A →+ B) (x : A) :
    (map n f).f n (mk n x) = mk n (f x) := rfl
@[simp] lemma map_id : map n (AddMonoidHom.id A) = Hom.id _ := rfl
@[simp] lemma map_comp (f : A →+ B) (g : B →+ C) :
    map n (g.comp f) = (map n g).comp (map n f) := rfl

def desc (f : A →+ X.E n) (hf : ∀ a, X.Cycle (f a)) : single n A ⟶ₖ X where
  f i := if h : i = n then h.symm ▸ f.comp (val (i := n) (n := n)) else 0
  comm {i j} h x := by
    rw [d, AddMonoidHom.zero_apply, map_zero]
    by_cases hi : i = n
    · subst i
      rw [dite_eq_left rfl]
      exact (hf _).d_zero h
    · simp [hi]

@[simp] lemma desc_f (f : A →+ X.E n) (hf : ∀ a, X.Cycle (f a)) :
    (desc f hf).f n = f.comp val := by
  unfold desc; simp

def HEquiv (n : ℤ) (A : Type*) [AddCommGroup A] : (single n A).H n ≃+ A := by
  let f := (single n A).desc (fun x : (single n A).E n => val x)
    (by simp) (by simp)
  exact {
    f with
    invFun := fun a => (single n A).cl (mk n a)
    left_inv := by
      intro a
      obtain ⟨x, hx, rfl⟩ := cl_surj a
      simp [f]
    right_inv := by intro a; simp [f] }

@[simp] lemma HEquiv_cl (x : (single n A).E n) :
    HEquiv n A ((single n A).cl x) = val x := by
  simp [HEquiv]

@[simp] lemma HEquiv_smul [Module R A] (r : R) (x : (single n A).H n) :
    HEquiv n A (r • x) = r • HEquiv n A x := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [← cl_smul _ hx, HEquiv_cl, HEquiv_cl, val_smul]

def pairing {m l : ℤ} (h : m+n=l) (f : A →+ B →+ C) :
    Pairing (single m A) (single n B) (single l C) where
  f {i j k} g := biAdd
    (fun x y => mk' (f (val x) (val y)) (by
      intro hk
      by_cases hi : i = m
      · rw [val_zero_of_ne y (by omega), map_zero]
      · simp [val_zero_of_ne x hi]))
    (by intros; ext; simp) (by intros; ext; simp)
  leibniz _ _ _ _ _ _ := by ext; simp

@[simp] lemma val_pairing {m l : ℤ} (h : m+n=l) (f : A →+ B →+ C) (g : i+j=k)
    (x : (single m A).E i) (y : (single n B).E j) :
    val ((pairing h f).f g x y) = f (val x) (val y) := rfl

/-- Multiplication pairing. -/
def mul (R : Type*) [Ring R] : Pairing (single 0 R) (single 0 R) (single 0 R) :=
  pairing rfl (biAdd (· * ·) add_mul mul_add)

@[simp] lemma val_mul (g : i+j=k) (x : (single 0 R).E i) (y : (single 0 R).E j) :
    val ((mul R).f g x y) = val x * val y := rfl

end single

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_CDGA_Cx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instBot _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instInfSet _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instMin _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instSetLikeCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.instTop _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instModulePiece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instSMulPiece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_addSubgroup _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_bot _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_deg0 _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_iInf _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_inf _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_piece _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_sInf _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.mem_top _root_.OAI.NumberTheory.Transcendence.CDGA.DGIdeal.sign_mem_iff _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.coe_pieceMap _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_Dx _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_of _root_.OAI.NumberTheory.Transcendence.Diff.Allows.map_ι _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_base _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.Allows.pieceMap_gen _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dlog_mem _root_.OAI.NumberTheory.Transcendence.Diff.Dx_eq_zero _root_.OAI.NumberTheory.Transcendence.Diff.Dx_mem _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_of _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.gaLift_ι _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_Dx _root_.OAI.NumberTheory.Transcendence.Diff.IsMap.lift_of _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_base _root_.OAI.NumberTheory.Transcendence.Diff.algebraMap_of _root_.OAI.NumberTheory.Transcendence.Diff.base_smul _root_.OAI.NumberTheory.Transcendence.Diff.base_smul_piece _root_.OAI.NumberTheory.Transcendence.Diff.coe_base _root_.OAI.NumberTheory.Transcendence.Diff.coe_dlog₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_dx₁ _root_.OAI.NumberTheory.Transcendence.Diff.coe_gen _root_.OAI.NumberTheory.Transcendence.Diff.coe_smul _root_.OAI.NumberTheory.Transcendence.Diff.d_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.d_Dx _root_.OAI.NumberTheory.Transcendence.Diff.d_of _root_.OAI.NumberTheory.Transcendence.Diff.diff_base _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_of _root_.OAI.NumberTheory.Transcendence.Diff.gaMap_ι _root_.OAI.NumberTheory.Transcendence.Diff.gen_dlog _root_.OAI.NumberTheory.Transcendence.Diff.gen_dx _root_.OAI.NumberTheory.Transcendence.Diff.of_mem _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dlog _root_.OAI.NumberTheory.Transcendence.Diff.sign_Dx _root_.OAI.NumberTheory.Transcendence.Diff.sign_of _root_.OAI.NumberTheory.Transcendence.Diff.ι_dlog _root_.OAI.NumberTheory.Transcendence.Diff.ι_dx _root_.OAI.NumberTheory.Transcendence.Diff.ι_mem _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_symm_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.imAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_zero _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_id _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_inc_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairHom_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairRing_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pair_eta _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pow _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_zero _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_base_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_deg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_mem _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul_piece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_component _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.genSL_apply _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_gen_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_mem _root_.OAI.NumberTheory.Transcendence.GA.Graded.proj_mem _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_im _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_re _root_.OAI.NumberTheory.Transcendence.GA.Jet.coe_up _root_.OAI.NumberTheory.Transcendence.GA.Jet.im_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.re_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.δ_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Underlying complex

Bridge between weakly graded total rings and cochain complexes.

* `A.cx` has terms the actual pieces. Elements coerce to the total ring
  (`simp` lemmas here and on `GA.Piece`).
* `φ.cx` is the induced cochain map.
* `A.cup` is multiplication, with `cup_DGA`, `cup_flip`, `φ.cup`.
* `A.scalar f` for `f : R →+* A.constants` is an action through
  multiplication (so mind the ℤ case; see docstring).
* `A.singleMap` induces a cochain map from a ring in degree zero.
-/

section

namespace OAI.NumberTheory.Transcendence.CDGA

/-- Complex on the actual designated pieces. -/
@[implicit_reducible] def cx (A : CDGA) : Cx where
  E i := .of (A.Piece i)
  d := A.diff
  d_d := A.diff_diff

variable {A B C : CDGA} {i j k : ℤ}

instance instCoeOutCarrierECxCarrier : CoeOut (A.cx.E i) A := ⟨GA.Piece.val⟩

instance instCommRingCarrierECxOfNatInt : CommRing (A.cx.E 0) := (inferInstance : CommRing A.deg0)

instance instModuleDeg0CarrierECx : Module A.deg0 (A.cx.E i) := (inferInstance : Module A.deg0 (A.Piece i))

@[ext] lemma e_ext {x y : A.cx.E i} (h : (x : A) = y) : x = y := GA.Piece.ext h

-- These coercion lemmas accompany those for Piece itself, to match
-- discrimination keys when the type is syntactically a Cx term.
@[simp] lemma cx_val_zero : ((0 : A.cx.E i) : A) = 0 := rfl

@[simp] lemma cx_val_add (x y : A.cx.E i) :
    (↑(x + y) : A) = (x : A) + y := rfl

@[simp] lemma cx_val_sub (x y : A.cx.E i) :
    (↑(x - y) : A) = (x : A) - y := rfl

@[simp] lemma cx_val_neg (x : A.cx.E i) : (↑(-x) : A) = -(x : A) := rfl

@[simp] lemma cx_val_one : ((1 : A.cx.E 0) : A) = 1 := rfl

@[simp] lemma cx_val_mul (x y : A.cx.E 0) :
    (↑(x * y) : A) = (x : A) * y := rfl

@[simp] lemma cx_val_nsmul (n : ℕ) (x : A.cx.E i) :
    (↑(n • x) : A) = n • (x : A) := rfl

@[simp] lemma cx_val_zsmul (n : ℤ) (x : A.cx.E i) :
    (↑(n • x) : A) = n • (x : A) := rfl

@[simp] lemma cx_val_sum {ι} (s : Finset ι) (f : ι → A.cx.E i) :
    (↑(∑ k ∈ s, f k) : A) = ∑ k ∈ s, (f k : A) :=
  map_sum (A.incl i) f s

@[simp] lemma cx_val_smul (r : A.deg0) (x : A.cx.E i) :
    (↑(r • x) : A) = r • (x : A) := rfl

@[simp] lemma cx_val_d (h : i + 1 = j) (x : A.cx.E i) :
    (A.cx.d h x : A) = A.d x := rfl

namespace Hom

/-- Induced map on complexes. -/
def cx (φ : A.Hom B) : A.cx ⟶ₖ B.cx where
  f := φ.component
  comm h x := (φ.map_diff h x).symm

@[simp] lemma cx_val_f (φ : A.Hom B) (x : A.cx.E i) :
    (φ.cx.f i x : B) = φ.f x := rfl

@[simp] lemma cx_one (φ : A.Hom B) : φ.cx.f 0 1 = 1 := e_ext (map_one φ.f)

@[simp] lemma id_cx : (id A).cx = .id _ := rfl

@[simp] lemma comp_cx (ψ : B.Hom C) (φ : A.Hom B) :
    (ψ.comp φ).cx = ψ.cx.comp φ.cx := rfl

end Hom

/-! ## Cup -/

end OAI.NumberTheory.Transcendence.CDGA

namespace OAI.NumberTheory.Transcendence.GA

variable (A : GA) {i j : ℤ} {x y : A}

lemma cxSign (i : ℤ) : Cx.sign i = if Odd i then -1 else 1 := by
  split
  · rw [Cx.sign_eq_of_even (j := 1), Cx.sign_one]
    exact (show Odd i from ‹_›).sub_odd odd_one
  · rw [Cx.sign_eq_of_even (j := 0), Cx.sign_zero]
    rw [sub_zero]
    exact Int.not_odd_iff_even.mp ‹_›

lemma sign_eq (hx : x ∈ A.deg i) : A.sign x = Cx.sign i • x := by
  rw [A.sign_piece hx, cxSign]
  split <;> simp

end OAI.NumberTheory.Transcendence.GA

namespace OAI.NumberTheory.Transcendence.CDGA

variable {A B : CDGA} {i j k : ℤ}

lemma d_mul_degree {x : A} (hx : x ∈ A.deg i) (y : A) :
    A.d (x * y) = A.d x * y + Cx.sign i • (x * A.d y) := by
  rw [A.d_mul, A.sign_eq hx, smul_mul_assoc]

/-- Cup pairing from multiplication. -/
def cup (A : CDGA) : Cx.Pairing A.cx A.cx A.cx where
  f h := Cx.biAdd (fun x y => ⟨_, A.mul_mem_of_add_eq h x.property y.property⟩)
    (fun x x' y => e_ext (add_mul x.val x'.val y.val))
    (fun x y y' => e_ext (mul_add x.val y.val y'.val))
  leibniz _ _ _ _ x y := e_ext (d_mul_degree x.property y)

@[simp] lemma coe_cup (h : i + j = k) (x : A.cx.E i) (y : A.cx.E j) :
    (A.cup.f h x y : A) = (x : A) * y := rfl

/-! ## Scalars -/

variable {R S : Type*} [Ring R] [Ring S]

@[simp] lemma cx_val_const_smul (r : A.constants) (x : A.cx.E i) :
    (↑(r • x) : A) = r • (x : A) := rfl


/-! ## Bounds and concentration -/

namespace only

variable (K : Type*) [CommRing K]

@[simp] lemma d (h : i + 1 = j) : (only K).cx.d h = 0 := rfl

def ofSingle : Cx.single 0 K ⟶ₖ (only K).cx where
  f i := (only K).toPiece i Cx.single.val fun x =>
    (GA.mem_only_deg K _ i).mpr (or_iff_not_imp_left.mpr fun hi =>
      Cx.single.val_zero_of_ne x hi)
  comm _ _ := rfl

end only

end OAI.NumberTheory.Transcendence.CDGA
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Comonad_Algebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra structures on Godement germs

The Godement comonad operates on algebraic structures. This file gives
instances for rings, modules and some related structures.

Only *germ scalars* get module instances. For constant scalars one may
restrict along the map into germ scalars (not an instance: these can
overlap when constant scalars happen to be a germ type themselves).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {R : S.pt → Type*}
variable {U : S.Obj} {p : S.pt}

instance instCommSemiring [∀ q, CommSemiring (A q)] : CommSemiring (G A p) where

instance instModule [∀ q, Semiring (R q)] [∀ q, AddCommMonoid (A q)] [∀ q, Module (R q) (A q)] :
    Module (G R p) (G A p) where
  zero_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_zero x, ← germ_smul]
    simp
  add_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, add_smul]

/-! ## Maps -/

/-! ## Additive sheaves -/

end OAI.NumberTheory.Transcendence.Site.G
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Comonad_Geom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Functoriality across sites of the Godement comonad

We construct the maps `gMap` that move germs through a geometric morphism,
and prove compatibility with the comonad structure, coalgebras, base change,
and algebra.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable (f : Geom S T)
variable {p : S.pt} {U : T.Obj} {D : S.Obj}

theorem sheets_gMap :
    (f.pullSheets (G.sheets A)).Map (G.sheets _) (fun _ => f.gMap) :=
  (Sheets.map_iff_coact ..).2 (by simp [f.coact_pull, f.dup_gMap])

/-! ## Germ maps over a geometric morphism -/

variable {X : S.pt → Type*} {Y : S.pt → Type*}

variable (m : ∀ p, A (f p) → X p)

theorem sheets_gOver :
    (f.pullSheets (G.sheets A)).Map (G.sheets X) (fun _ => f.gOver m) :=
  (G.sheets_map m).comp f.sheets_gMap

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_An_Plots
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Analytic.Conjugate.instPlots _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCategory _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCoeSortType _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instFunLikeHomCarrier_1 _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instRegAdd _root_.OAI.NumberTheory.Transcendence.Analytic.instRegInv₀Complex _root_.OAI.NumberTheory.Transcendence.Analytic.instRegMul _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Smooth and holomorphic plots on complex points

The absolute topology on complex points has an enhancement with smooth and
holomorphic plots. Like the topology this is functorial and final for maps
from affine tests `Sp R`. On an affine test one considers all the coordinates
from the ring. It induces plots on each relative complex point space
`π.An s` by the usual subtype instance.

On singular and nonreduced varieties this captures maps **from** manifolds.
Do not expect functions regular on plots to be the correct structure sheaf.
-/

section

noncomputable section

open CategoryTheory Filter Topology OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X Y S S' : Scheme.{0}} {k : Reg}

namespace Sp

variable {R : Type} [CommRing R]

variable {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

theorem regAt_pt_iff {x : T → R →+* ℂ} :
    RegAt k (fun t => Sp.pt (x t)) t ↔ RegAt k (fun t => (x t : R → ℂ)) t := by
  rw [regAt_point_iff]
  simp only [Sp.toRingHom_pt]

end Sp

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Point_Local
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points valued in a local ring

Here we spell out a working interface between points (`X.pt`) and stalks
(`X.Os`), including evaluation of raw functions and regularity. The results
are classical; we build directly on Mathlib's `fromSpecStalk` API.

`x.support` (for `x : X.pt A` with A local) is the image of the closed point,
i.e., the point in the underlying space of X that we picture as
"where x lives". We can evaluate there in multiple ways:

* `x.eval` evaluates raw functions
* `x.evalOs`, `x.evalOs'` are for evaluation on the stalk itself
* `X.ptOs y` is the tautological local point at y with values in the stalk

Support and evaluation on all raw functions are natural with respect to
local maps of local rings. Evaluation of regular functions is natural
with respect to arbitrary maps of local rings.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

/-! ## Raw coordinates for spectra -/

namespace Scheme.Hom

lemma ext_spCoord (f g : X ⟶ Sp R) (h : ∀ r, f.spCoord r = g.spCoord r) : f = g := by
  apply ext_local_pt
  intro A _ _ x
  refine Sp.ptEquiv.injective (RingHom.ext fun r => ?_)
  change (f.pt x).toRingHom r = _
  rw [← eval_spCoord, h, eval_spCoord]; rfl

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_An_Eval
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCategory _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCoeSortType _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instFunLikeHomCarrier_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characterizing the analytic topology via regular functions

* Support to the underlying scheme is continuous.
* Locally-defined regular functions give holomorphic functions on complex points.
* Convergence iff convergence of supports and convergence on regularly defined raws.
* Criteria for continuity and regularity.
* Maps for open immersions are local charts.
* Compatibility with binary products and fiber products.

All of this is absolute and without finiteness hypotheses.
-/

section
noncomputable section

open CategoryTheory Topology Filter OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {R : Type} [CommRing R] {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

namespace Scheme.Hom

variable (f : X ⟶ Y)

theorem isClosedEmbedding_pt [IsClosedImmersion f] :
    IsClosedEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isClosedEmbedding.isClosed_range.preimage pt.continuous_support

end Scheme.Hom

namespace Scheme.pt
open CategoryTheory.Limits

def prodPair (x : X.pt ℂ) (y : Y.pt ℂ) : (X ⨯ Y).pt ℂ :=
  ⟨prod.lift x.hom y.hom⟩

lemma fst_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.fst (prodPair x y) = x := pt.ext (prod.lift_fst ..)
lemma snd_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.snd (prodPair x y) = y := pt.ext (prod.lift_snd ..)

lemma prodPair_eq (z : (X ⨯ Y).pt ℂ) :
    prodPair (Hom.pt prod.fst z) (Hom.pt prod.snd z) = z :=
  pt.ext (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..))

lemma holPair_affine {A : Type} [CommRing A]
    (f : Sp R ⟶ X) (g : Sp A ⟶ Y)
    (w : (Sp R).pt ℂ × (Sp A).pt ℂ) :
    HolAt (fun z => prodPair (f.pt z.1) (g.pt z.2)) w := by
  let V := (Sp R).pt ℂ × (Sp A).pt ℂ
  let H : Subalgebra ℂ (V → ℂ) :=
    { carrier := {p | ∀ z, HolAt p z}
      algebraMap_mem' := fun _ _ => regAt_const
      add_mem' := fun a b z => (a z).add (b z)
      mul_mem' := fun a b z => (a z).mul (b z) }
  let a := (RingHom.pi fun z : V => z.1.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_fst)
  let b := (RingHom.pi fun z : V => z.2.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_snd)
  let p := prod.lift (Sp.map a ≫ f) (Sp.map b ≫ g)
  let φ (z : V) := (Pi.evalRingHom _ z).comp H.val.toRingHom
  have hφ : HolAt (fun z => Sp.pt (φ z)) w :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun z q => q.2 z))
  apply ((p.regAt_pt _).comp hφ).congr (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply, ← prodPair_eq (p.pt _)]
  unfold p
  rw [← pt_comp, ← pt_comp, prod.lift_fst, prod.lift_snd,
    pt_comp, pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt]
  have ha : (φ z).comp a = z.1.toRingHom := RingHom.ext fun _ => rfl
  have hb : (φ z).comp b = z.2.toRingHom := RingHom.ext fun _ => rfl
  rw [ha,hb,Sp.pt_toRingHom,Sp.pt_toRingHom]

lemma holPair (w : X.pt ℂ × Y.pt ℂ) : HolAt (fun z => prodPair z.1 z.2) w := by
  obtain ⟨x,y⟩ := w
  obtain ⟨R,_,f,_,x,rfl⟩ := exists_affine x
  obtain ⟨A,_,g,_,y,rfl⟩ := exists_affine y
  have : Nonempty ((Sp R).pt ℂ) := ⟨x⟩
  have : Nonempty ((Sp A).pt ℂ) := ⟨y⟩
  exact ((f.ptOpenChart.prod g.ptOpenChart).regAt_comp_iff
    (x := (x,y)) le_rfl ⟨trivial,trivial⟩).mp (holPair_affine f g _)

/-- Absolute product on complex points. -/
def prodHomeomorph (X Y : Scheme.{0}) : (X ⨯ Y).pt ℂ ≃ₜ X.pt ℂ × Y.pt ℂ where
  toFun z := (Hom.pt prod.fst z, Hom.pt prod.snd z)
  invFun w := ⟨prod.lift w.1.hom w.2.hom⟩
  left_inv := prodPair_eq
  right_inv _ := Prod.ext (fst_prodPair _ _) (snd_prodPair _ _)
  continuous_toFun := (Hom.continuous_pt _).prodMk (Hom.continuous_pt _)
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (holPair _).continuousAt

end Scheme.pt

open CategoryTheory.Limits

section Pullback

variable {P : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

include h

theorem isImmersion_prod_of_isPullback : IsImmersion (prod.lift a b) := by
  have hd : IsPullback (a ≫ f) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · simp [h.w]
    · intro _ _ _ _ e
      exact h.hom_ext
        (by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e)
        (by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e)
    · intro _ u v e
      have e₁ : (v ≫ prod.fst) ≫ f = u := by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e.symm
      have e₂ : (v ≫ prod.snd) ≫ g = u := by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e.symm
      refine ⟨h.lift _ _ (e₁.trans e₂.symm), ?_, ?_⟩
      · rw [← Category.assoc, h.lift_fst, e₁]
      · apply prod.hom_ext <;> simp <;> first | exact prod.lift_fst _ _ | exact prod.lift_snd _ _
  exact MorphismProperty.of_isPullback (P := @IsImmersion) hd inferInstance

open Scheme

theorem _root_.CategoryTheory.IsPullback.isEmbedding_pt :
    IsEmbedding (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
  have := isImmersion_prod_of_isPullback h
  have e : (pt.prodHomeomorph X Y) ∘ (prod.lift a b).pt =
      (fun z => (a.pt z, b.pt z)) := by
    funext z
    change (Hom.pt prod.fst _, Hom.pt prod.snd _) = _
    rw [← pt.pt_comp, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
  rw [← e]
  exact (pt.prodHomeomorph X Y).isEmbedding.comp (prod.lift a b).isEmbedding_pt

theorem _root_.CategoryTheory.IsPullback.range_pt :
    Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) =
      {p | f.pt p.1 = g.pt p.2} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (pt.pt_comp _ _ _).symm.trans (by rw [h.w]; exact pt.pt_comp _ _ _)
  · intro hp
    exact ⟨⟨h.lift p.1.hom p.2.hom (congrArg pt.hom hp)⟩,
      Prod.ext (pt.ext (h.lift_fst ..)) (pt.ext (h.lift_snd ..))⟩

end Pullback
end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_An_Polynomial
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Analytic.Conjugate.instPlots _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCategory _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCoeSortType _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instFunLikeHomCarrier_1 _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Plot regularity of polynomial evaluation -/

section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.Analytic

variable {k : Reg} {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
  {R σ : Type*} [CommRing R]

namespace RegAt

@[fun_prop]
theorem mvEval (P : MvPolynomial σ ℂ) {v : T → σ → ℂ} (hv : RegAt k v t) :
    RegAt k (fun x => P.eval (v x)) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval_C]; exact regAt_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (hv.apply i)

theorem mvEval₂Hom (P : MvPolynomial σ R)
    {f : T → R →+* ℂ} (hf : ∀ r, RegAt k (fun x => f x r) t)
    {v : T → σ → ℂ} (hv : ∀ i, RegAt k (fun x => v x i) t) :
    RegAt k (fun x => MvPolynomial.eval₂Hom (f x) (v x) P) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval₂Hom_C]; exact hf _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hP.mul (hv i)

end RegAt

open AlgebraicGeometry

theorem regAt_pt_mvEval₂Hom {R σ : Type} [CommRing R]
    {f : T → R →+* ℂ} {v : T → σ → ℂ}
    (hf : RegAt k (fun x => (f x : R → ℂ)) t) (hv : RegAt k v t) :
    RegAt k (fun x => Sp.pt (MvPolynomial.eval₂Hom (f x) (v x))) t := by
  rw [Sp.regAt_pt_iff, regAt_pi']
  filter_upwards [hf.eventually, hv.eventually] with _ hf hv P
  exact RegAt.mvEval₂Hom P (fun r => hf.apply r) (fun i => hv.apply i)

@[fun_prop]
theorem RegAt.pt_mvEval {σ : Type} {v : T → σ → ℂ} (hv : RegAt k v t) :
    RegAt k (fun x => Sp.pt (MvPolynomial.eval (v x))) t :=
  regAt_pt_mvEval₂Hom regAt_const hv

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_An_Proper
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCategory _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instCoeSortType _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.instFunLikeHomCarrier_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.Hom.coe_toContinuousMap _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.coe_comp _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.coe_id _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.coe_ofHom _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.conjugation_map _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.forgetTop_map _root_.OAI.NumberTheory.Transcendence.Analytic.PlotCat.ofLE_map _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.coe_conjugate _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.conjugate_source _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.conjugate_symm _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.conjugate_target _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal closedness implies analytic properness

Extending absolute complex point functoriality to properness, with **no**
finite type or separation assumptions.

We use an ultrafilter test. First get a limit on underlying scheme points,
after enlarging by auxiliary affine coordinates realizing every family of
complex numbers converging along our ultrafilter. This gives control of
evaluation on the stalk of the candidate limit: a product cannot be
eventually 1 if one factor is a nonunit there. Consequently every regular
function has converging evaluations and every nonunit evaluates to 0 in the
limit.
-/

noncomputable section

open Filter Topology CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}} {I : Type} {l : Ultrafilter I}

namespace pt

theorem limit_eval {u : I → X.pt ℂ} {a : X}
    (ha : Tendsto (fun i => (u i).support) l (𝓝 a))
    (test : ∀ {v : I → ℂ} {b}, Tendsto v l (𝓝 b) →
      ∃ t, X.RegAt a t ∧ (∀ i, (u i).eval t = v i) ∧ (IsUnit (t a) → b ≠ 0))
    (s : X.Raw) (hs : X.RegAt a s) :
    ∃ c, Tendsto (fun i => (u i).eval s) l (𝓝 c) ∧ (c ≠ 0 → IsUnit (s a)) := by
  let v := fun i => (u i).eval s
  have main {b} (hb : Tendsto (fun i => (v i)⁻¹) l (𝓝 b)) (hn : ∀ᶠ i in l, v i ≠ 0) :
      IsUnit (s a) ∧ b ≠ 0 := by
    obtain ⟨t,ht,he,hu⟩ := test hb
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (s a * t a) with h|h
    · exact ⟨isUnit_of_mul_isUnit_left h, hu (isUnit_of_mul_isUnit_right h)⟩
    · have hr : X.RegAt a (1 - s*t) := (X.regAt_one _).sub (hs.mul ht)
      obtain ⟨i,hi,hv⟩ := ((ha.eventually (hr.eventually_isUnit h)).and hn).exists
      have hu : IsUnit ((u i).eval (1 - s*t)) := hi.map (u i).evalOs
      exact (hu.ne_zero (by
        rw [map_sub,map_one,map_mul,he]
        exact sub_eq_zero.mpr (mul_inv_cancel₀ hv).symm)).elim
  obtain ⟨c,hc⟩ : ∃ c, Tendsto v l (𝓝 c) := by
    by_contra h
    have hv := cocompact_of_not_convergent h
    have hn : ∀ᶠ i in l, v i ≠ 0 := hv (hasBasis_cocompact.mem_of_mem (isCompact_singleton (x := 0)))
    rw [← Metric.cobounded_eq_cocompact] at hv
    exact (main (tendsto_inv₀_cobounded.comp hv) hn).2 rfl
  exact ⟨c,hc,fun h => (main (hc.inv₀ h) (hc.eventually (eventually_ne_nhds h))).1⟩

theorem exists_of_support {u : I → X.pt ℂ} {a : X}
    (ha : Tendsto (fun i => (u i).support) l (𝓝 a))
    (test : ∀ {v : I → ℂ} {b}, Tendsto v l (𝓝 b) →
      ∃ t, X.RegAt a t ∧ (∀ i, (u i).eval t = v i) ∧ (IsUnit (t a) → b ≠ 0)) :
    ∃ x, Tendsto u l (𝓝 x) ∧ x.support = a := by
  have aux (r : X.Os a) : ∃ b : ℂ, (b ≠ 0 → IsUnit r) ∧
      ∀ {s : X.Raw}, X.RegAt a s → s a = r →
        Tendsto (fun i => (u i).eval s) l (𝓝 b) := by
    obtain ⟨t,ht,rfl⟩ := X.exists_regAt r
    obtain ⟨b,hb,hn⟩ := limit_eval ha test t ht
    exact ⟨b,hn,fun {s} hs e => hb.congr'
      ((ha.eventually (ht.eventuallyEq hs e.symm)).mono fun _ h => eval_congr _ h)⟩
  choose v hn hv using aux
  let g : X.Os a →+* ℂ := {
    toFun := v
    map_zero' := tendsto_nhds_unique (hv _ (X.regAt_zero a) rfl)
      (by simp only [map_zero]; exact tendsto_const_nhds)
    map_one' := tendsto_nhds_unique (hv _ (X.regAt_one a) rfl)
      (by simp only [map_one]; exact tendsto_const_nhds)
    map_add' := by
      intro x y
      obtain ⟨s,hs,rfl⟩ := X.exists_regAt x
      obtain ⟨t,ht,rfl⟩ := X.exists_regAt y
      exact tendsto_nhds_unique (hv _ (hs.add ht) rfl)
        (by simp only [map_add]; exact (hv _ hs rfl).add (hv _ ht rfl))
    map_mul' := by
      intro x y
      obtain ⟨s,hs,rfl⟩ := X.exists_regAt x
      obtain ⟨t,ht,rfl⟩ := X.exists_regAt y
      exact tendsto_nhds_unique (hv _ (hs.mul ht) rfl)
        (by simp only [map_mul]; exact (hv _ hs rfl).mul (hv _ ht rfl))
  }
  have : IsLocalHom g := ⟨fun _ h => hn _ h.ne_zero⟩
  refine ⟨(X.ptOs a).map g, ?_, by rw [support_map, support_ptOs]⟩
  rw [tendsto_iff, support_map, support_ptOs]
  exact ⟨ha, fun s hs => by rw [eval_map, eval_ptOs]; exact hv _ hs rfl⟩

end pt

namespace Hom

theorem proper_aux (f : X ⟶ Y) [UniversallyClosed f] {u : I → X.pt ℂ} {y : Y.pt ℂ}
    (h : Tendsto (fun i => f.pt (u i)) l (𝓝 y))
    (test : ∀ {v : I → ℂ} {b}, Tendsto v l (𝓝 b) →
      ∃ t, Y.RegAt y.support t ∧ (∀ i, (f.pt (u i)).eval t = v i)) :
    ∃ x, f.pt x = y ∧ Tendsto u l (𝓝 x) := by
  have hy := (pt.tendsto_iff.mp h).1
  obtain ⟨a,e,ha⟩ := (isProperMap_iff_ultrafilter.mp f.isProperMap).2
    (𝒰 := l.map (fun i => (u i).support)) (y := y.support) (by
      rw [Ultrafilter.coe_map, tendsto_map'_iff]; exact hy)
  obtain ⟨x,hx,he⟩ := pt.exists_of_support (u := u) ha (by
    intro v b hb
    obtain ⟨t,ht,het⟩ := test hb
    refine ⟨f.rawMap t, RegAt.map f a (by rwa [e]), fun i => by rw [← pt.eval_pt,het], fun hu => ?_⟩
    have htlim := (pt.tendsto_iff.mp h).2 t ht
    simp only [het] at htlim
    rw [tendsto_nhds_unique hb htlim]
    refine IsUnit.ne_zero (IsUnit.map y.evalOs ?_)
    rw [← e]
    rwa [rawMap_apply, isUnit_map_iff] at hu)
  have es : (f.pt x).support = y.support := by rw [pt.support_pt, he, e]
  refine ⟨x, pt.eq_of_eval_reg _ _ es (fun t ht => ?_),hx⟩
  exact tendsto_nhds_unique ((pt.tendsto_iff.mp ((f.continuous_pt.tendsto x).comp hx)).2 t ht)
    ((pt.tendsto_iff.mp h).2 t (es ▸ ht))

open OAI.NumberTheory.Transcendence.Analytic in
theorem hasTest (I : Type) (l : Ultrafilter I) :
    ∃ (Z : Scheme.{0}) (v : I → Z.pt ℂ) (z : Z.pt ℂ),
      Tendsto v l (𝓝 z) ∧ ∀ {w : I → ℂ} {b}, Tendsto w l (𝓝 b) →
        ∃ t, Z.RegAt z.support t ∧ ∀ i, (v i).eval t = w i := by
  let J := {p : (I → ℂ) × ℂ // Tendsto p.1 l (𝓝 p.2)}
  let e := fun x : J → ℂ => Sp.pt (MvPolynomial.eval x)
  have he : Continuous e := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_id (k := .hol)).pt_mvEval.continuousAt
  refine ⟨_, fun i => e (fun j => j.1.1 i), e (fun j => j.1.2),
    (he.tendsto _).comp (tendsto_pi_nhds.mpr fun j => j.2), ?_⟩
  intro w b h
  exact ⟨Sp.raw (MvPolynomial.X ⟨(w,b),h⟩), Sp.regAt_raw .., fun _ => by simp [e]⟩

theorem proper_lift (f : X ⟶ Y) [UniversallyClosed f]
    {u : I → X.pt ℂ} {y : Y.pt ℂ} (h : Tendsto (f.pt ∘ u) l (𝓝 y)) :
    ∃ x, f.pt x = y ∧ Tendsto u l (𝓝 x) := by
  obtain ⟨Z,v,z,hz,test⟩ := hasTest I l
  let g : Y ⨯ Z ⟶ Y := prod.fst
  let w := fun i => pt.prodPair (f.pt (u i)) (v i)
  have hw : Tendsto w l (𝓝 (pt.prodPair y z)) :=
    ((pt.prodHomeomorph Y Z).symm.continuous.tendsto _).comp (h.prodMk_nhds hz)
  choose p hp using fun i => show (u i, w i) ∈ Set.range (fun t : (pullback f g).pt ℂ =>
    ((pullback.fst f g).pt t,(pullback.snd f g).pt t)) from by
      rw [(IsPullback.of_hasPullback f g).range_pt]
      exact (pt.fst_prodPair ..).symm
  have e (i) : (pullback.snd f g).pt (p i) = w i := congrArg Prod.snd (hp i)
  obtain ⟨x,hx,ht⟩ := proper_aux (pullback.snd f g)
    (u := p) (hw.congr (fun i => (e i).symm)) (by
      intro a b hb
      obtain ⟨t,ht,r⟩ := test hb
      refine ⟨(prod.snd : Y ⨯ Z ⟶ Z).rawMap t, RegAt.map _ _ ?_, fun i => ?_⟩
      · rwa [← pt.support_pt, pt.snd_prodPair]
      · rw [e, ← pt.eval_pt, pt.snd_prodPair,r])
  refine ⟨(pullback.fst f g).pt x, ?_,
    (((pullback.fst f g).continuous_pt.tendsto x).comp ht).congr fun i =>
      congrArg Prod.fst (hp i)⟩
  rw [← pt.pt_comp, pullback.condition, pt.pt_comp,hx]
  exact pt.fst_prodPair ..

variable (f : X ⟶ Y) [UniversallyClosed f]

theorem isProperMap_pt : IsProperMap (f.pt : X.pt ℂ → _) :=
  isProperMap_iff_ultrafilter.mpr ⟨f.continuous_pt, fun _ _ h => by
    simpa only [tendsto_id'] using proper_lift f (u := id) h⟩

instance compactSpace_an (y : Y.pt ℂ) : CompactSpace (f.An y) :=
  isCompact_iff_compactSpace.mp (f.isProperMap_pt.isCompact_preimage isCompact_singleton)

end Hom
end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_An_Separated
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separated implies separated

And dually, open diagonal implies local injectivity. Also pullbacks as topological pullbacks.
-/

section
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {P X Y S : Scheme.{0}}

section Pullback
variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

/-- Points of a scheme pullback as the topological pullback. -/
def _root_.CategoryTheory.IsPullback.ptHomeomorph :
    P.pt ℂ ≃ₜ Function.Pullback (f.pt : X.pt ℂ → _) g.pt :=
  h.isEmbedding_pt.toHomeomorph.trans (.setCongr h.range_pt)

theorem _root_.CategoryTheory.IsPullback.ptHomeomorph_val (z : P.pt ℂ) :
    (h.ptHomeomorph z).1 = (a.pt z, b.pt z) := rfl

end Pullback

namespace Scheme.Hom

variable (f : X ⟶ Y) {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

theorem toPullbackDiag_pt :
    toPullbackDiag (f.pt : X.pt ℂ → _) =
      (IsPullback.of_hasPullback f f).ptHomeomorph ∘ (pullback.diagonal f).pt := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, IsPullback.ptHomeomorph_val, ← pt.pt_comp,
    pullback.diagonal_fst, pullback.diagonal_snd, pt.pt_id]
  rfl

section
variable [AlgebraicGeometry.IsSeparated f]

theorem isSeparatedMap_pt : IsSeparatedMap (f.pt : X.pt ℂ → _) := by
  rw [isSeparatedMap_iff_isClosedEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isClosedEmbedding _).comp (isClosedEmbedding_pt _)

end

end Scheme.Hom
end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Shift
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.desc_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree change and shift

`(X.shift n).E i` is definitionally `X.E (i+n)`. However, use `shift.val`,
`shift.mk` rather than quietly exploiting the definitional equality:
that way rewriting and the simplifier know which complex each term belongs to.
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {i j k l : ℤ}
  {R S : Type*} [Ring R] [Ring S]

/-! ## Degree transports -/

def reindex (X : Cx) (h : i = j) : X.E i →+ X.E j := by
  subst j; exact AddMonoidHom.id _

@[simp] lemma reindex_refl (x : X.E i) : X.reindex rfl x = x := rfl
@[simp] lemma reindex_reindex (g : j = k) (h : i = j) (x : X.E i) :
    X.reindex g (X.reindex h x) = X.reindex (h.trans g) x := by subst j k; rfl
lemma bijective_reindex (h : i = j) : Function.Bijective (X.reindex h) := by
  subst j; exact Function.bijective_id
@[simp] lemma reindex_eq_zero (h : i = j) (x : X.E i) :
    X.reindex h x = 0 ↔ x = 0 := by subst j; rfl
@[simp] lemma reindex_smul [X.Scalar R] (h : i = j) (r : R) (x : X.E i) :
    X.reindex h (r • x) = r • X.reindex h x := by subst j; rfl

@[simp] lemma d_reindex (g : j+1=k) (h : i=j) (x : X.E i) :
    X.d g (X.reindex h x) = X.d (by omega) x := by subst i; rfl
@[simp] lemma reindex_d (g : j=k) (h : i+1=j) (x : X.E i) :
    X.reindex g (X.d h x) = X.d (by omega) x := by subst k; rfl
@[simp] lemma cycle_reindex (h : i=j) (x : X.E i) :
    X.Cycle (X.reindex h x) ↔ X.Cycle x := by subst i; rfl
@[simp] lemma bdry_reindex (h : i=j) (x : X.E i) :
    X.Bdry (X.reindex h x) ↔ X.Bdry x := by subst i; rfl

@[simp] lemma Hom.f_reindex (f : X ⟶ₖ Y) (h : i=j) (x : X.E i) :
    f.f j (X.reindex h x) = Y.reindex h (f.f i x) := by subst j; rfl

namespace Pairing
variable (p : Pairing X Y Z)

@[simp] lemma reindex_f (h : k=l) (g : i+j=k) (x : X.E i) (y : Y.E j) :
    Z.reindex h (p.f g x y) = p.f (by omega) x y := by subst l; rfl
@[simp] lemma f_reindex_left (h : l+j=k) (g : i=l) (x : X.E i) (y : Y.E j) :
    p.f h (X.reindex g x) y = p.f (by omega) x y := by subst i; rfl
@[simp] lemma f_reindex_right (h : i+l=k) (g : j=l) (x : X.E i) (y : Y.E j) :
    p.f h x (Y.reindex g y) = p.f (by omega) x y := by subst j; rfl
end Pairing

def reindexH (X : Cx) (h : i = j) : X.H i →+ X.H j := by
  subst j; exact AddMonoidHom.id _

@[simp] lemma reindexH_refl (x : X.H i) : X.reindexH rfl x = x := rfl
@[simp] lemma reindexH_reindexH (g : j = k) (h : i = j) (x : X.H i) :
    X.reindexH g (X.reindexH h x) = X.reindexH (h.trans g) x := by subst j k; rfl
@[simp] lemma reindexH_eq_zero (h : i = j) (x : X.H i) :
    X.reindexH h x = 0 ↔ x = 0 := by subst j; rfl
@[simp] lemma reindexH_smul [X.Scalar R] (h : i = j) (r : R) (x : X.H i) :
    X.reindexH h (r • x) = r • X.reindexH h x := by subst j; rfl

@[simp] lemma Hom.H_reindexH (f : X ⟶ₖ Y) (h : i=j) (x : X.H i) :
    f.H j (X.reindexH h x) = Y.reindexH h (f.H i x) := by subst j; rfl

namespace Pairing
variable (p : Pairing X Y Z)

@[simp] lemma reindexH_H (h : k=l) (g : i+j=k) (x : X.H i) (y : Y.H j) :
    Z.reindexH h (p.H g x y) = p.H (by omega) x y := by subst l; rfl
@[simp] lemma H_reindexH_left (h : l+j=k) (g : i=l) (x : X.H i) (y : Y.H j) :
    p.H h (X.reindexH g x) y = p.H (by omega) x y := by subst i; rfl
@[simp] lemma H_reindexH_right (h : i+l=k) (g : j=l) (x : X.H i) (y : Y.H j) :
    p.H h x (Y.reindexH g y) = p.H (by omega) x y := by subst j; rfl
end Pairing

lemma cl_reindex (h : i=j) (x : X.E i) :
    X.cl (X.reindex h x) = X.reindexH h (X.cl x) := by subst j; rfl

@[simp] lemma reindexH_cl (h : i=j) (x : X.E i) :
    X.reindexH h (X.cl x) = X.cl (X.reindex h x) := (cl_reindex h x).symm

/-! ## Shift -/

@[implicit_reducible] def shift (X : Cx) (n : ℤ) : Cx where
  E i := X.E (i+n)
  d h := sign n • X.d (by omega)
  d_d _ _ _ := by simp

variable {n : ℤ}

instance instScalarShift [X.Scalar R] : (X.shift n).Scalar R where
  inst i := inferInstanceAs (Module R (X.E (i+n)))
  d_smul {i j} h r x := by
    change X.E (i+n) at x
    change sign n • X.d (by omega : (i+n)+1=j+n) (r • x) = _
    rw [d_smul, smul_comm]
    rfl

namespace shift

def val : (X.shift n).E i →+ X.E (i+n) := AddMonoidHom.id _

def mk (h : i+n=j) : X.E j →+ (X.shift n).E i := X.reindex h.symm

lemma bijective_val :
    Function.Bijective (val (X := X) (n := n) (i := i)) := Function.bijective_id

@[simp] lemma val_mk (h : i+n=j) (x : X.E j) : val (mk h x) = X.reindex h.symm x := rfl
@[simp] lemma mk_val (x : (X.shift n).E i) : mk rfl (val x) = x := rfl

@[ext]
lemma ext {x y : (X.shift n).E i} (h : val x = val y) : x = y := h

@[simp] lemma val_smul [X.Scalar R] (r : R) (x : (X.shift n).E i) :
    val (r • x) = r • val x := rfl
@[simp] lemma mk_smul [X.Scalar R] (h : i+n=j) (r : R) (x : X.E j) :
    mk h (r • x) = r • mk h x := by subst j; rfl

@[simp] lemma val_reindex (h : i=j) (x : (X.shift n).E i) :
    val ((X.shift n).reindex h x) = X.reindex (by omega) (val x) := by subst i; rfl

@[simp] lemma val_d (h : i+1=j) (x : (X.shift n).E i) :
    val ((X.shift n).d h x) = sign n • X.d (by omega) (val x) := rfl

@[simp] lemma cycle_val (x : (X.shift n).E i) :
    X.Cycle (val x) ↔ (X.shift n).Cycle x := by
  rw [cycle_iff (by omega : i+n+1=(i+1)+n)]
  apply Iff.symm
  unfold Cycle
  rw [← bijective_val.1.eq_iff, val_d, map_zero, sign_smul_eq_zero]

@[simp] lemma cycle_mk (h : i+n=j) (x : X.E j) :
    (X.shift n).Cycle (mk h x) ↔ X.Cycle x := by rw [← cycle_val]; simp

@[simp] lemma bdry_val (x : (X.shift n).E i) :
    X.Bdry (val x) ↔ (X.shift n).Bdry x := by
  have g : (i-1)+n=i+n-1 := by omega
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨sign n • mk g y, bijective_val.1 ?_⟩
    rw [map_zsmul, map_zsmul, val_d]
    simpa
  · rintro ⟨y,rfl⟩
    rw [val_d]
    exact (bdry_d ..).zsmul _

def forward (h : i+n=j) : (X.shift n).H i →+ X.H j :=
  (X.shift n).desc (fun x => X.reindexH h (X.cl (val x)))
    (by intro x y hx hy; simp [hx,hy])
    (fun x hx => by
      have b := (bdry_val x).mpr hx
      rw [(cl_eq_zero b.cycle).mpr b, map_zero])

lemma forward_cl (h : i+n=j) {x : (X.shift n).E i} (hx : (X.shift n).Cycle x) :
    forward h ((X.shift n).cl x) = X.reindexH h (X.cl (val x)) := desc_cl _ _ _ hx

def HEquiv (X : Cx) (h : i+n=j) : (X.shift n).H i ≃+ X.H j :=
  AddEquiv.ofBijective (forward h) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a
      obtain ⟨x,hx,rfl⟩ := cl_surj a
      rw [forward_cl _ hx, reindexH_eq_zero, cl_eq_zero ((cycle_val x).mpr hx), bdry_val, cl_eq_zero hx]
      exact id
    · intro a
      obtain ⟨x,hx,rfl⟩ := cl_surj a
      exact ⟨(X.shift n).cl (mk h x), by rw [forward_cl _ (by simp [hx])]; simp⟩)

@[simp] lemma HEquiv_cl (h : i+n=j) {x : (X.shift n).E i} (hx : (X.shift n).Cycle x) :
    HEquiv X h ((X.shift n).cl x) = X.reindexH h (X.cl (val x)) := forward_cl _ hx

@[simp] lemma HEquiv_symm_cl (h : i+n=j) {x : X.E j} (hx : X.Cycle x) :
    (HEquiv X h).symm (X.cl x) = (X.shift n).cl (mk h x) :=
  (HEquiv X h).injective (by simp [hx])

@[simp] lemma HEquiv_smul [X.Scalar R] (h : i+n=j) (r : R) (a : (X.shift n).H i) :
    HEquiv X h (r • a) = r • HEquiv X h a := by
  obtain ⟨x,hx,rfl⟩ := cl_surj a
  rw [← cl_smul _ hx, HEquiv_cl _ (hx.smul r), HEquiv_cl _ hx, val_smul,
    cl_smul _ ((cycle_val _).mpr hx), reindexH_smul]

@[simp] lemma reindexH_HEquiv (g : j=k) (h : i+n=j) (a : (X.shift n).H i) :
    X.reindexH g (HEquiv X h a) = HEquiv X (by omega) a := by subst k; rfl

end shift

namespace Hom
open Cx.shift

def shift (f : X ⟶ₖ Y) (n : ℤ) : X.shift n ⟶ₖ Y.shift n where
  f i := f.f (i+n)
  comm {i j} h x := by
    change sign n • Y.d (by omega : (i+n)+1=j+n) (f.f _ x) =
      f.f _ (sign n • X.d _ x)
    rw [f.comm, map_zsmul]

@[simp] lemma val_shift (f : X ⟶ₖ Y) (x : (X.shift n).E i) :
    val ((f.shift n).f i x) = f.f _ (val x) := rfl

@[simp] lemma HEquiv_shift (f : X ⟶ₖ Y) (h : i+n=j) (a : (X.shift n).H i) :
    HEquiv Y h ((f.shift n).H i a) = f.H j (HEquiv X h a) := by
  obtain ⟨x,hx,rfl⟩ := cl_surj a
  simp [hx]

@[simp] lemma shift_id : (id X).shift n = id _ := rfl
@[simp] lemma shift_comp (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) :
    (g.comp f).shift n = (g.shift n).comp (f.shift n) := rfl
@[simp] lemma shift_zero : (0 : X ⟶ₖ Y).shift n = 0 := rfl
@[simp] lemma shift_add (f g : X ⟶ₖ Y) : (f + g).shift n = f.shift n + g.shift n := rfl

end Hom

/-! ## Shift of pairings -/

namespace Pairing
open Cx.shift

def shiftLeft (p : Pairing X Y Z) (n : ℤ) : Pairing (X.shift n) Y (Z.shift n) where
  f h := biAdd (fun x y => shift.mk rfl (p.f (by omega) (val x) y)) (by simp) (by simp)
  leibniz {i j k i' j' k'} h hi hj hk x y := by
    ext
    simp only [biAdd_apply, map_add, map_zsmul, val_d, val_mk, reindex_refl]
    rw [p.leibniz _ (by omega : (i+n)+1 = i'+n) hj, sign_add]
    simp only [smul_add, AddMonoidHom.smul_apply]
    rw [mul_comm (sign i), mul_smul, sign_smul_sign_smul]

@[simp] lemma val_shiftLeft (p : Pairing X Y Z) (h : i+j=k)
    (x : (X.shift n).E i) (y : Y.E j) :
    val ((p.shiftLeft n).f h x y) = p.f (by omega) (val x) y :=
  rfl

end Pairing

/-! ## Isomorphisms -/

namespace Hom

def inverse (f : X ⟶ₖ Y) (h : ∀ i, Function.Bijective (f.f i)) : Y ⟶ₖ X where
  f i := (AddEquiv.ofBijective (f.f i) (h i)).symm.toAddMonoidHom
  comm {i j} g x := by
    have hh i (x : Y.E i) :
        f.f i ((AddEquiv.ofBijective (f.f i) (h i)).symm.toAddMonoidHom x) = x :=
      (AddEquiv.ofBijective (f.f i) (h i)).apply_symm_apply _
    apply (h j).1
    rw [← f.comm, hh, hh]

@[simp] lemma f_inverse_apply (f : X ⟶ₖ Y) (h : ∀ i, Function.Bijective (f.f i)) (x : Y.E i) :
    f.f i ((f.inverse h).f i x) = x :=
  (AddEquiv.ofBijective (f.f i) (h i)).apply_symm_apply _
@[simp] lemma inverse_f_apply (f : X ⟶ₖ Y) (h : ∀ i, Function.Bijective (f.f i)) (x : X.E i) :
    (f.inverse h).f i (f.f i x) = x :=
  (AddEquiv.ofBijective (f.f i) (h i)).symm_apply_apply _

end Hom

section
variable {Y : Cx.{u}}

@[simp] lemma iso_hom_inv_apply (e : X ≅ Y) (x : X.E i) :
    e.inv.f i (e.hom.f i x) = x :=
  congrArg (fun f => f.f i x) e.hom_inv_id

@[simp] lemma iso_inv_hom_apply (e : X ≅ Y) (y : Y.E i) :
    e.hom.f i (e.inv.f i y) = y :=
  iso_hom_inv_apply e.symm y

end

/-! ## Canonical isos of shifts -/

open shift

def shiftZero (X : Cx) : X.shift 0 ≅ X where
  hom := {
    f i := (X.reindex (add_zero i)).comp val
    comm _ _ := by simp }
  inv := {
    f i := shift.mk (add_zero i)
    comm _ _ := by ext; simp }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp] lemma shiftZero_hom_f : X.shiftZero.hom.f i = (X.reindex (add_zero i)).comp val := rfl
@[simp] lemma shiftZero_inv_f : X.shiftZero.inv.f i = shift.mk (add_zero i) := rfl

def shiftAdd (X : Cx) {m n k : ℤ} (h : m+n=k) :
    (X.shift m).shift n ≅ X.shift k where
  hom := {
    f i := (shift.mk (by omega)).comp (val.comp val)
    comm _ _ := by ext; simp [← h, sign_add, mul_smul, smul_comm (sign m) (sign n)] }
  inv := {
    f i := (shift.mk rfl).comp ((shift.mk rfl).comp ((X.reindex (by omega)).comp val))
    comm _ _ := by ext; simp [← h, sign_add, mul_smul, smul_comm (sign m) (sign n)] }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

variable {m : ℤ}

@[simp] lemma shiftAdd_hom_f (h : m+n=k) :
    (X.shiftAdd h).hom.f i = (shift.mk (by omega)).comp (val.comp val) := rfl
@[simp] lemma shiftAdd_inv_f (h : m+n=k) :
    (X.shiftAdd h).inv.f i =
      (shift.mk rfl).comp ((shift.mk rfl).comp ((X.reindex (by omega)).comp val)) := rfl

@[simp] lemma linear_shiftAdd_hom [X.Scalar R] (h : m+n=k) :
    (X.shiftAdd h).hom.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftAdd_inv [X.Scalar R] (h : m+n=k) :
    (X.shiftAdd h).inv.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftZero_hom [X.Scalar R] :
    X.shiftZero.hom.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftZero_inv [X.Scalar R] :
    X.shiftZero.inv.Linear R := by intro i r x; simp

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Exact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.desc_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cohomology LES for short exact sequences

`s : ShortExact f g`, fields inj, exact, surj. Use `s.δ` (computation via
`s.δ_cl` and `s.lift_class`), `s.naturality`, `s.les`. Also compatibility
with pairings, shifts and scalars.

`LES f g δ` in general consists of three `Function.Exact` facts.
`LES.Maps` expresses commutative squares of such sequences; `.left`,
`.mid`, `.right` transfer bijectivity via the five lemma. For example
if `s` and `s'` are short exact sequences with vertical comparison
maps `a b c` commuting with both arrows via `u v`, a quasi-isomorphism
proof for `b` follows from the analogous proofs for `a c` via
`(s.maps s' a b c u v).mid ha hc`.
-/

section
noncomputable section

universe u v w u' v' w' t
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {X' : Cx.{u'}} {Y' : Cx.{v'}} {Z' : Cx.{w'}}
  {i j k : ℤ}

/-- A short exact sequence of complexes. -/
structure ShortExact (f : X ⟶ₖ Y) (g : Y ⟶ₖ Z) : Prop where
  inj (i : ℤ) : Function.Injective (f.f i)
  exact (i : ℤ) : Function.Exact (f.f i) (g.f i)
  surj (i : ℤ) : Function.Surjective (g.f i)

variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

namespace ShortExact

variable (s : ShortExact f g)
include s

lemma zero (x : X.E i) : g.f i (f.f i x) = 0 :=
  (s.exact i).apply_apply_eq_zero _

lemma comp_eq_zero : g.comp f = 0 := Hom.ext fun _ => s.zero

lemma cycle_left {x : X.E i} (hx : Y.Cycle (f.f i x)) : X.Cycle x :=
  s.inj _ (by rw [← f.comm, hx.d_zero, map_zero])

lemma lift_cycle (h : i+1=j) {z : Z.E i} (hz : Z.Cycle z) :
    ∃ y x, g.f i y = z ∧ f.f j x = Y.d h y := by
  obtain ⟨y, rfl⟩ := s.surj i z
  obtain ⟨x, hx⟩ := (s.exact j (Y.d h y)).mp (by rw [← g.comm, hz.d_zero])
  exact ⟨y,x,rfl,hx⟩

lemma cycle_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i} (e : f.f j x = Y.d h y) :
    X.Cycle x := s.cycle_left (by rw [e]; exact cycle_d ..)

lemma cycle_g_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i} (e : f.f j x = Y.d h y) :
    Z.Cycle (g.f i y) := by
  rw [cycle_iff h, g.comm, ← e, s.zero]

lemma lift_class (h : i+1=j) (a : Z.H i) :
    ∃ y x, f.f j x = Y.d h y ∧ Z.cl (g.f i y) = a := by
  obtain ⟨z,hz,rfl⟩ := cl_surj a
  obtain ⟨y,x,rfl,e⟩ := s.lift_cycle h hz
  exact ⟨y,x,e,rfl⟩

lemma bdry_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i}
    (e : f.f j x = Y.d h y) (b : Z.Bdry (g.f i y)) : X.Bdry x := by
  obtain ⟨z, hz⟩ := b
  obtain ⟨v, rfl⟩ := s.surj _ z
  obtain ⟨u, hu⟩ := (s.exact i (y - Y.d (sub_add_cancel _ _) v)).mp
    (by rw [map_sub, ← g.comm, hz, sub_self])
  exact (bdry_iff h _).mpr ⟨u, s.inj _ (by rw [← f.comm, hu, map_sub, d_d, sub_zero, e])⟩

lemma cl_eq_of_lift (h : i+1=j) {x x' : X.E j} {y y' : Y.E i}
    (e : f.f j x = Y.d h y) (e' : f.f j x' = Y.d h y')
    (b : Z.cl (g.f i y) = Z.cl (g.f i y')) : X.cl x = X.cl x' := by
  rw [cl_eq_cl (s.cycle_of_lift h e) (s.cycle_of_lift h e')]
  apply s.bdry_of_lift h (y := y-y')
  · rw [map_sub, map_sub, e, e']
  · rw [map_sub, ← cl_eq_cl (s.cycle_g_of_lift h e) (s.cycle_g_of_lift h e')]
    exact b

lemma exists_δ (h : i+1=j) : ∃ d : Z.H i →+ X.H j,
    ∀ y x, f.f j x = Y.d h y → d (Z.cl (g.f i y)) = X.cl x := by
  choose y x e b using s.lift_class h
  refine ⟨⟨⟨fun a => X.cl (x a), ?_⟩, ?_⟩, ?_⟩
  · rw [← show X.cl (0 : X.E j) = 0 from cl_zero]
    exact s.cl_eq_of_lift h (y' := 0) (e _) (by simp) (by simp [b])
  · intro a a'
    change X.cl _ = X.cl (x a) + X.cl (x a')
    rw [← cl_add (s.cycle_of_lift h (e a)) (s.cycle_of_lift h (e a'))]
    exact s.cl_eq_of_lift h (y' := y a + y a') (e _) (by simp [e])
      (by simp [cl_add (s.cycle_g_of_lift h (e a)) (s.cycle_g_of_lift h (e a')), b])
  · exact fun _ _ h' => s.cl_eq_of_lift h (e _) h' (b _)

/-- Connecting map: lift z to y, then x is the lift of dy. -/
def δ ⦃i j : ℤ⦄ (h : i+1=j) : Z.H i →+ X.H j := (s.exists_δ h).choose

lemma δ_cl (h : i+1=j) {x : X.E j} {y : Y.E i}
    (e : f.f j x = Y.d h y) :
    s.δ h (Z.cl (g.f i y)) = X.cl x :=
  (s.exists_δ h).choose_spec y x e

section
variable {f' : X' ⟶ₖ Y'} {g' : Y' ⟶ₖ Z'}

lemma naturality (s' : ShortExact f' g')
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (c : Z ⟶ₖ Z')
    (u : f'.comp a = b.comp f) (v : g'.comp b = c.comp g)
    (h : i+1=j) (x : Z.H i) :
    s'.δ h (c.H i x) = a.H j (s.δ h x) := by
  obtain ⟨y,t,e,rfl⟩ := s.lift_class h x
  have e' : f'.f j (a.f j t) = Y'.d h (b.f i y) := by
    rw [b.comm, ← e]
    exact congrArg (fun w => w.f j t) u
  have r : g'.f i (b.f i y) = c.f i (g.f i y) :=
    congrArg (fun w => w.f i y) v
  rw [s.δ_cl h e, a.H_cl (s.cycle_of_lift h e), c.H_cl (s.cycle_g_of_lift h e),
    ← r, s'.δ_cl h e']

end

section
variable {R : Type*} [Ring R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

lemma δ_smul (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) (r : R) (a : Z.H i) :
    s.δ h (r • a) = r • s.δ h a :=
  s.naturality s (X.smulMap r) (Y.smulMap r) (Z.smulMap r)
    (Hom.ext fun i => hf i r) (Hom.ext fun i => hg i r) h a

def δLinear (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) :
    Z.H i →ₗ[R] X.H j where
  __ := s.δ h
  map_smul' := s.δ_smul hf hg h

@[simp] lemma δLinear_apply (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) (x : Z.H i) :
    s.δLinear hf hg h x = s.δ h x := rfl

end

end ShortExact

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Fiber
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homotopy and fiber

* `Homotopy f g`: sd + ds = f - g.
* `fiber f`: degree i is X^i × Y^(i-1), d(x,y)=(dx,fx-dy).
* `fiber.π`, `fiber.ι`: maps in
  0 → Y[-1] → fiber → X → 0.
* `fiber.δ` has sign minus: y ↦ (0,-y). The LES
  `fiber.les`: ... H fiber → H X → H Y → H fiber ...
  is therefore compatible with the short exact sequence LES for
  an exact sequence 0 → W → X → Y → 0 via the natural quasi-iso
  `ShortExact.toFiber` from W to fiber.
* For a scalar `R`, the fiber has a scalar structure when f is linear.
  Use `letI : Fact (f.Linear R) := ⟨...⟩` to activate.
* `fiber.lift` maps to a fiber given a nullhomotopy.
  `fiber.map` between fibers from a commutative square.
  `fiber.pairingLeft`, `fiber.pairingRight` take compatible pairings
  to pairings on fibers in the target and in one slot.

Use `fiber.fst`, `fiber.snd`, `fiber.mk`. Often `ext <;> simp` works.
For some goals involving reindex try `simp [← Hom.comm]` to normalize
d after maps (thus absorbing reindex).
-/

section
noncomputable section

universe u v w u' v'
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}}
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

-- Further reindexing normalization.

@[simp] lemma prod.fst_reindex (h : i=j) (x : (X.prod Y).E i) :
    fst ((X.prod Y).reindex h x) = X.reindex h (fst x) := by subst j; rfl
@[simp] lemma prod.snd_reindex (h : i=j) (x : (X.prod Y).E i) :
    snd ((X.prod Y).reindex h x) = Y.reindex h (snd x) := by subst j; rfl
@[simp] lemma pi.eval_reindex {ι : Type*} {X : ι → Cx} (h : i=j) (x : (pi X).E i) (a : ι) :
    eval a ((pi X).reindex h x) = (X a).reindex h (eval a x) := by subst j; rfl
@[simp] lemma single.val_reindex {A : Type*} [AddCommGroup A]
    (h : i=j) (x : (single k A).E i) : val ((single k A).reindex h x) = val x := by
  subst j; rfl

/-! ## Homotopy -/

/-- A cochain homotopy: sd + ds = f - g. -/
structure Homotopy (f g : X ⟶ₖ Y) where
  s (i : ℤ) : X.E i →+ Y.E (i-1)
  s_d {i j : ℤ} (h : i+1=j) (x : X.E i) :
    s j (X.d h x) = Y.reindex (by omega) (f.f i x - g.f i x) - Y.d (by omega) (s i x)

namespace Homotopy
variable {f g t : X ⟶ₖ Y}

@[ext]
lemma ext {H K : Homotopy f g} (h : ∀ i x, H.s i x = K.s i x) : H = K := by
  cases H; cases K; congr
  exact funext fun i => AddMonoidHom.ext (h i)

@[simp] lemma s_reindex (H : Homotopy f g) (h : i=j) (x : X.E i) :
    H.s j (X.reindex h x) = Y.reindex (by omega) (H.s i x) := by subst j; rfl

def ofEq (h : f = g) : Homotopy f g where
  s _ := 0
  s_d _ _ := by simp [h]

@[simp] lemma ofEq_s (h : f = g) : (ofEq h).s i = 0 := rfl

def symm (H : Homotopy f g) : Homotopy g f where
  s i := -H.s i
  s_d _ _ := by simp [H.s_d]; abel

@[simp] lemma symm_s (H : Homotopy f g) : H.symm.s i = -H.s i := rfl

def trans (H : Homotopy f g) (K : Homotopy g t) : Homotopy f t where
  s i := H.s i + K.s i
  s_d _ _ := by simp [H.s_d, K.s_d]; abel

@[simp] lemma trans_s (H : Homotopy f g) (K : Homotopy g t) :
    (H.trans K).s i = H.s i + K.s i := rfl

def pre (H : Homotopy f g) (a : Z ⟶ₖ X) : Homotopy (f.comp a) (g.comp a) where
  s i := (H.s i).comp (a.f i)
  s_d _ _ := by
    simp only [AddMonoidHom.comp_apply, Hom.comp_f]
    rw [← a.comm, H.s_d]

def post (H : Homotopy f g) (b : Y ⟶ₖ Z) : Homotopy (b.comp f) (b.comp g) where
  s i := (b.f _).comp (H.s i)
  s_d _ _ := by simp [H.s_d]

@[simp] lemma pre_s (H : Homotopy f g) (a : Z ⟶ₖ X) :
    (H.pre a).s i = (H.s i).comp (a.f i) := rfl
@[simp] lemma post_s (H : Homotopy f g) (b : Y ⟶ₖ Z) :
    (H.post b).s i = (b.f _).comp (H.s i) := rfl

end Homotopy

/-! ## Fiber of a map -/

/-- Cochain fiber. Differential: (dx, fx - dy). -/
@[implicit_reducible]
def fiber (f : X ⟶ₖ Y) : Cx where
  E i := .of (X.E i × Y.E (i-1))
  d {i j} h := {
    toFun := fun ((x,y) : X.E i × Y.E (i-1)) => (X.d h x, Y.reindex (by omega) (f.f i x) - Y.d (by omega) y)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp; abel }
  d_d _ _ _ := by ext <;> simp [← Hom.comm]

namespace fiber

variable {f : X ⟶ₖ Y}

def fst : (fiber f).E i →+ X.E i := AddMonoidHom.fst _ _
def snd : (fiber f).E i →+ Y.E (i-1) := AddMonoidHom.snd _ _

def mk (x : X.E i) (y : Y.E (i-1)) : (fiber f).E i := (x,y)
@[simp] lemma fst_mk (x : X.E i) (y : Y.E (i-1)) : fst (mk (f := f) x y) = x := rfl
@[simp] lemma snd_mk (x : X.E i) (y : Y.E (i-1)) : snd (mk (f := f) x y) = y := rfl
@[simp] lemma mk_eta (x : (fiber f).E i) : mk (fst x) (snd x) = x := rfl

@[ext] lemma ext {x y : (fiber f).E i} (h : fst x = fst y) (k : snd x = snd y) : x = y :=
  Prod.ext h k

@[simp] lemma fst_d (h : i+1=j) (x : (fiber f).E i) :
    fst ((fiber f).d h x) = X.d h (fst x) := rfl
@[simp] lemma snd_d (h : i+1=j) (x : (fiber f).E i) :
    snd ((fiber f).d h x) = Y.reindex (by omega) (f.f i (fst x)) - Y.d (by omega) (snd x) := rfl

@[simp] lemma fst_reindex (h : i=j) (x : (fiber f).E i) :
    fst ((fiber f).reindex h x) = X.reindex h (fst x) := by subst j; rfl
@[simp] lemma snd_reindex (h : i=j) (x : (fiber f).E i) :
    snd ((fiber f).reindex h x) = Y.reindex (by omega) (snd x) := by subst j; rfl

section
variable [X.Scalar R] [Y.Scalar R] [hf : Fact (f.Linear R)]

instance instScalar : (fiber f).Scalar R where
  inst i := inferInstanceAs (Module R (X.E i × Y.E (i-1)))
  d_smul {i j} h r x := by
    apply Prod.ext
    · exact d_smul ..
    · change Y.reindex _ (f.f i (r • fst x)) - Y.d _ (r • snd x) = r • snd ((fiber f).d h x)
      rw [hf.out, d_smul, reindex_smul, ← smul_sub]
      rfl

@[simp] lemma fst_smul (r : R) (x : (fiber f).E i) : fst (r • x) = r • fst x := rfl
@[simp] lemma snd_smul (r : R) (x : (fiber f).E i) : snd (r • x) = r • snd x := rfl

end

lemma cycle_iff (x : (fiber f).E i) :
    (fiber f).Cycle x ↔ X.Cycle (fst x) ∧ f.f i (fst x) = Y.d (sub_add_cancel i 1) (snd x) := by
  rw [Cycle, OAI.NumberTheory.Transcendence.Cx.fiber.ext_iff, fst_d, snd_d, map_zero, map_zero, sub_eq_zero,
    ← (bijective_reindex (X := Y) (add_sub_cancel_right i 1)).1.eq_iff, reindex_d,
    reindex_reindex, reindex_refl]
  rfl

@[simp] lemma cycle_mk (x : X.E i) (y : Y.E (i-1)) :
    (fiber f).Cycle (mk x y) ↔ X.Cycle x ∧ f.f i x = Y.d (sub_add_cancel i 1) y :=
  cycle_iff _

def π (f : X ⟶ₖ Y) : fiber f ⟶ₖ X where
  f _ := fst
  comm _ _ := rfl

@[simp] lemma π_f : (π f).f i = fst := rfl

@[simp] lemma cycle_fst {x : (fiber f).E i} (hx : (fiber f).Cycle x) : X.Cycle (fst x) :=
  hx.map (π f)

def homotopy (f : X ⟶ₖ Y) : Homotopy (f.comp (π f)) 0 where
  s _ := snd
  s_d _ _ := by simp

@[simp] lemma homotopy_s : (homotopy f).s i = snd := rfl

/-- Universal map from a map and a nullhomotopy. -/
def lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) : Z ⟶ₖ fiber f where
  f i := (a.f i).prod (H.s i)
  comm h x := by
    change (fiber f).d h (mk (a.f _ x) (H.s _ x)) = mk _ _
    ext <;> simp [H.s_d]

@[simp] lemma fst_lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) (z : Z.E i) :
    fst ((lift a H).f i z) = a.f i z := rfl
@[simp] lemma snd_lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) (z : Z.E i) :
    snd ((lift a H).f i z) = H.s i z := rfl
@[simp] lemma π_lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) :
    (π f).comp (lift a H) = a := rfl

def ι (f : X ⟶ₖ Y) : Y.shift (-1) ⟶ₖ fiber f where
  f _ := (0 : _ →+ _).prod ((Y.reindex (by omega)).comp shift.val)
  comm h x := by
    change (fiber f).d h (mk 0 (Y.reindex (by omega) (shift.val x))) =
      mk 0 (Y.reindex (by omega) (shift.val ((Y.shift (-1)).d h x)))
    ext <;> simp

@[simp] lemma ι_f_apply (y : (Y.shift (-1)).E i) :
    (ι f).f i y = mk 0 (Y.reindex (by omega) (shift.val y)) := rfl
@[simp] lemma π_ι : (π f).comp (ι f) = 0 := rfl

section
variable [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)]

@[simp] lemma linear_π : (π f).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_ι : (ι f).Linear R := by intro i r x; ext <;> simp

end

/-! ## Fiber maps -/

variable {g : X' ⟶ₖ Y'}

/-- Map induced by a commutative square. -/
def map (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f) :
    fiber f ⟶ₖ fiber g where
  f i := (a.f i).prodMap (b.f (i-1))
  comm h x := by
    change (fiber g).d h (mk (a.f _ (fst x)) (b.f _ (snd x))) =
      mk (a.f _ (fst _)) (b.f _ (snd _))
    ext
    · simp
    · have e := congrArg (fun t => t.f _ (fst x)) w
      simp at e
      simp [e]

section
variable (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f)

@[simp] lemma fst_map (x : (fiber f).E i) :
    fst ((map a b w).f i x) = a.f i (fst x) := rfl
@[simp] lemma snd_map (x : (fiber f).E i) :
    snd ((map a b w).f i x) = b.f _ (snd x) := rfl

@[simp] lemma π_map : (π g).comp (map a b w) = a.comp (π f) := rfl
@[simp] lemma map_ι : (map a b w).comp (ι f) = (ι g).comp (b.shift _) := by
  ext <;> first | rfl | simp

end

@[simp] lemma map_id : map (f := f) (g := f) (Hom.id _) (Hom.id _) rfl = Hom.id _ := rfl

/-! ## Fiber sequence -/

end fiber

namespace ShortExact
open fiber
variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

/-- Comparison to the fiber. -/
def toFiber (s : ShortExact f g) : X ⟶ₖ fiber g :=
  lift f (Homotopy.ofEq s.comp_eq_zero)

@[simp] lemma toFiber_f_apply (s : ShortExact f g) (x : X.E i) :
    s.toFiber.f i x = fiber.mk (f.f i x) 0 := rfl

@[simp] lemma π_toFiber (s : ShortExact f g) : (π g).comp s.toFiber = f := rfl

end ShortExact

/-! ## One-sided pairings -/

namespace fiber

variable {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'}

/-- Given pairings compatible with arrows on the first input and output,
pair on fibers in those slots. -/
def pairingLeft (p : Pairing X Z X') (q : Pairing Y Z Y')
    (m : p.Maps q f (Hom.id Z) g) : Pairing (fiber f) Z (fiber g) where
  f h := biAdd
    (fun x z => mk (p.f h (fst x) z) (q.f (by omega) (snd x) z))
    (by intros; ext <;> simp) (by intros; ext <;> simp)
  leibniz {i j k i' j' k'} h hi hj hk x z := by
    ext
    · simp; rw [p.leibniz h hi hj]
    · simp
      rw [q.leibniz _ (by omega : i-1+1=i'-1) hj, m, sign_sub_one]
      simp
      abel

section
variable (p : Pairing X Z X') (q : Pairing Y Z Y') (m : p.Maps q f (Hom.id Z) g)

@[simp] lemma fst_pairingLeft (h : i+j=k) (x : (fiber f).E i) (z : Z.E j) :
    fst ((pairingLeft p q m).f h x z) = p.f h (fst x) z := rfl

@[simp] lemma snd_pairingLeft (h : i+j=k) (x : (fiber f).E i) (z : Z.E j) :
    snd ((pairingLeft p q m).f h x z) = q.f (by omega) (snd x) z := rfl

end

end fiber
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_SemiBase
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semicosimplicial combinatorics

* Generators `δ i` and relations for `SemiSimplexCategory`: `Semi.ofFaces`.
* `Semi.front`, `Semi.back`, `Semi.alt`, Leibniz identity `Semi.alt_aw`.
-/

section
noncomputable section

open Simplicial SemiSimplexCategory CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx.Semi

variable {a b c m n p q : ℕ}

/-- Inclusion into simplex category, with definitional objects. -/
def incl (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : ⦋m⦌ ⟶ ⦋n⦌ := toSimplexCategory.map f

@[simp] lemma incl_id : incl (𝟙 ⦋n⦌ₛ) = 𝟙 _ := toSimplexCategory.map_id _
@[simp] lemma incl_comp (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (g : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    incl (f ≫ g) = incl f ≫ incl g := toSimplexCategory.map_comp f g

lemma incl_injective : Function.Injective (@incl m n) := toSimplexCategory.map_injective
instance instMonoSimplexCategoryIncl (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : Mono (incl f) :=
  (inferInstance : Mono (toSimplexCategory.map f))

@[simp] lemma len_mk (n : ℕ) : ⦋n⦌ₛ.len = n := rfl

lemma le_of_hom (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : m ≤ n := SimplexCategory.le_of_mono (incl f)
lemma end_eq (f : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) : f = 𝟙 _ :=
  incl_injective (by rw [incl_id, SimplexCategory.eq_id_of_mono (incl f)])

def ofMono (f : ⦋m⦌ ⟶ ⦋n⦌) [hf : Mono f] : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ :=
  @homOfMono _ _ f hf

@[simp] lemma incl_ofMono (f : ⦋m⦌ ⟶ ⦋n⦌) [hf : Mono f] :
    incl (ofMono f) = f := @toSimplexCategory_map_homOfMono _ _ f hf

/-- The coface omitting i. -/
def δ (i : Fin (n+2)) : ⦋n⦌ₛ ⟶ ⦋n+1⦌ₛ :=
  ofMono (SimplexCategory.δ i)

@[simp] lemma incl_δ (i : Fin (n+2)) : incl (δ i) = SimplexCategory.δ i :=
  incl_ofMono _

@[simp] lemma homEquiv_δ (i : Fin (n+2)) (j : Fin (n+1)) :
    homEquiv (δ i) j = i.succAbove j := by
  exact ConcreteCategory.congr_hom (incl_δ i) j

lemma δ_comp_δ {i j : Fin (n+2)} (h : i ≤ j) :
    δ i ≫ δ j.succ = δ j ≫ δ i.castSucc :=
  incl_injective (by simp [SimplexCategory.δ_comp_δ h])

lemma factor_of_miss (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (i : Fin (n+2))
    (h : ∀ x, homEquiv f x ≠ i) :
    ∃ g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ, f = g ≫ δ i := by
  obtain ⟨g,hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (incl f) i h
  have : Mono (g ≫ SimplexCategory.δ i) := hg ▸ inferInstanceAs (Mono (incl f))
  have := mono_of_mono g (SimplexCategory.δ i)
  exact ⟨ofMono g, incl_injective (by simp [hg])⟩

lemma factor_δ (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (h : m < n+1) :
    ∃ i, ∃ g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ, f = g ≫ δ i := by
  have hn : ¬Function.Surjective (homEquiv f) := by
    intro hs
    have := Fintype.card_le_of_surjective _ hs
    simp at this
    omega
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact ⟨i, factor_of_miss f i (fun x e => hi ⟨x,e⟩)⟩

/-- Induction on the target simplex. -/
lemma hom_induction {m : ℕ} {P : ∀ {n}, (⦋m⦌ₛ ⟶ ⦋n⦌ₛ) → Prop}
    (hid : P (𝟙 _))
    (step : ∀ {n} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) i, P f → P (f ≫ δ i))
    (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : P f := by
  have h := le_of_hom f
  induction n, h using Nat.le_induction with
  | base => rw [end_eq f]; exact hid
  | succ n h ih =>
    obtain ⟨i,g,rfl⟩ := factor_δ f (by omega)
    exact step _ _ (ih g)

lemma diamond {i j : Fin (n+2)} (h : i ≤ j) {f g : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ}
    (e : f ≫ δ j.succ = g ≫ δ i.castSucc) :
    ∃ k, f = k ≫ δ i ∧ g = k ≫ δ j := by
  have hm (x) : homEquiv f x ≠ i := by
    intro he
    have eq := congrArg (fun a => homEquiv a x) e
    simp [he, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h)] at eq
  obtain ⟨k,rfl⟩ := factor_of_miss f i hm
  rw [Category.assoc, δ_comp_δ h, ← Category.assoc, cancel_mono] at e
  exact ⟨k,rfl,e.symm⟩

lemma δ_injective : Function.Injective (@δ n) :=
  fun _ _ e => SimplexCategory.δ_injective (by simpa using congrArg incl e)

/-! ## Constructing semicosimplicial objects -/

variable {C : Type*} [Category* C]

namespace Build

variable (X : ℕ → C) (d : ∀ {n}, Fin (n+2) → (X n ⟶ X (n+1)))

def eval : {n : ℕ} → (⦋m⦌ₛ ⟶ ⦋n⦌ₛ) → (X m ⟶ X n)
  | 0, f => eqToHom (congrArg X (Nat.eq_zero_of_le_zero (le_of_hom f)))
  | n+1, f =>
    if h : m = n+1 then eqToHom (congrArg X h)
    else
      let e := factor_δ f ((le_of_hom f).lt_of_ne h)
      eval e.choose_spec.choose ≫ d e.choose

lemma eval_id : eval X d (𝟙 ⦋m⦌ₛ) = 𝟙 _ := by cases m <;> simp [eval]

lemma eval_factor (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (h : m < n+1) :
    ∃ g i, f = g ≫ δ i ∧ eval X d f = eval X d g ≫ d i := by
  rw [eval, dite_eq_right h.ne]
  exact ⟨_, _, (factor_δ f h).choose_spec.choose_spec, rfl⟩

variable (rel : ∀ {n} {i j : Fin (n+2)}, i ≤ j →
    d i ≫ d j.succ = d j ≫ d i.castSucc)
include rel

lemma eval_step (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (i : Fin (n+2)) :
    eval X d (f ≫ δ i) = eval X d f ≫ d i := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero (le_of_hom f)
    obtain ⟨g,j,e,h⟩ := eval_factor X d (f ≫ δ i) (by decide)
    rw [h]
    rw [end_eq f, end_eq g] at e ⊢
    simp only [Category.id_comp] at e
    rw [δ_injective e]
  | succ n ih =>
    have cmp {f g : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ} {i j : Fin (n+3)}
        (h : j < i) (e : f ≫ δ i = g ≫ δ j) :
        eval X d f ≫ d i = eval X d g ≫ d j := by
      cases i using Fin.cases
      · exact False.elim (not_lt_of_ge (Fin.zero_le _) h)
      case succ i =>
        cases j using Fin.lastCases
        · exact False.elim (not_lt_of_ge (Fin.le_last _) h)
        case cast j =>
          have hij := Fin.castSucc_lt_succ_iff.mp h
          obtain ⟨k,rfl,rfl⟩ := diamond hij e
          rw [ih, ih, Category.assoc, Category.assoc, rel hij]
    obtain ⟨g,j,e,h⟩ := eval_factor X d (f ≫ δ i) ((le_of_hom f).trans_lt (Nat.lt_succ_self _))
    rw [h]
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact cmp hij e.symm
    · rw [(cancel_mono _).mp e]
    · exact (cmp hij e).symm

lemma eval_comp (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (g : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    eval X d (f ≫ g) = eval X d f ≫ eval X d g := by
  induction g using hom_induction with
  | hid => simp [eval_id]
  | step g i ih => rw [← Category.assoc, eval_step X d rel, eval_step X d rel, ih, Category.assoc]

end Build

section
variable (X : ℕ → C) (d : ∀ {n}, Fin (n+2) → (X n ⟶ X (n+1)))
  (rel : ∀ {n} {i j : Fin (n+2)}, i ≤ j → d i ≫ d j.succ = d j ≫ d i.castSucc)

/-- Make a semicosimplicial object from cofaces and the coface relations. -/
@[implicit_reducible] def ofFaces
    (hr : ∀ {n} {i j : Fin (n+2)}, i ≤ j → d i ≫ d j.succ = d j ≫ d i.castSucc) :
    SemiSimplexCategory ⥤ C where
  obj a := X a.len
  map f := Build.eval X d f
  map_id _ := Build.eval_id ..
  map_comp f g := Build.eval_comp X d hr f g

@[simp] lemma ofFaces_obj (n : ℕ) : (ofFaces X d rel).obj ⦋n⦌ₛ = X n := rfl

@[simp] lemma ofFaces_map_δ (i : Fin (n+2)) : (ofFaces X d rel).map (δ i) = d i := by
  change Build.eval X d (δ i) = d i
  simpa [Build.eval_id] using Build.eval_step X d rel (𝟙 _) i

end

section
variable {X Y : SemiSimplexCategory ⥤ C}

def mkNatTrans (app : ∀ n, X.obj ⦋n⦌ₛ ⟶ Y.obj ⦋n⦌ₛ)
    (nat : ∀ {n} i, X.map (δ i) ≫ app (n+1) = app n ≫ Y.map (δ i)) :
    X ⟶ Y where
  app a := app a.len
  naturality := by
    rintro ⟨m⟩ ⟨n⟩ f
    change X.map f ≫ app n = app m ≫ Y.map f
    induction f using hom_induction with
    | hid => simp
    | step f i ih => rw [X.map_comp, Category.assoc, nat, ← Category.assoc, ih, Y.map_comp,
                         Category.assoc]

@[simp] lemma mkNatTrans_app (app : ∀ n, X.obj ⦋n⦌ₛ ⟶ Y.obj ⦋n⦌ₛ) (nat) (n : ℕ) :
    (mkNatTrans app nat).app ⦋n⦌ₛ = app n := rfl

end

/-! ## Vertices, fronts, backs -/

/-! ## Alternating sums -/

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def alt (f : Fin n → A) : A := ∑ i, sign i.val • f i

lemma alt_congr {f g : Fin n → A} (h : ∀ i, f i = g i) : alt f = alt g :=
  congrArg alt (funext h)

@[simp] lemma map_alt {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (g : F) (f : Fin n → A) : g (alt f) = alt fun i => g (f i) := by simp [alt]

@[simp] lemma alt_apply (f : Fin n → A →+ B) (x : A) :
    (alt f : A →+ B) x = alt (fun i => f i x) := map_alt (AddMonoidHom.eval x) f

@[simp] lemma alt_nil (f : Fin 0 → A) : alt f = 0 := by simp [alt]

lemma alt_succ (f : Fin (n+1) → A) :
    alt f = f 0 - alt (fun i => f i.succ) := by
  rw [alt, Fin.sum_univ_succ]
  simp [alt, sub_eq_add_neg]

@[simp] lemma alt_zero : alt (fun _ : Fin n => (0 : A)) = 0 := by simp [alt]

lemma alt_sub (f g : Fin n → A) :
    alt (fun i => f i - g i) = alt f - alt g := by simp [alt, smul_sub, Finset.sum_sub_distrib]

lemma alt_smul {R : Type*} [DistribSMul R A] (r : R) (f : Fin n → A) :
    alt (fun i => r • f i) = r • alt f :=
  (map_alt ({toFun := fun x => r • x, map_zero' := smul_zero _, map_add' := smul_add _}
     : A →+ A) f).symm

-- Same induction as Betti.altSum_altSum (Geo/Betti/Basic);
-- reproduced with our sign, avoiding topology dependencies here.
lemma alt_alt (f : Fin (n+1) → Fin n → A)
    (h : ∀ i j : Fin n, i ≤ j → f j.succ i = f i.castSucc j) :
    alt (fun i => alt (f i)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [alt_succ]
    have e : (fun i : Fin (n + 1) => alt (f i.succ)) =
        fun i => f 0 i - alt (fun j => f i.succ j.succ) := by
      funext i
      rw [alt_succ, h 0 i (Fin.zero_le i)]
      rfl
    rw [e, alt_sub, ih (fun i j => f i.succ j.succ), sub_zero, sub_self]
    intro i j hij
    exact h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)

end OAI.NumberTheory.Transcendence.Cx.Semi
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal towers and product totalization

`Tower X`: horizontal differential on `X : ℕ → Cx`.
`T.tot`: product total with differential `d_horiz + sign p * d_vert`.
* `X p`, `T.d p`: columns and horizontal differential
* `Tower.eval p`: component at p (vertical degree i-p)
* `Tower.Hom.tot` functoriality; scalar with `[∀ p, (X p).Scalar R] [T.IsLinear R]`
* `T.π` edge projection, `T.aug` from augmentation of row

See `TowerExact` for vanishing, edge sequences, quasi-isomorphisms.
-/

section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

lemma Hom.congr_f {X : Cx} {Y : Cx} {f g : X ⟶ₖ Y} (h : f = g) {i : ℤ} (x : X.E i) :
    f.f i x = g.f i x := by rw [h]
lemma Hom.congr_H {X : Cx} {Y : Cx} {f g : X ⟶ₖ Y} (h : f = g) {i : ℤ} (x : X.H i) :
    f.H i x = g.H i x := by rw [h]

/-- A complex of complexes, in nonnegative horizontal degrees. -/
structure Tower (X : ℕ → Cx.{u}) where
  d (p : ℕ) : X p ⟶ₖ X (p+1)
  d_d (p : ℕ) : (d (p+1)).comp (d p) = 0

attribute [simp] Tower.d_d

namespace Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z₁ : ℕ → Cx.{w}}
  {T : Tower X} {U : Tower Y} {V : Tower Z₁}
  {i j k : ℤ} {p q : ℕ} {R S : Type*} [Ring R] [Ring S]

@[simp] lemma d_d_f (T : Tower X) (p : ℕ) (x : (X p).E i) :
    (T.d (p+1)).f i ((T.d p).f i x) = 0 := Hom.congr_f (T.d_d p) x

@[simp] lemma d_d_H (T : Tower X) (p : ℕ) (x : (X p).H i) :
    (T.d (p+1)).H i ((T.d p).H i x) = 0 := by simpa [-d_d] using Hom.congr_H (T.d_d p) x

structure Hom (T : Tower X) (U : Tower Y) where
  app (p : ℕ) : X p ⟶ₖ Y p
  comm (p : ℕ) : (U.d p).comp (app p) = (app (p+1)).comp (T.d p)

class IsLinear (T : Tower X) (R : Type*) [Ring R] [∀ p, (X p).Scalar R] : Prop where
  linear (p : ℕ) : (T.d p).Linear R

@[simp] lemma linear_d (T : Tower X) [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) : (T.d p).Linear R :=
  IsLinear.linear p

@[simp] lemma d_f_smul [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) (r : R) (x : (X p).E i) :
    (T.d p).f i (r • x) = r • (T.d p).f i x := linear_d ..

@[simp] lemma d_H_smul [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) (r : R) (x : (X p).H i) :
    (T.d p).H i (r • x) = r • (T.d p).H i x := (linear_d T p).H_smul ..

attribute [local instance] Cx.scalarInt in
lemma linear_int (T : Tower X) : T.IsLinear ℤ where
  linear _ := Cx.Hom.linear_int _

namespace Hom

@[simp] lemma comm_f (f : T.Hom U) (p : ℕ) (x : (X p).E i) :
    (U.d p).f i ((f.app p).f i x) = (f.app (p+1)).f i ((T.d p).f i x) :=
  Cx.Hom.congr_f (f.comm p) x

@[simp] lemma comm_H (f : T.Hom U) (p : ℕ) (x : (X p).H i) :
    (U.d p).H i ((f.app p).H i x) = (f.app (p+1)).H i ((T.d p).H i x) := by
  simpa using Cx.Hom.congr_H (f.comm p) x

lemma app_injective : Function.Injective (app : Hom T U → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext]
lemma ext {α β : Hom T U} (h : ∀ a, α.app a = β.app a) : α = β :=
  app_injective (funext h)

def id (T : Tower X) : Hom T T where
  app _ := Cx.Hom.id _
  comm _ := rfl

def comp (β : Hom U V) (α : Hom T U) : Hom T V where
  app p := (β.app p).comp (α.app p)
  comm f := by rw [← Cx.Hom.comp_assoc, β.comm, Cx.Hom.comp_assoc, α.comm, ← Cx.Hom.comp_assoc]

@[simp] lemma id_app (p : ℕ) : (id T).app p = Cx.Hom.id _ := rfl
@[simp] lemma comp_app (β : Hom U V) (α : Hom T U) (p : ℕ) :
    (β.comp α).app p = (β.app p).comp (α.app p) := rfl
@[simp] lemma id_comp (α : Hom T U) : (id U).comp α = α := rfl
@[simp] lemma comp_id (α : Hom T U) : α.comp (id T) = α := rfl

instance instZero : Zero (Hom T U) := ⟨⟨0, by simp⟩⟩
instance instAdd : Add (Hom T U) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by ext; simp⟩⟩
instance instNeg : Neg (Hom T U) :=
  ⟨fun α => ⟨-α.app, fun _ => by ext; simp⟩⟩
instance instSub : Sub (Hom T U) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by ext; simp⟩⟩
instance instSMulNat : SMul ℕ (Hom T U) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp⟩⟩
instance instSMulInt : SMul ℤ (Hom T U) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp⟩⟩

@[simp] lemma zero_app (p : ℕ) : (0 : Hom T U).app p = 0 := rfl
@[simp] lemma add_app (α β : Hom T U) (p : ℕ) : (α + β).app p = α.app p + β.app p := rfl
@[simp] lemma neg_app (α : Hom T U) (p : ℕ) : (-α).app p = -α.app p := rfl
@[simp] lemma sub_app (α β : Hom T U) (p : ℕ) : (α - β).app p = α.app p - β.app p := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : Hom T U) (p : ℕ) : (n • α).app p = n • α.app p := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : Hom T U) (p : ℕ) : (n • α).app p = n • α.app p := rfl

end Hom

/-! ## Total -/

/-- Vertical degree. Kept as `vdeg` to shield the dependent occurrences
from definitional simplification (cast through addition). -/
abbrev vdeg (i : ℤ) (p : ℕ) : ℤ := i - p


abbrev Entries (_ : Tower X) (i : ℤ) := ∀ p : ℕ, (X p).E (vdeg i p)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def horAux (T : Tower X) (h : i+1=j) : T.Entries i →+ T.Entries j :=
  AddMonoidHom.pi fun
    | 0 => 0
    | p+1 => ((X (p+1)).reindex (by 
                                      exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@id (@Eq Int (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i p) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg j (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Decidable.byContradiction (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (Int.instDecidableEq (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) fun (a : Not (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))) False (@Int.lt_or_gt_of_ne (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) a) (fun (h₁ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool
    (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@Option.none Int)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addEquality_sat (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Int.sub_eq_zero_of_eq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j h))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Int.natCast_add p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))))
    (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0)
    (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))) fun (h₂ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible
    (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addEquality_sat (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@id (@Eq Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))))))) (@Int.sub_eq_zero_of_eq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j h))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub)
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))
    (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Int.natCast_add p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p)
    (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))
    (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))))))).comp <|
        ((T.d p).f _).comp (Pi.evalAddMonoidHom _ p)

@[simp] lemma horAux_zero (h : i+1=j) (x : T.Entries i) : T.horAux h x 0 = 0 := rfl

/-! ## Mapping -/

/-! ## Edge -/

/-! ## Fiber -/

end Tower
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Coact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_global _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_global _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Godement coaction on rings and modules

Fix a sheaf of rings `R`, with its coaction (`RingSh.coact`). The structure
of an R-module sheaf can also be encoded as a compatible coaction on the
family of stalk modules, semilinear over `R.coact`. We use this to give:

* The constructor `ModSh.ofCoact`;
* A coaction test based on generators;
* A sheaf morphism test based on generators (`ModSh.map_of_span`).

Indeed, compatibility with coaction is a semilinear condition.
This is useful for algebraic constructions such as tensor products.

Here `Geo.Log.AssocSh` is imported for the already established ring coaction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)
variable {X : Site} {Y : Site}

namespace Site.G

section

variable {R : X.pt → Type*} [∀ p, Semiring (R p)]
  {A : X.pt → Type*} [∀ p, AddCommMonoid (A p)] [∀ p, Module (R p) (A p)]
  {S : X.pt → Type*} [∀ p, Semiring (S p)]
  {B : X.pt → Type*} [∀ p, AddCommMonoid (B p)] [∀ p, Module (S p) (B p)]
  {p : X.pt}

variable {σ : ∀ p, R p →+* S p} (u : ∀ p, A p →ₛₗ[σ p] B p)

def mapLinear : G A p →ₛₗ[mapRingHom (p := p) σ] G B p where
  __ := mapAddHom (fun p ↦ (u p).toAddMonoidHom)
  map_smul' := by
    intro r a
    change map (fun p ↦ u p) _ = map (fun p ↦ σ p) _ • map (fun p ↦ u p) _
    induction r, a using inductionOn₂
    simp [← germ_smul, LinearMap.map_smulₛₗ]

lemma mapLinear_apply (a : G A p) : mapLinear u a = map (fun p ↦ u p) a := rfl

end

end Site.G

namespace Geom

variable (f : Geom X Y)
  {R : X.pt → Type*} [∀ p, Semiring (R p)]
  {A : X.pt → Type*} [∀ p, AddCommMonoid (A p)] [∀ p, Module (R p) (A p)]
  {S : Y.pt → Type*} [∀ p, Semiring (S p)]
  {B : Y.pt → Type*} [∀ p, AddCommMonoid (B p)] [∀ p, Module (S p) (B p)]
  {σ : ∀ p, S (f p) →+* R p} (u : ∀ p, B (f p) →ₛₗ[σ p] A p)
  {p : X.pt}

def gOverLinear : G B (f p) →ₛₗ[f.gOverRingHom (p := p) σ] G A p where
  __ := f.gOverAddHom (fun p ↦ (u p).toAddMonoidHom)
  map_smul' := f.gOver_map₂ (fun p ↦ σ p) (fun p ↦ u p) (fun p ↦ u p)
    (fun _ ↦ (· • ·)) (fun _ ↦ (· • ·)) (fun p ↦ (u p).map_smulₛₗ)

end Geom

variable {R : RingSh X}

lemma RingSh.extract_coact (R : RingSh X) (p : X.pt) (r : R p) :
    (R.coact p r).extract = r := R.sheets.extract_coact p r

lemma RingSh.dup_coact (R : RingSh X) (p : X.pt) (r : R p) :
    (R.coact p r).dup = G.mapRingHom R.coact (R.coact p r) := R.sheets.dup_coact p r

namespace ModSh

def coact (M : ModSh R) (p : X.pt) : M p →ₛₗ[R.coact p] G M p where
  __ := M.sheets.coactAddHom p
  map_smul' := by
    have h : R.sheets.Map₂ M.sheets M.sheets (fun _ ↦ (· • ·)) :=
      fun _ _ _ ↦ M.good_smul
    exact h.coact p

lemma coact_apply (M : ModSh R) (p : X.pt) (x : M p) :
    M.coact p x = M.sheets.coact p x := rfl

section Constructor

variable {A : X.pt → Type*} [∀ p, AddCommGroup (A p)] [∀ p, Module (R p) (A p)]
  (δ : ∀ p, A p →ₛₗ[R.coact p] G A p)
  (h : G.IsCoaction (fun p ↦ δ p))

@[implicit_reducible] def ofCoactCore : ModSh R :=
  let a := Sheets.ofCoalgebra _ h
  have ha : a.coact = fun p x ↦ δ p x := Sheets.coact_ofCoalgebra ..
  have ha' : a.Additive :=
    Sheets.additive_of_coact_add a (by rw [ha]; exact fun p ↦ map_add (δ p))
  have hsmul : R.sheets.Map₂ a a (fun _ ↦ (· • ·)) :=
    (Sheets.map₂_iff_coact ..).mpr (by rw [ha]; exact fun p ↦ (δ p).map_smulₛₗ)
  { stalk := A
    sheets := a
    good_zero := ha'.zero _
    good_add := fun hx ↦ ha'.add hx
    good_neg := fun hx ↦ ha'.neg hx
    good_smul := fun hx ↦ hsmul hx }

/-- Construct a module sheaf from a semilinear comonad coaction on a
family of modules. -/
abbrev ofCoact : ModSh R :=
  { ofCoactCore δ h with
    stalk := A
    instAddCommGroup := fun _ ↦ inferInstance
    instModule := fun _ ↦ inferInstance }

lemma coact_ofCoact (p : X.pt) : (ofCoact δ h).coact p = δ p :=
  LinearMap.ext fun x ↦ congrFun (congrFun (Sheets.coact_ofCoalgebra _ h) p) x

/-- The coaction axioms on a single element. -/
def CoherentAt {p : X.pt} (x : A p) : Prop :=
  (δ p x).extract = x ∧ (δ p x).dup = G.mapLinear δ (δ p x)

lemma coherentAt_of_map {B : X.pt → Type*} (b : Sheets B) (g : ∀ p, B p → A p)
    (hg : ∀ p x, δ p (g p x) = G.map g (b.coact p x)) (p : X.pt) (x : B p) :
    CoherentAt δ (g p x) :=
  ⟨by simp [hg], by
    rw [hg, G.mapLinear_apply, G.dup_map, b.dup_coact, G.map_map, G.map_map]
    simp_rw [hg]⟩

lemma coherentAt_zero (p : X.pt) : CoherentAt δ (0 : A p) := by simp [CoherentAt]

lemma CoherentAt.add {δ : ∀ p, A p →ₛₗ[R.coact p] G A p}
    {p : X.pt} {x y : A p} (hx : CoherentAt δ x) (hy : CoherentAt δ y) :
    CoherentAt δ (x + y) :=
  ⟨by rw [map_add, G.extract_add, hx.1, hy.1],
   by rw [map_add, G.dup_add, hx.2, hy.2, map_add]⟩

lemma CoherentAt.smul {δ : ∀ p, A p →ₛₗ[R.coact p] G A p}
    {p : X.pt} {x : A p} (r : R p) (hx : CoherentAt δ x) :
    CoherentAt δ (r • x) :=
  ⟨by rw [LinearMap.map_smulₛₗ, G.extract_smul, hx.1, R.extract_coact],
   by rw [LinearMap.map_smulₛₗ, G.dup_smul, hx.2, R.dup_coact, LinearMap.map_smulₛₗ]⟩

lemma isCoaction_of_coherentAt (hc : ∀ p (x : A p), CoherentAt δ x) :
    G.IsCoaction (fun p ↦ δ p) :=
  ⟨fun p x ↦ (hc p x).1, fun p x ↦ (hc p x).2⟩

/-- Test coaction axioms on generators. -/
lemma isCoaction_of_span (s : ∀ p, Set (A p))
    (hs : ∀ p, Submodule.span (R p) (s p) = ⊤)
    (hc : ∀ p, ∀ x ∈ s p, CoherentAt δ x) :
    G.IsCoaction (fun p ↦ δ p) := by
  apply isCoaction_of_coherentAt
  intro p x
  have : x ∈ Submodule.span (R p) (s p) := by rw [hs]; trivial
  induction this using Submodule.span_induction with
  | mem => exact hc p _ ‹_›
  | zero => exact coherentAt_zero δ p
  | add _ _ _ _ a b => exact a.add b
  | smul _ _ _ a => exact a.smul _

lemma isCoaction_of_map_span {B : X.pt → Type*} (b : Sheets B)
    (g : ∀ p, B p → A p)
    (hg : ∀ p x, δ p (g p x) = G.map g (b.coact p x))
    (hs : ∀ p, Submodule.span (R p) (Set.range (g p)) = ⊤) :
    G.IsCoaction (fun p ↦ δ p) :=
  isCoaction_of_span δ _ hs (by rintro p _ ⟨x, rfl⟩; exact coherentAt_of_map δ b g hg p x)

end Constructor

variable {S : RingSh X}
  {A : X.pt → Type*} {B : X.pt → Type*} {a : Sheets A} {b : Sheets B}

section

variable (M : ModSh R) (N : ModSh S) (σ : R.Hom S)
  (u : ∀ p, M p →ₛₗ[σ p] N p)

/-- Elements on which this candidate map respects coaction. -/
def mapDomain (p : X.pt) : Submodule (R p) (M p) where
  carrier := {x | N.coact p (u p x) = G.mapLinear u (M.coact p x)}
  zero_mem' := by simp
  add_mem' := by simp only [Set.mem_ofPred_eq]; intro _ _ hx hy; simp [hx, hy]
  smul_mem' := by
    have hσ (x : R p) : S.coact p (σ p x) = G.mapRingHom σ (R.coact p x) :=
      σ.good.coact p x
    simp only [Set.mem_ofPred_eq]
    intro r x hx
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ,
      LinearMap.map_smulₛₗ, hx, hσ]

lemma map_iff_mem_mapDomain :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔ ∀ p x, x ∈ M.mapDomain N σ u p :=
  Sheets.map_iff_coact ..

lemma mem_mapDomain {g : ∀ p, A p → M p}
    (hg : a.Map M.sheets g)
    (hug : a.Map N.sheets (fun p x ↦ u p (g p x))) (p : X.pt) (x : A p) :
    g p x ∈ M.mapDomain N σ u p := by
  change N.sheets.coact p _ = G.map (fun p ↦ u p) (M.sheets.coact p _)
  rw [hug.coact, hg.coact, G.map_map]

lemma map_of_span {g : ∀ p, A p → M p}
    (hg : a.Map M.sheets g)
    (hs : ∀ p, Submodule.span (R p) (Set.range (g p)) = ⊤)
    (hug : a.Map N.sheets (fun p x ↦ u p (g p x))) :
    M.sheets.Map N.sheets (fun p ↦ u p) := by
  refine (map_iff_mem_mapDomain ..).mpr (fun p x ↦ ?_)
  suffices ⊤ ≤ M.mapDomain N σ u p from this trivial
  rw [← hs, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  exact M.mem_mapDomain N σ u hg hug p y

end

end ModSh

/-! ### Ring version of the constructor -/

namespace RingSh

variable {A : X.pt → Type*} [∀ p, CommRing (A p)]
  (δ : ∀ p, A p →+* G A p)
  (h : G.IsCoaction (fun p ↦ δ p))

@[implicit_reducible] def ofCoactCore : RingSh X :=
  let a := Sheets.ofCoalgebra _ h
  have ha : a.coact = fun p x ↦ δ p x := Sheets.coact_ofCoalgebra ..
  have ha' : a.Additive :=
    Sheets.additive_of_coact_add a (by rw [ha]; exact fun p ↦ map_add (δ p))
  have hone : a.Global 1 :=
    (Sheets.global_iff_coact ..).mpr (by rw [ha]; exact fun p ↦ map_one (δ p))
  have hmul : a.Map₂ a a (fun _ ↦ (· * ·)) :=
    (Sheets.map₂_iff_coact ..).mpr (by rw [ha]; exact fun p ↦ map_mul (δ p))
  { stalk := A
    sheets := a
    good_zero := ha'.zero _
    good_add := fun hx ↦ ha'.add hx
    good_neg := fun hx ↦ ha'.neg hx
    good_one := hone _
    good_mul := fun hx ↦ hmul hx }

end RingSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_BC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_global _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_global _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The base-change predicate for ringed site modules

A semilinear map exhibits pullback iff it does so on each point.
Here we use this pointwise condition to define `ModSh.Map.IsBC` and
deduce the universal property (`lift`, `liftMap`).

Whenever possible, it's helpful to use this predicate rather than
actual pullbacks. E.g. to base change a map, see `IsBC.baseChange`
or `IsBC.baseChangeMap`; to compare two models, see `IsBC.liftEquiv`.

See also `ModSh.Pull` for existence of pullbacks, `ModSh.Push` for
pushforwards.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open Function

variable {X : Site} {Y : Site} {Z : Site}
  {R : RingSh X} {S : RingSh Y} {T : RingSh Z}
  {M : ModSh R} {M' : ModSh R}
  {N : ModSh S} {N' : ModSh S}
  {P : ModSh T}
  {f : Geom X Y} {g : Geom Y Z}
  {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {u : Map φ N M} {v : Map ψ P N}

def IsBC (u : Map φ N M) : Prop :=
  ∀ p, OAI.NumberTheory.Transcendence.IsBC (φ p) (u p)

namespace IsBC

lemma ext_hom (hu : u.IsBC) {w w' : M.Hom M'}
    (h : ∀ p x, w p (u p x) = w' p (u p x)) : w = w' :=
  Hom.ext (funext fun p ↦ (hu p).ext (h p))

/-- Universal property on the same site. -/
def lift (hu : u.IsBC) (w : Map φ N M') : M.Hom M' where
  stalk p := (hu p).lift (w p)
  good := by
    apply M.map_of_span M' (RingSh.Hom.id R) (fun p ↦ (hu p).lift (w p)) u.good
      (fun p ↦ (hu p).span_range)
    exact fun _ _ hs ↦ (w.good hs).congr (fun p _ ↦ ((hu p).lift_apply _ _).symm)

lemma lift_apply (hu : u.IsBC) (w : Map φ N M') (p : X.pt) (x : N (f p)) :
    hu.lift w p (u p x) = w p x :=
  (hu p).lift_apply _ _

/-- Base change a map `a` along `φ`.

Here `u` exhibits `M` as the pullback of `N`. In the most common use
`u'` will also exhibit `M'` as the pullback of `N'`, but this isn't
required to construct the induced hom. -/
def baseChange (hu : u.IsBC) (u' : Map φ N' M') (a : N.Hom N') :
    M.Hom M' :=
  hu.lift (u'.precomp a)

lemma baseChange_apply (hu : u.IsBC) (u' : Map φ N' M') (a : N.Hom N')
    (p : X.pt) (x : N (f p)) :
    hu.baseChange u' a p (u p x) = u' p (a (f p) x) :=
  hu.lift_apply _ p x

lemma baseChange_id (hu : u.IsBC) :
    hu.baseChange u (Hom.id N) = Hom.id M :=
  hu.ext_hom (hu.baseChange_apply u (Hom.id N))

lemma baseChange_comp (hu : u.IsBC) {u' : Map φ N' M'} (hu' : u'.IsBC)
    {N'' : ModSh S} {M'' : ModSh R} (u'' : Map φ N'' M'')
    (b : N'.Hom N'') (a : N.Hom N') :
    hu.baseChange u'' (b.comp a) = (hu'.baseChange u'' b).comp (hu.baseChange u' a) :=
  hu.ext_hom (by simp [baseChange_apply])

end IsBC

end OAI.NumberTheory.Transcendence.ModSh.Map
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_CxSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instSub _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instZero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.moduleH _root_.OAI.NumberTheory.Transcendence.Cx.moduleHComm _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HEquiv_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HSemilinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.fLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.fSemilinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_inverse_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.inverse_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.NatX.add_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.id_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.ofNatTrans_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.whisker_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.desc_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.smulMap_f_apply _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complexes of sheaves and arrows

`CxSh.Hom` = chain map.
`CxSh.Arrow A B` = over a geometric map `base` **from B's site to A's site**;
sends sections of A to sections of B (over pulled-back domains).
`Sh.Piece f U V` = over `f : Geom S T`, a morphism **from V to the
inverse image of U**. Thus an Arrow and a Piece with the same orientations
give a section map from sections of A over U to sections of B over V.

No boundedness conventions in this file.
-/

section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v
variable {S : Site} {T : Site} {R : Site} {Q : Site}

structure CxSh (S : Site.{u}) where
  stalk : S.pt → Cx.{v}
  sheets (i : ℤ) : Sheets (fun p => (stalk p).E i)
  additive (i : ℤ) : (sheets i).Additive
  d_map {i j} (h : i+1=j) : (sheets i).Map (sheets j) (fun p => (stalk p).d h)

attribute [instance] CxSh.additive

namespace CxSh

@[implicit_reducible]
def term (A : CxSh S) (i : ℤ) : AbSh S :=
  ⟨_, A.sheets i, A.additive i⟩

def d (A : CxSh S) {i j} (h : i+1=j) : (A.term i).Hom (A.term j) :=
  ⟨_, A.d_map h⟩

structure Hom (A : CxSh S) (B : CxSh S) where
  app (p : S.pt) : A.stalk p ⟶ₖ B.stalk p
  map (i : ℤ) : (A.sheets i).Map (B.sheets i) (fun p => (app p).f i)

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}

def term (f : A.Hom B) (i : ℤ) : (A.term i).Hom (B.term i) :=
  ⟨_, f.map i⟩

lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {f g : A.Hom B} (h : ∀ p, f.app p = g.app p) : f = g :=
  app_injective (funext h)

def id (A : CxSh S) : A.Hom A :=
  ⟨fun _ => .id _, fun _ => .id _⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), fun i => (g.map i).comp (f.map i)⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl

instance instZero : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ _ => Sheets.good_zero _ _⟩⟩

instance instAdd : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun i _ _ hs => (f.map i hs).add (g.map i hs)⟩⟩

instance instNeg : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun i _ _ hs => (f.map i hs).neg⟩⟩

instance instSub : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun i _ _ hs => (f.map i hs).sub (g.map i hs)⟩⟩

instance instSMulNat : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun i _ _ hs => (f.map i hs).nsmul n⟩⟩

instance instSMulInt : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun i _ _ hs => (f.map i hs).zsmul z⟩⟩

instance instAddCommGroup : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

end Hom

end CxSh

@[implicit_reducible]
def Geom.pullCx (f : Geom S T) (A : CxSh T) : CxSh S where
  stalk p := A.stalk (f p)
  sheets i := f.pullSheets (A.sheets i)
  additive i := f.pull_additive (A.sheets i)
  d_map h := f.pull_map (A.d_map h)

namespace CxSh

structure Arrow (A : CxSh T) (B : CxSh S) where
  base : Geom S T
  app (p : S.pt) : A.stalk (base p) ⟶ₖ B.stalk p
  map (i : ℤ) : (base.pullSheets (A.sheets i)).Map (B.sheets i)
    (fun p => (app p).f i)

@[implicit_reducible]
def Hom.arrow {A : CxSh S} {B : CxSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map i := by rw [Geom.pull_id]; exact u.map i

namespace Arrow

variable {A : CxSh T} {B : CxSh S} {C : CxSh R} {D : CxSh Q}

lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl

lemma ext_apply {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p (h : f.base p = g.base p) i x,
      (f.app p).f i x = (g.app p).f i (h ▸ x)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => Cx.Hom.ext (ha p rfl)
  rfl

@[implicit_reducible]
def ofHom (f : Geom S T) (u : (f.pullCx A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

def hom (u : A.Arrow B) : (u.base.pullCx A).Hom B :=
  ⟨u.app, u.map⟩

@[implicit_reducible]
def id (A : CxSh T) : A.Arrow A := (Hom.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map i := (u.map i).pull_trans (v.map i)

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (Geom.comp_id _) fun _ => .refl _

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (Geom.id_comp _) fun _ => .refl _

end Arrow

lemma Hom.comp_arrow {A : CxSh S} {B : CxSh S} {C : CxSh S}
    (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext (Geom.comp_id _).symm fun _ => .refl _

@[implicit_reducible]
def sectionCx (A : CxSh S) (U : Sh S) : Cx where
  E i := AddCommGrpCat.of (U.sheets.Hom (A.sheets i))
  d h := {
    toFun := fun x => ⟨fun p y => (A.stalk p).d h (x p y), (A.d_map h).comp x.map⟩
    map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _)
    map_add' := fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _) }
  d_d _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_d ..)

end CxSh

namespace Sh

structure Piece (f : Geom S T) (U : Sh T) (V : Sh S) where
  app (p : S.pt) : V p → U (f p)
  map : V.sheets.Map (f.pullSheets U.sheets) app

namespace Piece

variable {f : Geom S T} {g : Geom R S}
variable {U : Sh T} {V : Sh S} {W : Sh R}

def ofHom {U : Sh T} {V : Sh T} (i : V.Hom U) : Piece (.id T) U V :=
  ⟨i.app, by rw [Geom.pull_id]; exact i.map⟩

def id (U : Sh T) : Piece (.id T) U U :=
  ofHom (Sheets.id _)

def ofMap (i : V.Hom (f.pullSh U)) : Piece f U V :=
  ⟨i.app, i.map⟩

def canonical (f : Geom S T) (U : Sh T) : Piece f U (f.pullSh U) :=
  ofMap (Sheets.id _)

def chart {U : T.Obj} (i : V.sheets.Hom (f.over U)) : Piece f (T.yon U) V :=
  ⟨i.app, by change V.sheets.Map (f.pullSheets (T.chart U)) _; rw [f.pull_chart]; exact i.map⟩

def unit (f : Geom S T) (V : Sh S) : Piece f (Sh.const T Unit) V :=
  ⟨fun _ _ => (), by
    change V.sheets.Map (f.pullSheets (Sheets.const T Unit)) _
    rw [f.pull_const]
    exact fun _ _ _ => Sheets.global_const S () _⟩

@[ext] lemma ext {i j : Piece f U V} (h : ∀ p x, i.app p x = j.app p x) : i = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  obtain rfl : i = j := funext fun p => funext (h p)
  rfl

end Piece

end Sh

namespace CxSh

variable {U : Sh T} {V : Sh S}
variable {A : CxSh T} {B : CxSh S}

def sectionEval (A : CxSh T) (U : Sh T) (p : T.pt) (x : U p) :
    A.sectionCx U ⟶ₖ A.stalk p where
  f i := Sheets.evalAdd _ (A.sheets i) p x
  comm _ _ := rfl

lemma section_ext {i : ℤ} {s t : (A.sectionCx U).E i}
    (h : ∀ p x, (A.sectionEval U p x).f i s = (A.sectionEval U p x).f i t) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))

lemma map_sectionEval {i : ℤ} (s : (A.sectionCx U).E i) :
    U.sheets.Map (A.sheets i) (fun p x => (A.sectionEval U p x).f i s) :=
  Sheets.Hom.map s

def mkSection (A : CxSh T) {i : ℤ} (s : ∀ p, U p → (A.stalk p).E i)
    (hs : U.sheets.Map (A.sheets i) s) : (A.sectionCx U).E i :=
  ⟨s, hs⟩

namespace Arrow

def onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    A.sectionCx U ⟶ₖ B.sectionCx V where
  f i := {
    toFun := fun s =>
      B.mkSection
        (fun p x => (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s))
        (((u.map i).comp (u.base.pull_map (A.map_sectionEval s))).comp k.map)
    map_zero' := by
      apply section_ext
      intro p x
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i 0) = _
      rw [map_zero, map_zero, map_zero]
    map_add' := by
      intro s t
      apply section_ext
      intro p x
      rw [map_add]
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i (s+t)) = _
      rw [map_add, map_add]
      rfl }
  comm h s :=
    section_ext fun p x => (u.app p).comm h _

end Arrow

def res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) :
    A.sectionCx U ⟶ₖ A.sectionCx V :=
  (Arrow.id A).onSection (.ofHom i)

namespace Hom

variable {C : CxSh T}

def onSection (f : A.Hom C) (U : Sh T) : A.sectionCx U ⟶ₖ C.sectionCx U :=
  f.arrow.onSection (.id _)

end Hom

abbrev globalCx (A : CxSh S) := A.sectionCx (Sh.const S Unit)

@[implicit_reducible]
def presheaf (A : CxSh S) : S.Objᵒᵖ ⥤ Cx where
  obj U := A.sectionCx (S.yon U.unop)
  map i := A.res (S.yonMap i.unop)
  map_id U := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (𝟙 _) p x)).f j s = _
    erw [S.map_id]
    rfl
  map_comp {U _ _} i k := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (k.unop ≫ i.unop) p x)).f j s = _
    erw [S.map_comp]
    rfl

@[implicit_reducible]
def const (S : Site) (X : Cx) : CxSh S where
  stalk _ := X
  sheets i := Sheets.const S (X.E i)
  additive _ := Sheets.const_additive S _
  d_map _ := Sheets.map_const S _

@[implicit_reducible]
def Arrow.const (f : Geom S T) {X : Cx} {Y : Cx} (u : X ⟶ₖ Y) :
    (CxSh.const T X).Arrow (CxSh.const S Y) where
  base := f
  app _ := u
  map i := by
    change (f.pullSheets (Sheets.const _ _)).Map (Sheets.const _ _) _
    rw [f.pull_const]
    exact Sheets.map_const S (u.f i)

end CxSh
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_AssocCx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaf complexes generated by presheaves

* `S.assocCx P`: Sheafified stalkwise complex.
* `S.cxGerm P x`: germ chain map into a stalk.
* `S.assocUnit P`: presheaf sections to sections.
* `S.liftArrow P f k`: map out over a geometric map f. Its effect on germs is by definition
  evaluation of the corresponding presheaf map.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

universe u

@[implicit_reducible]
def Cx.atDegree (i : ℤ) : Cx.{u} ⥤ AddCommGrpCat.{u} where
  obj X := X.E i
  map f := AddCommGrpCat.ofHom (f.f i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Defeq the composite with `atDegree`, with better reducibility. -/
@[implicit_reducible]
def Cx.familyAt {I : Type*} [Category* I] (P : I ⥤ Cx) (i : ℤ) : I ⥤ AddCommGrpCat where
  obj U := (P.obj U).E i
  map f := (P ⋙ Cx.atDegree i).map f
  map_id U := (P ⋙ Cx.atDegree i).map_id U
  map_comp f g := (P ⋙ Cx.atDegree i).map_comp f g

namespace Site

variable (S : Site) (P : S.Objᵒᵖ ⥤ Cx)

abbrev assocTerm (i : ℤ) : AbSh S := S.assocAb (Cx.familyAt P i)

def termGerm {U : S.Obj} {p : S.pt} (i : ℤ) (x : S.ptOver U p) :
    (P.obj (op U)).E i →+ (S.assocTerm P i).stalk p :=
  S.abGerm (Cx.familyAt P i) x

lemma termGerm_map {U V : S.Obj} {p : S.pt} (i : ℤ) (g : V ⟶ U) (y : S.ptOver V p) (s) :
    S.termGerm P i y ((P.map g.op).f i s) = S.termGerm P i (S.map g p y) s :=
  S.abGerm_map (Cx.familyAt P i) g y s

lemma termGerm_surj {p : S.pt} (i) (t : (S.assocTerm P i).stalk p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : (P.obj (op U)).E i), S.termGerm P i x s = t :=
  S.abGerm_surj _ t

def termLift {p : S.pt} (i : ℤ) {Z : Type*} [AddCommGroup Z]
    (m : ∀ U, S.ptOver U p → (P.obj (op U)).E i →+ Z)
    (h : ∀ ⦃U V⦄ (g : V ⟶ U) y s, m V y ((P.map g.op).f i s) = m U (S.map g p y) s) :
    (S.assocTerm P i).stalk p →+ Z :=
  S.abGermLift (Cx.familyAt P i) m h

def termD (p : S.pt) {i j} (h : i+1=j) :
    (S.assocTerm P i).stalk p →+ (S.assocTerm P j).stalk p :=
  S.termLift P i
    (fun U x => (S.termGerm P j x).comp ((P.obj (op U)).d h))
    (by
      intro U V g y s
      dsimp only [AddMonoidHom.comp_apply]
      rw [Cx.Hom.comm, termGerm_map])

lemma termD_germ {p : S.pt} {i j} (h : i+1=j) {U : S.Obj} (x : S.ptOver U p) (s) :
    S.termD P p h (S.termGerm P i x s) =
    S.termGerm P j x ((P.obj (op U)).d h s) := rfl

@[implicit_reducible]
def assocCxStalk (p : S.pt) : Cx where
  E i := (S.assocTerm P i).stalk p
  d := S.termD P p
  d_d h g t := by
    obtain ⟨U,x,s,rfl⟩ := S.termGerm_surj P _ t
    rw [termD_germ, termD_germ, Cx.d_d, map_zero]

@[implicit_reducible]
def assocCx : CxSh S where
  stalk := S.assocCxStalk P
  sheets i := (S.assocTerm P i).sheets
  additive i := (S.assocTerm P i).additive
  d_map {i j} h := by
    refine S.assoc_map ((Cx.familyAt P i) ⋙ forget _)
      (a := (S.assocTerm P j).sheets) (m := fun p => S.termD P p h) ?_
    intro U s
    exact S.abGerm_good (Cx.familyAt P j) ((P.obj (op U)).d h s)

variable {U V : S.Obj} {p : S.pt}

def cxGerm (x : S.ptOver U p) :
    P.obj (op U) ⟶ₖ (S.assocCx P).stalk p where
  f i := S.termGerm P i x
  comm _ _ := rfl

lemma cxGerm_map (g : V ⟶ U) (y : S.ptOver V p) (i s) :
    (S.cxGerm P y).f i ((P.map g.op).f i s) = (S.cxGerm P (S.map g p y)).f i s :=
  S.termGerm_map P i g y s

lemma cxGerm_surj (i) (t : ((S.assocCx P).stalk p).E i) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : (P.obj (op U)).E i),
      (S.cxGerm P x).f i s = t :=
  S.termGerm_surj P i t

lemma cxGerm_good (i) (s : (P.obj (op U)).E i) :
    ((S.assocCx P).sheets i).Good (fun _ x => (S.cxGerm P x).f i s) :=
  S.abGerm_good (Cx.familyAt P i) s

end Site

namespace CxSh
variable {S : Site} (A : CxSh S)

def toSection {X : Cx} (U : Sh S) (k : ∀ p, U p → (X ⟶ₖ A.stalk p))
    (h : ∀ i s, U.sheets.Map (A.sheets i) (fun p x => (k p x).f i s)) :
    X ⟶ₖ A.sectionCx U where
  f i := {
    toFun := fun s => A.mkSection _ (h i s)
    map_zero' := Sheets.Hom.ext (funext fun p => funext fun x => map_zero ((k p x).f i))
    map_add' := fun _ _ =>
      Sheets.Hom.ext (funext fun p => funext fun x => map_add ((k p x).f i) _ _) }
  comm g s := section_ext fun p x => (k p x).comm g s

end CxSh

namespace Site
variable (S : Site) (P : S.Objᵒᵖ ⥤ Cx)

def assocUnit : Cx.NatX P (S.assocCx P).presheaf where
  app U := (S.assocCx P).toSection (S.yon U.unop) (fun _ x => S.cxGerm P x)
    (fun i s => (S.cxGerm_good P i s).map)
  naturality g := Cx.Hom.ext fun i s =>
    CxSh.section_ext fun _ x => (S.cxGerm_map P g.unop x i s).symm

def germCxLift {p : S.pt} {Z : Cx} (k : ∀ U, S.ptOver U p → (P.obj (op U) ⟶ₖ Z))
    (h : ∀ ⦃U V⦄ (g : V ⟶ U) y i s,
      (k V y).f i ((P.map g.op).f i s) = (k U (S.map g p y)).f i s) :
    (S.assocCx P).stalk p ⟶ₖ Z where
  f i := S.termLift P i (fun U x => (k U x).f i) (fun _ _ g y s => h g y i s)
  comm e t := by
    obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj P _ t
    exact (k U x).comm e s

end Site

namespace Geom
variable {S : Site} {T : Site} (f : Geom S T)

abbrev overSh (U : T.Obj) : Sh S := ⟨_, f.over U⟩

def overHom {U V : T.Obj} (i : U ⟶ V) : (f.overSh U).Hom (f.overSh V) :=
  ⟨_, f.map i⟩

/-- Pushforward sections over each chart. -/
@[implicit_reducible]
def pushPre (B : CxSh S) : T.Objᵒᵖ ⥤ Cx where
  obj U := B.sectionCx (f.overSh U.unop)
  map g := B.res (f.overHom g.unop)
  map_id U := Cx.Hom.ext fun i s => CxSh.section_ext fun p x => by
    change (B.sectionEval (f.overSh U.unop) p (T.map (𝟙 _) _ x)).f i s = _
    rw [T.map_id]
    rfl
  map_comp {U _ _} g h := Cx.Hom.ext fun i s => CxSh.section_ext fun p x => by
    change (B.sectionEval (f.overSh U.unop) p (T.map (h.unop ≫ g.unop) _ x)).f i s = _
    rw [T.map_comp]
    rfl

end Geom

namespace Site
variable (S : Site) (P : S.Objᵒᵖ ⥤ Cx)
variable {R : Site} (f : Geom R S)

lemma pull_assocCx_map {Z : R.pt → Type*} {z : Sheets Z} (i : ℤ)
    {m : ∀ p, ((S.assocCx P).stalk (f p)).E i → Z p}
    (h : ∀ U (s : (P.obj (op U)).E i), (f.over U).Map z
      (fun p x => m p ((S.cxGerm P x).f i s))) :
    (f.pullSheets ((S.assocCx P).sheets i)).Map z m :=
  S.pull_assoc_map ((Cx.familyAt P i) ⋙ forget _) f h

/-- A presheaf map over charts induces an arrow from the associated sheaf. -/
@[implicit_reducible]
def liftArrow {B : CxSh R} (k : Cx.NatX P (f.pushPre B)) : (S.assocCx P).Arrow B where
  base := f
  app p := S.germCxLift P
    (fun U x => (B.sectionEval (f.overSh U) p x).comp (k.app (op U)))
    (by
      intro U V g y i s
      change (B.sectionEval (f.overSh V) p y).f i ((k.app _).f i ((P.map g.op).f i s)) = _
      rw [← k.naturality_apply]
      rfl)
  map i := by
    apply S.pull_assocCx_map P f i
    exact fun U s => B.map_sectionEval ((k.app (op U)).f i s)

def liftHom {B : CxSh S} (k : Cx.NatX P B.presheaf) : (S.assocCx P).Hom B where
  app := (S.liftArrow P (.id S) (B := B) k).app
  map i := by
    have h := (S.liftArrow P (.id S) (B := B) k).map i
    exact fun _ _ hs => h (by change ((Geom.id S).pullSheets _).Good _; rw [Geom.pull_id]; exact hs)

lemma from_assocCx_ext {B : CxSh S} {g h : (S.assocCx P).Hom B}
    (e : ∀ p U (x : S.ptOver U p) i s,
      (g.app p).f i ((S.cxGerm P x).f i s) = (h.app p).f i ((S.cxGerm P x).f i s)) : g = h :=
  CxSh.Hom.ext fun p => Cx.Hom.ext fun i t => by
    obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj P i t
    exact e p U x i s

end Site

namespace CxSh

variable {S : Site} {T : Site}

/-- Applying sections over charts to a morphism. -/
def Hom.presheaf {A : CxSh S} {B : CxSh S} (u : A.Hom B) :
    Cx.NatX A.presheaf B.presheaf where
  app _ := u.onSection _
  naturality _ := rfl

def Arrow.presheaf {A : CxSh T} {B : CxSh S} (u : A.Arrow B) :
    Cx.NatX A.presheaf (u.base.pushPre B) where
  app U := u.onSection (Sh.Piece.chart (u.base.over U.unop).id)
  naturality _ := rfl

end CxSh

namespace Site

variable (S : Site) (P : S.Objᵒᵖ ⥤ Cx)

lemma liftHom_ofHom {B : CxSh S} (u : (S.assocCx P).Hom B) :
    S.liftHom P (u.presheaf.comp (S.assocUnit P)) = u :=
  S.from_assocCx_ext P (fun _ _ _ _ _ => rfl)

end Site
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Linear
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HEquiv_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_inverse_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.inverse_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.HLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_cl _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.cycle _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.fLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_flip _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.flip_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.flip_flip _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.whisker_app _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_cl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_symm_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.bdry_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.reindexH_HEquiv _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.desc_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constant scalars in the sheaf formalism

AbSh.Scalar, CxSh.Scalar (analogous to Cx.Scalar): action of a ring on the
sheaf, in particular on all sections, induced by stalk actions.

As usual, provide Scalar instances only for canonical actions, and take
care with ℤ. Use `def` with implicit_reducible for noncanonical actions.
In particular if you do provide an instance over a ring of sections,
make sure its action on sections agrees definitionally with the pointwise
one in case both exist (see Sheets.HasSMul in the ModSh library).

This file also handles semilinearity and the induced Cx.Scalar actions on
sections, and Scalar for associated sheaves of complexes with ScalarF.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {R : Site} {S : Site} {T : Site}
variable {K : Type*} {L : Type*} {M : Type*}

namespace Sheets

variable {A : S.pt → Type*}

/-- A constant action respects sections. -/
class HasScalar (a : Sheets A) (K : Type*) [∀ p, SMul K (A p)] : Prop where
  map (r : K) : a.Map a (fun _ => (r • ·))

lemma map_scalar [∀ p, SMul K (A p)] (a : Sheets A) [h : a.HasScalar K] (r : K) :
    a.Map a (fun _ => (r • ·)) := h.map r

variable {a : Sheets A} {D : S.pt → Type*} {d : Sheets D}

section
variable [∀ p, SMul K (A p)] [a.HasScalar K]

instance (priority := low) instScalarSMulHom : SMul K (d.Hom a) where
  smul r f := ⟨r • f.app, (a.map_scalar r).comp f.map⟩

end

section
variable [∀ p, AddCommGroup (A p)] [a.Additive]

instance (priority := low) instScalarModuleHom [Semiring K] [∀ p, Module K (A p)] [a.HasScalar K] :
    Module K (d.Hom a) :=
  Function.Injective.module K { toFun := Hom.app, map_zero' := rfl, map_add' := fun _ _ => rfl }
    Hom.app_injective (fun _ _ => rfl)

instance instHasScalarNat : a.HasScalar ℕ where map n _ _ h := h.nsmul n

instance instHasScalarInt : a.HasScalar ℤ where map z _ _ h := h.zsmul z

end

instance instHasScalarConst (S : Site) (X : Type*) [SMul K X] : (const S X).HasScalar K where
  map _ := map_const S _

end Sheets

variable [Ring K] [Ring L] [Ring M]

namespace AbSh

class Scalar (A : AbSh S) (K : Type*) [Ring K] where
  [inst (p : S.pt) : Module K (A.stalk p)]
  map (r : K) : A.sheets.Map A.sheets (fun _ => (r • ·))

attribute [implicit_reducible] Scalar.inst
attribute [instance low] Scalar.inst

variable (A : AbSh S)

instance instHasScalarCarrierStalkSheets [h : A.Scalar K] : A.sheets.HasScalar K := ⟨h.map⟩

@[implicit_reducible] def scalarInt : A.Scalar ℤ where
  map z := A.sheets.map_scalar z

@[implicit_reducible] def compHom [A.Scalar L] (σ : K →+* L) : A.Scalar K where
  inst _ := Module.compHom _ σ
  map r := A.sheets.map_scalar (σ r)

instance instScalarConstOfModule (S : Site) (X : Type*) [AddCommGroup X] [Module K X] :
    (const S X).Scalar K where
  inst _ := (inferInstance : Module K X)
  map r := (Sheets.const S X).map_scalar r

instance instScalarPullAb (f : Geom R S) [A.Scalar K] : (f.pullAb A).Scalar K where
  inst p := (inferInstance : Module K (A.stalk (f p)))
  map r := f.pull_map (A.sheets.map_scalar r)

def Hom.Linear {A : AbSh S} {B : AbSh S} (u : A.Hom B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ (p : S.pt) (r : K) x, u.app p (r • x) = r • u.app p x

end AbSh

namespace CxSh

class Scalar (A : CxSh S) (K : Type*) [Ring K] where
  [scalar (p : S.pt) : (A.stalk p).Scalar K]
  map (i : ℤ) (r : K) : (A.sheets i).Map (A.sheets i) (fun _ => (r • ·))

attribute [implicit_reducible] Scalar.scalar
attribute [instance low] Scalar.scalar

section

variable (A : CxSh S)

@[implicit_reducible] def scalarInt : A.Scalar ℤ where
  scalar _ := Cx.scalarInt _
  map i z := (A.sheets i).map_scalar z

instance instHasScalarCarrierEStalkSheets [h : A.Scalar K] (i : ℤ) : (A.sheets i).HasScalar K := ⟨h.map i⟩

instance instScalarTermOfScalar [h : A.Scalar K] (i : ℤ) : (A.term i).Scalar K where
  inst p := (inferInstance : Module K ((A.stalk p).E i))
  map := h.map i

@[implicit_reducible] def compHom [A.Scalar L] (σ : K →+* L) : A.Scalar K where
  scalar _ := Cx.compHom _ σ
  map i r := (A.sheets i).map_scalar (σ r)

instance instScalarConstOfScalar (S : Site) (X : Cx) [X.Scalar K] : (const S X).Scalar K where
  scalar _ := (inferInstance : X.Scalar K)
  map i r := (Sheets.const S (X.E i)).map_scalar r

variable [A.Scalar K]

instance instScalarPullCx (f : Geom R S) : (f.pullCx A).Scalar K where
  scalar p := (inferInstance : (A.stalk (f p)).Scalar K)
  map i r := f.pull_map ((A.sheets i).map_scalar r)

instance instScalarSectionCx (U : Sh S) : (A.sectionCx U).Scalar K where
  inst i := (inferInstance : Module K (U.sheets.Hom (A.sheets i)))
  d_smul _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_smul ..)

@[simp] lemma eval_scalar (U : Sh S) (p x i) (r : K) (s) :
    (A.sectionEval U p x).f i (r • s) = r • (A.sectionEval U p x).f i s := rfl

end

namespace Arrow

variable {A : CxSh T} {B : CxSh S} {C : CxSh R}

def Semilinear (u : A.Arrow B) (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] : Prop :=
  ∀ p, (u.app p).Semilinear σ

def Linear (u : A.Arrow B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ p, (u.app p).Linear K

variable {u : A.Arrow B} {v : B.Arrow C}
variable {U : Sh T} {V : Sh S}

section
variable [A.Scalar K] [B.Scalar L] {σ : K →+* L}

lemma Semilinear.onSection (h : u.Semilinear σ) (k : Sh.Piece u.base U V) :
    (u.onSection k).Semilinear σ :=
  fun _ _ _ => section_ext fun p _ => h p _ _ _

end

section
variable [A.Scalar K] [B.Scalar K]

@[simp] lemma linear_id : (id A).Linear K := fun _ => Cx.Hom.linear_id

end

attribute [local instance] scalarInt

end Arrow

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

def Semilinear (u : A.Hom B) (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] : Prop :=
  ∀ p, (u.app p).Semilinear σ

def Linear (u : A.Hom B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ p, (u.app p).Linear K

variable {u w : A.Hom B} {v : B.Hom C}

section
variable [A.Scalar K] [B.Scalar L] {σ : K →+* L}

lemma Semilinear.arrow (h : u.Semilinear σ) : u.arrow.Semilinear σ := h

lemma Semilinear.onSection (h : u.Semilinear σ) (U : Sh S) :
    (u.onSection U).Semilinear σ :=
  h.arrow.onSection _

@[simp] lemma semilinear_zero : (0 : A.Hom B).Semilinear σ := fun _ => Cx.Hom.semilinear_zero

end

section
variable [A.Scalar K] [B.Scalar K]

lemma Linear.semi (h : u.Linear K) : u.Semilinear (RingHom.id K) := h

lemma Linear.onSection (h : u.Linear K) (U : Sh S) :
    (u.onSection U).Linear K := h.semi.onSection U

@[simp] lemma linear_id : (id A).Linear K := fun _ => Cx.Hom.linear_id

@[simp] lemma linear_zero : (0 : A.Hom B).Linear K := fun _ => Cx.Hom.linear_zero

end

attribute [local instance] scalarInt

end Hom

end CxSh


namespace Site

variable (S) (N : S.Objᵒᵖ ⥤ AddCommGrpCat)
variable [∀ U, Module K (N.obj U)]

section
variable (h : ∀ ⦃U V⦄ (i : U ⟶ V) (r : K) x,
  N.map i (r • x) = r • N.map i x)

@[implicit_reducible]
def abAct (p : S.pt) (r : K) : S.AbStalk N p → S.AbStalk N p :=
  S.germLift (N ⋙ forget _)
    (fun U x (s : N.obj (op U)) => S.germ₀ N x (r • s))
    (by
      intro U V i y s
      change S.abGerm N y (r • N.map i.op s) = _
      rw [← h, abGerm_map]
      rfl)

lemma abAct_germ {U : S.Obj} {p : S.pt} (x : S.ptOver U p) (r : K) (s) :
    S.abAct N h p r (S.abGerm N x s) = S.abGerm N x (r • s) := rfl

@[implicit_reducible]
def abModule (p : S.pt) : Module K (S.AbStalk N p) where
  smul := S.abAct N h p
  one_smul t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abAct N h p _ _ = _
    rw [abAct_germ, one_smul]
  mul_smul a b t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abGerm N x ((a*b) • s) = S.abGerm N x (a • b • s)
    rw [mul_smul]
  smul_zero r := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    change S.abAct N h p _ _ = _
    rw [← map_zero (S.abGerm N x), abAct_germ, smul_zero]
  smul_add r a b := by
    obtain ⟨U,x,s,t,rfl,rfl⟩ :
        ∃ (U : S.Obj) (x : S.ptOver U p) (s t : N.obj (op U)),
          S.abGerm N x s = a ∧ S.abGerm N x t = b :=
      S.germ_surj₂ (N ⋙ forget _) (N ⋙ forget _) a b
    rw [← map_add]
    change S.abGerm N x (r • (s+t)) = S.abGerm N x (r • s) + S.abGerm N x (r • t)
    rw [smul_add, map_add]
  add_smul a b t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abGerm N x ((a+b) • s) = S.abGerm N x (a • s) + S.abGerm N x (b • s)
    rw [add_smul, map_add]
  zero_smul t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abGerm N x ((0 : K) • s) = 0
    rw [zero_smul, map_zero]

@[implicit_reducible]
def assocAbScalar : (S.assocAb N).Scalar K where
  inst := S.abModule N h
  map r := S.assoc_map (N ⋙ forget _)
    (fun U (s : N.obj (op U)) => S.abGerm_good N (r • s))

end

variable (P : S.Objᵒᵖ ⥤ Cx) [Cx.ScalarF K P]

@[implicit_reducible]
def assocTermScalar (i : ℤ) : (S.assocTerm P i).Scalar K :=
  letI : ∀ U, Module K ((Cx.familyAt P i).obj U) :=
    fun U => (inferInstance : Module K ((P.obj U).E i))
  S.assocAbScalar (Cx.familyAt P i)
    (fun _ _ g => Cx.linear_map P g i)

end Site

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_notMem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sec_extend _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct image

For a geometric morphism `f`, `f.pushSheets a` on `f.Push a`.
Elements are represented by sections over inverse images of charts.
We give operations, adjunction, additivity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {p : S.pt} {U V : S.Obj}

lemma exists_sec (a : Sheets A) (x : A p) :
    ∃ (U : S.Obj) (y : S.ptOver U p) (s : a.Sec U), s p y = x := by
  obtain ⟨U,y,s,hs,e⟩ := a.exists_good x
  exact ⟨U,y,a.mkSec s hs,e⟩

lemma exists_sec_over (a : Sheets A) (x : S.ptOver U p) (t : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : a.Sec V, s p y = t := by
  obtain ⟨V,y,i,e,s,hs,e'⟩ := a.exists_good_over x t
  exact ⟨V,y,i,e,a.mkSec s hs,e'⟩

lemma local_res_eq (x : S.ptOver U p) (s t : a.Sec U) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ s.res i = t.res i := by
  obtain ⟨V,y,i,e,h⟩ := a.local_eq s.good t.good x h
  exact ⟨V,y,i,e,by ext; apply h⟩

section

variable {Z : Type*}
variable (g : ∀ U, S.ptOver U p → a.Sec U → Z)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
  g V y (s.res i) = g U (S.map i p y) s)
include h

lemma exists_secLift (v : A p) :
    ∃ z, ∀ U x (s : a.Sec U), s p x = v → z = g U x s := by
  obtain ⟨U,x,s,rfl⟩ := a.exists_sec v
  refine ⟨g U x s, fun V y t he => ?_⟩
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← h, ← h]
  obtain ⟨W',z',k,rfl,e⟩ := local_res_eq z (s.res i) (t.res j) he.symm
  rw [← h, ← h, e]

def secLift (v : A p) : Z := (exists_secLift g h v).choose

lemma secLift_app (x : S.ptOver U p) (s : a.Sec U) :
    secLift g h (s p x) = g U x s :=
  (exists_secLift g h _).choose_spec _ _ _ rfl

end

variable (g : ∀ U, a.Sec U → b.Sec U)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) s, g V (s.res i) = (g U s).res i)

/-- Natural transformations define maps. -/
def ofCharts : a.Hom b where
  app p := secLift (fun U x s => g U s p x)
    (fun _ _ i _ _ => by rw [h]; rfl)
  map _ s hs := (g _ (a.mkSec s hs)).good.congr fun _ x =>
    by symm; exact secLift_app _ _ x (a.mkSec s hs)

lemma ofCharts_app (x : S.ptOver U p) (s : a.Sec U) :
    ofCharts g h p (s p x) = g U s p x :=
  by simp [ofCharts, secLift_app]

lemma ofCharts_comp (s : a.Sec U) :
    (ofCharts g h).comp s = g U s := by ext; exact ofCharts_app g h _ _

end Sheets

namespace Geom

universe u v w

variable {S : Site.{u}} {T : Site.{v}} (f : Geom S T)
variable {A : S.pt → Type w} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}

def pushSetsPre (a : Sheets A) : T.Objᵒᵖ ⥤ Type (max u w) where
  obj U := (f.over U.unop).Hom a
  map i := ↾(fun s => s.comp (f.overHom i.unop))
  map_id U := by
    ext s p x
    exact congrArg (s p) (T.map_id ..)
  map_comp i j := by
    ext s p x
    exact congrArg (s p) (T.map_comp ..)

def Push (a : Sheets A) (q : T.pt) : Type (max u v w) :=
  T.Stalk (f.pushSetsPre a) q

def pushSheets (a : Sheets A) : Sheets (f.Push a) :=
  T.assocSheets (f.pushSetsPre a)

@[implicit_reducible]
def pushSh (A : Sh S) : Sh T :=
  ⟨_, f.pushSheets A.sheets⟩

variable {U V : T.Obj} {p : S.pt} {q : T.pt}

def pushGerm (x : T.ptOver U q) (s : (f.over U).Hom a) : f.Push a q :=
  T.germ (f.pushSetsPre a) x s

lemma pushGerm_res (i : V ⟶ U) (y : T.ptOver V q) (s : (f.over U).Hom a) :
    f.pushGerm y (s.comp (f.overHom i)) = f.pushGerm (T.map i q y) s :=
  T.germ_map (f.pushSetsPre a) i y s

lemma pushGerm_surj (z : f.Push a q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a), f.pushGerm x s = z :=
  T.germ_surj (f.pushSetsPre a) z

lemma pushGerm_surj₂ (z : f.Push a q) (z' : f.Push b q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b),
      f.pushGerm x s = z ∧ f.pushGerm x t = z' :=
  T.germ_surj₂ (f.pushSetsPre a) (f.pushSetsPre b) z z'

lemma pushGerm_surj₃ (z : f.Push a q) (z' : f.Push b q) (z'' : f.Push c q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b)
      (u : (f.over U).Hom c),
      f.pushGerm x s = z ∧ f.pushGerm x t = z' ∧ f.pushGerm x u = z'' :=
  T.germ_surj₃ (f.pushSetsPre a) (f.pushSetsPre b) (f.pushSetsPre c) z z' z''

lemma pushGerm_good (s : (f.over U).Hom a) :
    (f.pushSheets a).Good (fun _ x => f.pushGerm x s) :=
  T.germ_good (f.pushSetsPre a) s

def pushSec (s : (f.over U).Hom a) : (f.pushSheets a).Sec U :=
  Sheets.mkSec _ _ (f.pushGerm_good s)

@[simp] lemma pushSec_app (s : (f.over U).Hom a) (x : T.ptOver U q) :
    f.pushSec s q x = f.pushGerm x s := rfl

def pushLift {Z : Type*} (g : ∀ U, T.ptOver U q → (f.over U).Hom a → Z)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s, g V y (s.comp (f.overHom i)) = g U (T.map i q y) s) :
    f.Push a q → Z :=
  T.germLift (f.pushSetsPre a) g h

def counit (a : Sheets A) : (f.pullSheets (f.pushSheets a)).Hom a where
  app p := f.pushLift (fun _ x s => s p x) (by intros; rfl)
  map := T.pull_assoc_map (f.pushSetsPre a) f (fun U (s : (f.over U).Hom a) => s.map)

variable {D : T.pt → Type*} {d : Sheets D}

def transpose (s : (f.pullSheets d).Hom a) : d.Hom (f.pushSheets a) :=
  Sheets.ofCharts (fun _ t => f.pushSec (s.comp (f.pullSec t)))
    (fun _ _ i t => by
      ext; exact f.pushGerm_res i _ (s.comp (f.pullSec t)))

lemma transpose_app (s : (f.pullSheets d).Hom a) (x : T.ptOver U q) (t : d.Sec U) :
    f.transpose s q (t q x) = f.pushGerm x (s.comp (f.pullSec t)) := by
  rw [transpose, Sheets.ofCharts_app]
  rfl

lemma counit_transpose (s : (f.pullSheets d).Hom a) (p : S.pt) (x : D (f p)) :
    f.counit a p (f.transpose s (f p) x) = s p x := by
  obtain ⟨U,x,t,rfl⟩ := d.exists_sec x
  rw [transpose_app]
  rfl

lemma transpose_counit (a : Sheets A) :
    f.transpose (f.counit a) = (f.pushSheets a).id := by
  ext q x
  obtain ⟨U,x,s,rfl⟩ := f.pushGerm_surj x
  exact f.transpose_app _ x (f.pushSec s)

def fromPushSec (s : (f.pushSheets a).Sec U) : (f.over U).Hom a :=
  (f.counit a).comp (f.pullSec s)

@[simp] lemma fromPushSec_pushSec (s : (f.over U).Hom a) :
    f.fromPushSec (f.pushSec s) = s := rfl

lemma pushGerm_fromPushSec (x : T.ptOver U q) (s : (f.pushSheets a).Sec U) :
    f.pushGerm x (f.fromPushSec s) = s q x := by
  have h := f.transpose_app (f.counit a) x s
  rw [transpose_counit] at h
  exact h.symm

@[simp] lemma pushSec_fromPushSec (s : (f.pushSheets a).Sec U) :
    f.pushSec (f.fromPushSec s) = s := by
  ext; exact f.pushGerm_fromPushSec ..

def adj (d : Sheets D) (a : Sheets A) :
    (f.pullSheets d).Hom a ≃ d.Hom (f.pushSheets a) where
  toFun := f.transpose
  invFun s := (f.counit a).comp (f.pullHom s)
  left_inv _ := by ext; exact f.counit_transpose ..
  right_inv s := by
    ext q x
    obtain ⟨U,x,t,rfl⟩ := d.exists_sec x
    rw [transpose_app]
    exact f.pushGerm_fromPushSec x (s.comp t)

lemma push_ext {u v : d.Hom (f.pushSheets a)}
    (h : ∀ p x, f.counit a p (u (f p) x) = f.counit a p (v (f p) x)) : u = v :=
  (f.adj d a).symm.injective (Sheets.Hom.ext (funext fun p => funext (h p)))

lemma transpose_unique (s : (f.pullSheets d).Hom a) (t : d.Hom (f.pushSheets a))
    (h : ∀ p x, f.counit a p (t (f p) x) = s p x) :
    f.transpose s = t :=
  f.push_ext (by simp [h, counit_transpose])

def pushHom (u : a.Hom b) : (f.pushSheets a).Hom (f.pushSheets b) where
  app _ := f.pushLift (fun _ x s => f.pushGerm x (u.comp s))
    (fun _ _ i _ s => f.pushGerm_res i _ (u.comp s))
  map := T.assoc_map (f.pushSetsPre a) (fun _ s => f.pushGerm_good (u.comp s))

def pushGlobal {s : ∀ p, A p} (h : a.Global s) : (f.pushSheets a).Sections :=
  f.transpose ⟨fun p _ => s p, fun _ _ _ => h _⟩

lemma pushGlobal_app {s : ∀ p, A p} (h : a.Global s) (x : T.ptOver U q) :
    f.pushGlobal h q () =
      f.pushGerm x ⟨fun p _ => s p, fun _ _ _ => h _⟩ :=
  f.transpose_app _ x ((Sheets.const T Unit).mkSec _ (Sheets.global_const T () U))

end Geom

namespace Sheets

def Map₂.post {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {m : ∀ p, A p → B p → C p} (h : a.Map₂ b c m)
    {D : S.pt → Type*} {d : Sheets D}
    (s : d.Hom a) (t : d.Hom b) : d.Hom c :=
  ⟨fun p x => m p (s p x) (t p x), fun _ _ hu => h (s.map hu) (t.map hu)⟩

end Sheets

namespace Geom

variable (f : Geom S T)
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {p : S.pt} {q : T.pt}

section

variable {m : ∀ p, A p → B p → C p} (h : a.Map₂ b c m)

def pushOp₂ (q : T.pt) : f.Push a q → f.Push b q → f.Push c q :=
  T.germLift₂ (f.pushSetsPre a) (f.pushSetsPre b)
    (fun _ x s t => f.pushGerm x (h.post s t))
    (fun _ _ i y s t => f.pushGerm_res i y (h.post s t))

lemma pushOp₂_germ (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b) :
    f.pushOp₂ h q (f.pushGerm x s) (f.pushGerm x t) = f.pushGerm x (h.post s t) := by
  erw [pushOp₂, pushGerm, pushGerm, Site.germLift₂_germ]

lemma map_pushOp₂ : (f.pushSheets a).Map₂ (f.pushSheets b) (f.pushSheets c) (f.pushOp₂ h) :=
  T.assoc_map₂ (f.pushSetsPre a) (f.pushSetsPre b)
    (fun _ s t => (f.pushGerm_good (h.post s t)).congr (fun _ x => (f.pushOp₂_germ h x s t).symm))

lemma counit_pushOp₂ (x : f.Push a (f p)) (y : f.Push b (f p)) :
    f.counit c p (f.pushOp₂ h (f p) x y) = m p (f.counit a p x) (f.counit b p y) := by
  obtain ⟨U,x,s,t,rfl,rfl⟩ := f.pushGerm_surj₂ x y
  rw [pushOp₂_germ]
  rfl

end

section

variable [∀ p, AddCommGroup (A p)]

@[implicit_reducible]
def pushAbPre (a : Sheets A) [a.Additive] : T.Objᵒᵖ ⥤ AddCommGrpCat where
  obj U := AddCommGrpCat.of ((f.over U.unop).Hom a)
  map i := AddCommGrpCat.ofHom {
    toFun := fun s => s.comp (f.overHom i.unop)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_id U := by
    ext s p x
    exact congrArg (s p) (T.map_id ..)
  map_comp i j := by
    ext s p x
    exact congrArg (s p) (T.map_comp ..)

variable [ha : a.Additive]

instance instAddCommGroupPush : AddCommGroup (f.Push a q) :=
  let x := (T.inhabited q).choose_spec.some
  { (inferInstance : AddCommGroup (T.AbStalk (f.pushAbPre a) q)) with
    zero := f.pushGerm x 0
    add := f.pushOp₂ (a := a) (b := a) (c := a) ha.add q
    neg := f.pushHom (a := a) (b := a) ⟨_, ha.neg⟩ q
    sub := fun y z =>
      f.pushOp₂ (a := a) (b := a) (c := a) ha.add q y
        (f.pushHom (a := a) (b := a) ⟨_, ha.neg⟩ q z)
    nsmul := fun n => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar n⟩ q
    zsmul := fun z => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar z⟩ q }

instance instAdditivePushPushSheets : (f.pushSheets a).Additive :=
  (T.assocAb (f.pushAbPre a)).additive

def pushGermAdd (x : T.ptOver U q) : (f.over U).Hom a →+ f.Push a q :=
  T.abGerm (f.pushAbPre a) x

@[simp] lemma pushGermAdd_apply (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushGermAdd x s = f.pushGerm x s := rfl

@[simp] lemma pushGerm_zero (x : T.ptOver U q) :
    f.pushGerm (a := a) x 0 = 0 := map_zero (f.pushGermAdd x)

@[simp] lemma pushGerm_add (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x (s+t) = f.pushGerm x s + f.pushGerm x t :=
  map_add (f.pushGermAdd x) s t

@[simp] lemma pushGerm_neg (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushGerm x (-s) = -f.pushGerm x s := rfl

@[simp] lemma pushGerm_sub (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x (s-t) = f.pushGerm x s - f.pushGerm x t :=
  map_sub (f.pushGermAdd x) s t

@[simp] lemma counit_zero (p : S.pt) : f.counit a p 0 = 0 := by
  obtain ⟨U,⟨x⟩⟩ := T.inhabited (f p)
  rw [← f.pushGerm_zero x]
  rfl

@[simp] lemma counit_add (x y : f.Push a (f p)) :
    f.counit a p (x+y) = f.counit a p x + f.counit a p y := by
  obtain ⟨U,z,s,t,rfl,rfl⟩ := f.pushGerm_surj₂ x y
  rw [← pushGerm_add]
  rfl

def counitAdd (p : S.pt) : f.Push a (f p) →+ A p :=
  ⟨⟨f.counit a p, f.counit_zero p⟩, f.counit_add⟩

@[simp] lemma counitAdd_apply (x : f.Push a (f p)) :
    f.counitAdd p x = f.counit a p x := rfl

variable {D : T.pt → Type*} {d : Sheets D}

@[simp] lemma transpose_zero : f.transpose (0 : (f.pullSheets d).Hom a) = 0 :=
  f.transpose_unique _ _ (fun p _ => f.counit_zero p)

@[simp] lemma transpose_add (s t : (f.pullSheets d).Hom a) :
    f.transpose (s+t) = f.transpose s + f.transpose t :=
  f.transpose_unique _ _ (by simp [counit_transpose])

def adjAdd (d : Sheets D) (a : Sheets A) [a.Additive] :
    (f.pullSheets d).Hom a ≃+ d.Hom (f.pushSheets a) where
  toEquiv := f.adj d a
  map_add' := f.transpose_add

variable {K : Type*} [Ring K] [∀ p, Module K (A p)] [a.HasScalar K]

instance (priority := low) instModulePush : Module K (f.Push a q) :=
  letI : ∀ U, Module K ((f.pushAbPre a).obj U) :=
    fun U => (inferInstance : Module K ((f.over U.unop).Hom a))
  { T.abModule (f.pushAbPre a) (fun _ _ _ _ _ => rfl) q with
    smul := fun r => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar r⟩ q }

@[simp] lemma pushGerm_scalar (x : T.ptOver U q) (r : K) (s : (f.over U).Hom a) :
    f.pushGerm x (r • s) = r • f.pushGerm x s := rfl

@[simp] lemma counit_scalar (x : f.Push a (f p)) (r : K) :
    f.counit a p (r • x) = r • f.counit a p x := by
  obtain ⟨U,z,s,rfl⟩ := f.pushGerm_surj x
  rfl

end

@[implicit_reducible]
def pushAb (A : AbSh S) : AbSh T where
  stalk q := AddCommGrpCat.of (f.Push A.sheets q)
  sheets := f.pushSheets A.sheets
  additive := inferInstance

section

variable {A : AbSh S} {B : AbSh S}

def pushAbHom (u : A.Hom B) : (f.pushAb A).Hom (f.pushAb B) where
  app q := T.abGermLift (f.pushAbPre A.sheets)
    (fun _ x =>
      (f.pushGermAdd x).comp {
        toFun := fun s => (⟨_,u.map⟩ : A.sheets.Hom B.sheets).comp s
        map_zero' := by ext; exact map_zero (u.app _)
        map_add' := by intros; ext; exact map_add (u.app _) _ _ })
    (fun _ _ i y s => f.pushGerm_res i y ((⟨_,u.map⟩ : A.sheets.Hom B.sheets).comp s))
  map := (f.pushHom (a := A.sheets) (b := B.sheets) ⟨_,u.map⟩).map

end

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_IsPush
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Detecting pushforwards

A map `u : f⁻¹B → A` exhibits `B` as `f_* A` iff its transpose is
bijective on stalks. Tests on chart sections, universal property, and
composition for this condition (`Geom.IsPush`). This file doesn't require
any additive structure; later used also for modules.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {Z : Site}

namespace Sheets.Hom

variable {A : X.pt → Type*} {B : X.pt → Type*} {D : X.pt → Type*}
  {a : Sheets A} {b : Sheets B} (g : a.Hom b)

lemma postcomp_injective (h : ∀ p, Injective (g p)) (d : Sheets D) :
    Injective (fun u : d.Hom a ↦ g.comp u) :=
  fun _ _ e ↦ Hom.ext <| funext fun p ↦ funext fun x ↦
    h p (congrArg (fun u : d.Hom b ↦ u p x) e)

lemma postcomp_bijective (h : ∀ p, Bijective (g p)) (d : Sheets D) :
    Bijective (fun u : d.Hom a ↦ g.comp u) := by
  have hi := fun p ↦ (h p).injective
  refine ⟨g.postcomp_injective hi d, fun u ↦ ?_⟩
  choose w hw using fun p x ↦ (h p).surjective (u p x)
  exact ⟨⟨w, fun _ _ hs ↦ g.map.reflect hi ((u.map hs).congr fun p x ↦
    (hw p _).symm)⟩, Hom.ext (funext fun p ↦ funext (hw p))⟩

end Sheets.Hom

namespace Geom

variable (f : Geom X Y)
  {A : X.pt → Type*} {B : Y.pt → Type*} {C : Z.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
  {D : Y.pt → Type*} {d : Sheets D}

/-- The morphism `u : f⁻¹ B → A` exhibits `B` as `f_* A`. -/
def IsPush (u : (f.pullSheets b).Hom a) : Prop :=
  ∀ q, Bijective (f.transpose u q)

lemma isPush_counit (a : Sheets A) : f.IsPush (f.counit a) := by
  intro q
  rw [transpose_counit]
  exact bijective_id

variable {f} {u : (f.pullSheets b).Hom a}

lemma IsPush.bijective (hu : f.IsPush u) (d : Sheets D) :
    Bijective (fun v : d.Hom b ↦ u.comp (f.pullHom v)) := by
  have he : (fun v : d.Hom b ↦ u.comp (f.pullHom v)) =
      (f.adj d a).symm ∘ (f.transpose u).comp := by
    funext v
    ext p x
    exact (f.counit_transpose u p (v _ x)).symm
  rw [he]
  exact (f.adj d a).symm.bijective.comp ((f.transpose u).postcomp_bijective hu d)

lemma IsPush.ext (hu : f.IsPush u) {v w : d.Hom b}
    (h : ∀ p x, u p (v (f p) x) = u p (w (f p) x)) : v = w :=
  (hu.bijective d).injective (Sheets.Hom.ext <| funext fun p ↦ funext (h p))

/-- Lift a morphism through an arbitrary model of the pushforward. -/
def IsPush.lift (hu : f.IsPush u) (w : (f.pullSheets d).Hom a) : d.Hom b :=
  ((hu.bijective d).surjective w).choose

lemma IsPush.lift_apply (hu : f.IsPush u) (w : (f.pullSheets d).Hom a)
    (p : X.pt) (x : D (f p)) :
    u p (hu.lift w (f p) x) = w p x :=
  congrArg (fun z : (f.pullSheets d).Hom a ↦ z p x)
    ((hu.bijective d).surjective w).choose_spec

lemma IsPush.ext₂ (hu : f.IsPush u)
    {E : Y.pt → Type*} {e : Sheets E} {v w : ∀ q, D q → E q → B q}
    (hv : d.Map₂ e b v) (hw : d.Map₂ e b w)
    (h : ∀ p x y, u p (v (f p) x y) = u p (w (f p) x y))
    (q : Y.pt) (x : D q) (y : E q) : v q x y = w q x y := by
  obtain ⟨U, z, s, rfl⟩ := d.exists_sec x
  obtain ⟨V, z, i, rfl, t, rfl⟩ := e.exists_sec_over z y
  have he : hv.post (s.res i) t = hw.post (s.res i) t := hu.ext (fun _ _ ↦ h _ _ _)
  exact congrArg (fun r : b.Sec V ↦ r q z) he

lemma IsPush.ext₀ (hu : f.IsPush u) {v w : ∀ q, B q}
    (hv : b.Global v) (hw : b.Global w)
    (h : ∀ p, u p (v (f p)) = u p (w (f p))) (q : Y.pt) : v q = w q := by
  have he : b.mkGlobal v hv = b.mkGlobal w hw := hu.ext (fun _ _ ↦ h _)
  exact congrArg (fun r : b.Sections ↦ r q ()) he


end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Pull
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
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

open Function Site

universe u v w

namespace RingSh.Map

variable {X : Site} {Y : Site}
  {R : RingSh X} {S : RingSh Y}
  {f : Geom X Y}

namespace Pull

variable (φ : Map f S R) (N : ModSh S) (m : ∀ p, BCModel (φ p) (N (f p)))

/-- Would-be coaction on the images of N. -/
def onGenerators (p : X.pt) :
    N (f p) →ₛₗ[(R.coact p).comp (φ p)] G (fun q ↦ (m q).carrier) p where
  toFun x := f.gOverLinear (fun q ↦ (m q).unitMap) (N.coact (f p) x)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' r x := by
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, RingHom.comp_apply,
      φ.coact]
    rfl

def delta (p : X.pt) : (m p).carrier →ₛₗ[R.coact p] G (fun q ↦ (m q).carrier) p :=
  (m p).isBC.liftₛₗ _ (onGenerators φ N m p)

lemma delta_unitMap (p : X.pt) (x : N (f p)) :
    delta φ N m p ((m p).unitMap x) =
      G.map (fun q ↦ (m q).unitMap) ((f.pullSheets N.sheets).coact p x) := by
  rw [delta, IsBC.liftₛₗ_apply, Geom.coact_pull]
  rfl

lemma coaction : G.IsCoaction (fun p ↦ delta φ N m p) :=
  ModSh.isCoaction_of_map_span _ (f.pullSheets N.sheets) _
    (delta_unitMap φ N m) (fun p ↦ (m p).isBC.span_range)

abbrev moduleSheaf : ModSh R :=
  ModSh.ofCoact _ (coaction φ N m)

def unitMap : ModSh.Map φ N (moduleSheaf φ N m) where
  stalk p := (m p).unitMap
  good := (Sheets.map_iff_coact ..).mpr (by
    intro p x
    rw [← ModSh.coact_apply]
    unfold moduleSheaf
    rw [ModSh.coact_ofCoact]
    exact delta_unitMap φ N m p x)

lemma isBC_unitMap : (unitMap φ N m).IsBC :=
  fun p ↦ (m p).isBC

end Pull

variable (φ : Map f S R)

/-- Pullback module. -/
def pullMod (N : ModSh S) : ModSh R :=
  Pull.moduleSheaf φ N fun _ ↦ BCModel.tensor _ _

def unitMod (N : ModSh S) : ModSh.Map φ N (φ.pullMod N) :=
  Pull.unitMap φ N fun _ ↦ BCModel.tensor _ _

lemma isBC_unitMod (N : ModSh S) : (φ.unitMod N).IsBC :=
  Pull.isBC_unitMap φ N fun _ ↦ BCModel.tensor _ _

variable {N : ModSh S} {N' : ModSh S}

def pullHom (u : N.Hom N') : (φ.pullMod N).Hom (φ.pullMod N') :=
  (φ.isBC_unitMod N).baseChange (φ.unitMod N') u

lemma pullHom_id (N : ModSh S) :
    φ.pullHom (ModSh.Hom.id N) = ModSh.Hom.id _ :=
  (φ.isBC_unitMod N).baseChange_id

lemma pullHom_comp {N'' : ModSh S} (v : N'.Hom N'') (u : N.Hom N') :
    φ.pullHom (v.comp u) = (φ.pullHom v).comp (φ.pullHom u) :=
  (φ.isBC_unitMod N).baseChange_comp (φ.isBC_unitMod N') _ v u

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_global _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_global _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct images of rings and modules

The direct image functor lifts to rings and modules. Rather than
working with a chosen model of direct image, it's often helpful to use
`ModSh.Map.IsPush` or `RingSh.Map.IsPush`, i.e. that the underlying sheaf
map exhibits the direct image. These have the expected universal property;
in particular, this gives the adjunction between pullback and pushforward
of modules along a morphism of ringed sites (pullback treated separately).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {Z : Site}
  {f : Geom X Y} {g : Geom Y Z}
  {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

namespace RingSh.Map

def IsPush (φ : Map f S R) : Prop :=
  f.IsPush φ.toSheets

variable {φ : Map f S R}

lemma IsPush.toSheets (h : φ.IsPush) : f.IsPush φ.toSheets := h

variable {S' : RingSh Y}

def IsPush.lift (h : φ.IsPush) (χ : Map f S' R) : S'.Hom S :=
  let u := h.toSheets.lift χ.toSheets
  have hu : ∀ p x, φ p (u (f p) x) = χ p x := h.toSheets.lift_apply _
  { stalk q :=
      { toFun := u q
        map_zero' := h.toSheets.ext₀ (u.map.global S'.sheets.global_zero)
          S.sheets.global_zero (fun p ↦ by
            change φ p (u (f p) 0) = φ p 0
            rw [hu, map_zero, map_zero]) q
        map_one' := h.toSheets.ext₀ (u.map.global S'.sheets.global_one)
          S.sheets.global_one (fun p ↦ by
            change φ p (u (f p) 1) = φ p 1
            rw [hu, map_one, map_one]) q
        map_add' := h.toSheets.ext₂ (d := S'.sheets) (e := S'.sheets)
          (v := fun q x y ↦ u q (x + y)) (w := fun q x y ↦ u q x + u q y)
          (fun _ _ _ hx hy ↦ u.map (hx.add hy))
          (fun _ _ _ hx hy ↦ (u.map hx).add (u.map hy)) (fun p x y ↦ by
            change φ p (u (f p) (x + y)) = φ p (u (f p) x + u (f p) y)
            rw [hu, map_add, map_add, hu, hu]) q
        map_mul' := h.toSheets.ext₂ (d := S'.sheets) (e := S'.sheets)
          (v := fun q x y ↦ u q (x * y)) (w := fun q x y ↦ u q x * u q y)
          (fun _ _ _ hx hy ↦ u.map (hx.mul hy))
          (fun _ _ _ hx hy ↦ (u.map hx).mul (u.map hy)) (fun p x y ↦ by
            change φ p (u (f p) (x * y)) = φ p (u (f p) x * u (f p) y)
            rw [hu, map_mul, map_mul, hu, hu]) q }
    good := u.map }

lemma IsPush.lift_apply (h : φ.IsPush) (χ : Map f S' R) (p : X.pt) (x : S' (f p)) :
    φ p (h.lift χ (f p) x) = χ p x :=
  h.toSheets.lift_apply _ _ _

end RingSh.Map

variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}

namespace ModSh.Map

/-- `u` exhibits `N` as the direct image of `M`. -/
def IsPush (u : Map φ N M) : Prop :=
  f.IsPush u.toSheets

variable {u : Map φ N M}

lemma IsPush.toSheets (h : u.IsPush) : f.IsPush u.toSheets := h

lemma IsPush.ext_hom (h : u.IsPush) {N' : ModSh S} {v v' : N'.Hom N}
    (he : ∀ p x, u p (v (f p) x) = u p (v' (f p) x)) : v = v' := by
  have : v.toSheets = v'.toSheets := h.toSheets.ext he
  ext p x
  exact congrArg (fun z : N'.sheets.Hom N.sheets ↦ z p x) this

section

variable {S' : RingSh Y} {χ : RingSh.Map f S' R} {N' : ModSh S'}
  (h : u.IsPush) (v : Map χ N' M)

lemma IsPush.lift_add (q : Y.pt) :
    let w := h.toSheets.lift v.toSheets
    ∀ x y, w q (x + y) = w q x + w q y := by
  intro w
  have hw : ∀ p x, u p (w (f p) x) = v p x := h.toSheets.lift_apply _
  exact h.toSheets.ext₂ (d := N'.sheets) (e := N'.sheets)
    (v := fun q x y ↦ w q (x + y)) (w := fun q x y ↦ w q x + w q y)
    (fun _ _ _ hx hy ↦ w.map (hx.add hy))
    (fun _ _ _ hx hy ↦ (w.map hx).add (w.map hy)) (fun p x y ↦ by
      change u p (w (f p) (x + y)) = u p (w (f p) x + w (f p) y)
      rw [hw, map_add, map_add, hw, hw]) q

lemma IsPush.lift_smul (τ : S'.Hom S) (he : ∀ p r, χ p r = φ p (τ (f p) r))
    (q : Y.pt) :
    let w := h.toSheets.lift v.toSheets
    ∀ r x, w q (r • x) = τ q r • w q x := by
  intro w
  have hw : ∀ p x, u p (w (f p) x) = v p x := h.toSheets.lift_apply _
  exact h.toSheets.ext₂ (d := S'.sheets) (e := N'.sheets)
    (v := fun q r x ↦ w q (r • x)) (w := fun q r x ↦ τ q r • w q x)
    (fun _ _ _ hr hx ↦ w.map (hr.smul hx))
    (fun _ _ _ hr hx ↦ N.good_smul (τ.good hr) (w.map hx)) (fun p r x ↦ by
      change u p (w (f p) (r • x)) = u p (τ (f p) r • w (f p) x)
      rw [hw, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, hw, he]) q

end

variable {N' : ModSh S}

/-- Universal property. -/
def IsPush.lift (h : u.IsPush) (w : Map φ N' M) : N'.Hom N where
  stalk q := {
    toFun := h.toSheets.lift w.toSheets q
    map_add' := h.lift_add w q
    map_smul' := h.lift_smul w (RingSh.Hom.id S) (fun _ _ ↦ rfl) q }
  good := (h.toSheets.lift w.toSheets).map

lemma IsPush.lift_apply (h : u.IsPush) (w : Map φ N' M) (p : X.pt) (x : N' (f p)) :
    u p (h.lift w (f p) x) = w p x :=
  h.toSheets.lift_apply _ _ _

end ModSh.Map

/-! ## Construction -/

namespace Geom

variable (f)
  {V : Y.Obj} {q : Y.pt}

namespace PushStructure

lemma mul (R : RingSh X) :
    R.sheets.Map₂ R.sheets R.sheets (fun _ ↦ (· * ·)) :=
  fun _ _ _ ↦ R.good_mul

local instance instMulPushStalkSheets : Mul (f.Push R.sheets q) :=
  ⟨f.pushOp₂ (mul R) q⟩

local instance instOnePushStalkSheets : One (f.Push R.sheets q) :=
  ⟨f.pushGlobal R.sheets.global_one q ()⟩

lemma pushGerm_mul (x : Y.ptOver V q) (s t : R.Over (f.over V)) :
    f.pushGerm x (s * t) = f.pushGerm x s * f.pushGerm x t :=
  (f.pushOp₂_germ (mul R) x s t).symm

lemma pushGerm_one (R : RingSh X) (x : Y.ptOver V q) :
    f.pushGerm (a := R.sheets) x 1 = 1 :=
  (f.pushGlobal_app R.sheets.global_one x).symm

local instance pushCommRing : CommRing (f.Push R.sheets q) where
  __ := (inferInstance : AddCommGroup (f.Push R.sheets q))

  mul_assoc a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, mul_assoc]
  mul_comm a b := by
    obtain ⟨_, _, _, _, rfl, rfl⟩ := f.pushGerm_surj₂ a b
    rw [← pushGerm_mul, ← pushGerm_mul, mul_comm]
  one_mul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_mul, one_mul]
  mul_one a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_mul, mul_one]
  zero_mul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_mul, zero_mul]
  mul_zero a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_mul, mul_zero]
  left_distrib a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, ← pushGerm_add, mul_add]
  right_distrib a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, ← pushGerm_add, add_mul]

lemma smul (M : ModSh R) :
    R.sheets.Map₂ M.sheets M.sheets (fun _ ↦ (· • ·)) :=
  fun _ _ _ ↦ M.good_smul

local instance instSMulPushStalkSheetsStalkSheets : SMul (f.Push R.sheets q) (f.Push M.sheets q) :=
  ⟨f.pushOp₂ (smul M) q⟩

lemma pushGerm_smul (x : Y.ptOver V q) (s : R.Over (f.over V))
    (t : M.Over (f.over V)) :
    f.pushGerm x (s • t) = f.pushGerm x s • f.pushGerm x t :=
  (f.pushOp₂_germ (smul M) x s t).symm

local instance pushModule : Module (f.Push R.sheets q) (f.Push M.sheets q) where
  mul_smul a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_mul, mul_smul]
  one_smul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_smul, one_smul]
  smul_add a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_add, smul_add]
  add_smul a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_add, add_smul]
  smul_zero a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_smul, smul_zero]
  zero_smul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_smul, zero_smul, pushGerm_zero]

end PushStructure

open PushStructure

/-- Direct image as ring. -/
def pushRing (R : RingSh X) : RingSh Y where
  stalk := f.Push R.sheets
  instCommRing _ := pushCommRing f
  sheets := f.pushSheets R.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := (f.pushGlobal R.sheets.global_one).isGlobal _
  good_mul := fun h ↦ f.map_pushOp₂ (mul R) h

/-- Direct image as module over `f.pushRing R`. -/
def pushMod (M : ModSh R) : ModSh (f.pushRing R) where
  stalk := f.Push M.sheets
  instModule _ := pushModule f
  sheets := f.pushSheets M.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h ↦ f.map_pushOp₂ (smul M) h

def counitRing (R : RingSh X) : RingSh.Map f (f.pushRing R) R where
  stalk p := {
    toFun := f.counit R.sheets p
    map_zero' := f.counit_zero p
    map_add' := f.counit_add
    map_one' := by
      obtain ⟨V, ⟨x⟩⟩ := Y.inhabited (f p)
      exact congrArg (f.counit R.sheets p) (pushGerm_one f R x).symm
    map_mul' := f.counit_pushOp₂ (mul R) }
  good := (f.counit _).map

lemma isPush_counitRing (R : RingSh X) : (f.counitRing R).IsPush :=
  f.isPush_counit _

def counitMod (M : ModSh R) : ModSh.Map (f.counitRing R) (f.pushMod M) M where
  stalk p := {
    toFun := f.counit M.sheets p
    map_add' := f.counit_add
    map_smul' := f.counit_pushOp₂ (smul M) }
  good := (f.counit _).map

end Geom

namespace RingSh.Map

variable (φ)

/-- Adjunct ring map. -/
def transpose : S.Hom (f.pushRing R) :=
  (f.isPush_counitRing R).lift φ

lemma counitRing_transpose (p : X.pt) (x : S (f p)) :
    f.counitRing R p (φ.transpose (f p) x) = φ p x :=
  (f.isPush_counitRing R).lift_apply φ p x

/-- Direct image of a module. -/
def pushMod (M : ModSh R) : ModSh S :=
  φ.transpose.restrictMod (f.pushMod M)

def counitMod (M : ModSh R) : ModSh.Map φ (φ.pushMod M) M where
  stalk p := {
    toFun := f.counitMod M p
    map_add' := map_add (f.counitMod M p)
    map_smul' := fun r z ↦ by
      let z' : f.pushMod M (f p) := z
      change f.counitMod M p (φ.transpose (f p) r • z') = φ p r • f.counitMod M p z'
      rw [LinearMap.map_smulₛₗ, counitRing_transpose] }
  good := (f.counitMod M).good

lemma isPush_counitMod (M : ModSh R) : (φ.counitMod M).IsPush :=
  f.isPush_counit _

def pushHom {M' : ModSh R} (v : M.Hom M') :
    (φ.pushMod M).Hom (φ.pushMod M') :=
  (φ.isPush_counitMod M').lift ((φ.counitMod M).postcomp v)

lemma counitMod_pushHom {M' : ModSh R} (v : M.Hom M') (p : X.pt)
    (z : φ.pushMod M (f p)) :
    φ.counitMod M' p (φ.pushHom v (f p) z) = v p (φ.counitMod M p z) :=
  (φ.isPush_counitMod M').lift_apply _ _ _

lemma pushHom_id (M : ModSh R) : φ.pushHom (ModSh.Hom.id M) = ModSh.Hom.id _ :=
  (φ.isPush_counitMod M).ext_hom (φ.counitMod_pushHom _)

lemma pushHom_comp {M' : ModSh R} {M'' : ModSh R}
    (v : M'.Hom M'') (w : M.Hom M') :
    φ.pushHom (v.comp w) = (φ.pushHom v).comp (φ.pushHom w) :=
  (φ.isPush_counitMod M'').ext_hom (by simp [counitMod_pushHom])

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_UnitOpen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Nonvanishing open for raw sections

`Scheme.unitOpen` is the interior of the set where the value is a unit.
This is useful also when the raw function is not regular but is, for
instance, a regular section of a line bundle.
-/

section

namespace AlgebraicGeometry.Scheme

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology

universe u
variable (X : Scheme.{u}) {Y : Scheme.{u}}

variable {X} {x : X} {s : X.Raw} {U : X.Opens}

variable (X)

variable {X}

namespace Hom

variable (f : X ⟶ Y)

/-! Additional API for restriction along open immersions. -/

lemma rawMap_surjective [IsOpenImmersion f] : Function.Surjective f.rawMap :=
  f.rawMap_surjective_of_injective f.isOpenEmbedding.injective
    fun x => (f.bijective_mapOs x).surjective

lemma regAt_rawMap_iff [IsOpenImmersion f] (x : X) (s : Y.Raw) :
    X.RegAt x (f.rawMap s) ↔ Y.RegAt (f x) s :=
  f.regAt_rawMap_iff_of_open f.isOpenEmbedding.isOpenMap
    (fun y => (f.bijective_mapOs y).injective) x s

end Hom

end

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Scalar
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actions on sheaves and scalars

* Use `M.ab` for the underlying abelian sheaf of a module. If
  `α : A →+* R.Sections`, do `letI := M.scalar α` for action of `A`
  on `M.ab`. This is for use with the Scalar API for `AbSh` and `CxSh`.
  For just a module structure on `M.Sections` prefer
  `letI := Module.compHom M.Sections α`; it's defeq to the action on
  `M.ab.Sections` via Scalar. Don't expect synthesis of `A`-module structure
  to work through different presentations; for example,
  `letI := M.scalar α` gives one on `M.ab.Sections`, but it might not be
  inferred on `M.Sections`. Likewise `R.Sections` acts on `M.Sections`
  but that action might not be inferred on `M.ab.Sections`.
* Module structure on an abelian sheaf: `F.Action R`. For example, if
  `F` is defeq `M.ab`, use `M.action`. Compatibility with a scalar
  structure: `Compat`. For maps: `IsMap`; for pullbacks: `IsPull`.
* Scalars on schemes: `f.spSections` for `f : X ⟶ Sp A`,
  and `spSec`, `spStalk`, all using `spCoord`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

variable {S T : Site}
variable {R : RingSh S} {P : RingSh T}
variable {A B : Type*} [CommRing A] [CommRing B]

/-! ### Scalars through global sections -/

namespace RingSh

variable {D : S.pt → Type*} {d : Sheets D}

section
variable (R)

/-- Evaluate global sections. -/
def evalSections (p : S.pt) : R.Sections →+* R p :=
  R.eval _ p ()

end

/-- Construct a scalar map from stalkwise maps. -/
def intoSections (φ : ∀ p, A →+* R p)
    (hφ : ∀ a, R.sheets.Global (fun p => φ p a)) : A →+* R.Sections where
  toFun a := R.sheets.mkGlobal _ (hφ a)
  map_zero' := by ext; exact map_zero (φ _)
  map_one' := by ext; exact map_one (φ _)
  map_add' _ _ := by ext; exact map_add (φ _) _ _
  map_mul' _ _ := by ext; exact map_mul (φ _) _ _

namespace Map
variable {f : Geom T S}

/-- Compatibility with scalars. -/
def LiesOver (φ : RingSh.Map f R P) (σ : A →+* B)
    (α : A →+* R.Sections) (β : B →+* P.Sections) : Prop :=
  φ.sections.comp α = β.comp σ

end Map
end RingSh

namespace ModSh

/-- Underlying abelian sheaf (use this variant for better scalar synthesis). -/
@[implicit_reducible] def ab (M : ModSh R) : AbSh S := M.toAbSh

section
variable (M : ModSh R) (α : A →+* R.Sections)

/-- Let scalars act on the abelian sheaf. -/
@[implicit_reducible] def scalar : M.ab.Scalar A where
  inst p := Module.compHom (M p) ((R.evalSections p).comp α)
  map a _ _ := M.good_smul ((α a).isGlobal _)

end

end ModSh

/-! ### Module structure on a given abelian sheaf -/

end OAI.NumberTheory.Transcendence

/-! ### Scalars on schemes -/

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{0}}
variable {A B : Type} [CommRing A] [CommRing B]

/-- Action on a stalk. -/
def spStalk (f : X ⟶ Sp A) (x : X) : A →+* X.𝒪 x :=
  (Pi.evalRingHom X.Os x).comp f.spCoord

/-- Action through global sections. -/
def spSections (f : X ⟶ Sp A) : A →+* X.𝒪.Sections :=
  RingSh.intoSections f.spStalk (fun a => Sheets.global_of_regAt
    (fun x => (f.regAt_spCoord a x).to𝒪))

lemma comp_spStalk (h : Y ⟶ X) (f : X ⟶ Sp A) (y : Y) (a : A) :
    (h ≫ f).spStalk y a = h.map𝒪 y (f.spStalk (h y) a) :=
  congrFun (h.comp_spCoord f a) y

lemma spStalk_comp_map (f : X ⟶ Sp B) (σ : A →+* B) (x : X) (a : A) :
    (f ≫ Sp.map σ).spStalk x a = f.spStalk x (σ a) :=
  congrFun (f.spCoord_comp_map σ a) x

lemma comp_spSections (h : Y ⟶ X) (f : X ⟶ Sp A) :
    (h ≫ f).spSections = h.map𝒪.sections.comp f.spSections := by
  ext; exact h.comp_spStalk f _ _

lemma spSections_comp_map (f : X ⟶ Sp B) (σ : A →+* B) :
    (f ≫ Sp.map σ).spSections = f.spSections.comp σ := by
  ext; exact f.spStalk_comp_map σ _ _

lemma liesOver_spSections {f : X ⟶ Sp A} {g : Y ⟶ Sp B} {h : Y ⟶ X} {σ : A →+* B}
    (e : h ≫ f = g ≫ Sp.map σ) :
    h.map𝒪.LiesOver σ f.spSections g.spSections := by
  unfold RingSh.Map.LiesOver
  rw [← comp_spSections, e, spSections_comp_map]


end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushforward, pullback and coherence

* Preservation wrappers for pullbacks (`Map.IsBC.qc`, etc.).
* Scheme pushforward preserves quasi-coherence for qcqs morphisms;
  coherence for finite morphisms.
* Commuting pullback with pushforward along a closed embedding (a
  pointwise base-change criterion).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

namespace ModSh
namespace Map

namespace IsPush

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {M : ModSh X.𝒪} {N : ModSh Y.𝒪}
variable {u : Map f.map𝒪 N M}

lemma _root_.AlgebraicGeometry.Scheme.Hom.finite_map𝒪_app (f : X ⟶ Y)
    [IsFinite f] {V : Y.Opens} (hV : IsAffineOpen V) : (f.map𝒪.app V).Finite := by
  have e : f.map𝒪.app V = (X.secEquiv (f ⁻¹ᵁ V)).toRingHom.comp
      ((f.app V).hom.comp (Y.secEquiv V).symm.toRingHom) := by
    exact RingHom.ext fun s => (congrArg (f.map𝒪.app V)
      ((Y.secEquiv V).apply_symm_apply s).symm).trans (f.secEquiv_app V _).symm
  rw [e]
  exact (RingHom.Finite.of_surjective _ (X.secEquiv _).surjective).comp
    ((f.finite_app _ hV).comp (.of_surjective _ (Y.secEquiv _).symm.surjective))

end IsPush

end Map

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Affine
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine-space coordinates

* `AffineSpace.raw`, `homOfRaw`: universal property in terms of
  globally regular raw functions; `AffineSpace.pt` for points.
* `AffineSpace.chart`: the raw functions on (finite-dimensional)
  affine space are coordinates.
* `coord_iff`, `chart_iff` in `AffineSpace`: relative coordinates
  correspond to a smooth (resp. étale) map to affine space near
  the point.
* `Scheme.Hom.Coord.eventually`, `Chart.eventually`: the condition
  that given regular functions form coordinates is open.
* Affine compatibility: `Sp.forall_coord_map_iff`,
  `Scheme.Hom.forall_coord_iff_affine`, `Coord.exists_affine`.
-/

section
noncomputable section
open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u v

variable {n : Type u} {S T X Y : Scheme.{u}}

namespace Scheme.Hom

variable {f : X ⟶ S} {x : X} {ι κ : Type*}

lemma exists_affineSpace_on_of_chart [Finite n] (U : X.Opens) (z : n → X.Raw)
    (hz : ∀ i, X.RegOn U (z i)) (h : ∀ y ∈ U, f.Chart y (fun i ↦ z i y)) :
    ∃ a : U.toScheme ⟶ 𝔸(n; S), Etale a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hz
  exact ⟨a, etale_iff_forall_etaleAt.mpr (fun y ↦
    (chart_iff_affineSpace U.ι a he ha y).mp (h _ y.property)), he, ha⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Closed
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

lemma fp_iff_fg_ker : LocallyOfFinitePresentation i ↔ i.ker.FG := by
  rw [fp_iff_forall_fpAt]
  refine ⟨fun h U => (fp_iff_fg_ker_affine U).mp fun z _ => h z, fun h z => ?_⟩
  obtain ⟨U,hz⟩ := exists_mem_affine (i z)
  exact (fp_iff_fg_ker_affine U).mpr (h U) z hz

end FP
end Hom

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Difference
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite differences and partial derivatives in étale coordinates; critical points

Given a regular function `g` on `X`, on `X ×_S X`, locally along the diagonal,

  `g(x₁) - g(x₂) = ∑ i, (zᵢ(x₁) - zᵢ(x₂)) uᵢ(x₁,x₂)`

for any given étale coordinates `z` over `S` (see `Chart.exists_difference`).
Restricting `uᵢ` to the diagonal yields the i-th partial derivative.
This gives an algebraic proof of regularity of the stalkwise-defined raw
partial derivatives (`Chart.regAt_derivRaw`).

We also introduce predicates `Critical` at local-ring-valued points, and
`Morse` meaning nondegenerate critical point at field-valued points (though
we state the definitions and some lemmas generally). These are phrased via
tangent vectors for ease of functoriality under base change and étale maps.
See `Chart.critical_iff`, `Chart.morse_iff` for coordinate descriptions.
-/

section
noncomputable section

open CategoryTheory Limits Filter Topology

universe u

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]
  {ι : Type*} {f : R →+* A} {z : ι → A}

open Classical in
/-- Partial derivative in the chart `z`, or 0 outside the formal chart case. -/
def partDeriv (f : R →+* A) (z : ι → A) (i : ι) : f.Tangent (RingHom.id A) :=
  if h : f.FormalChart z then
    ((h.bijective_evalPi (RingHom.id A)).2 (fun j ↦ if i = j then 1 else 0)).choose
  else 0

def partDir (f : R →+* A) (x : A →+* k) (z : ι → A) (i : ι) : f.Tangent x :=
  Tangent.map x (f.partDeriv z i)

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {ι : Type*} {x : X}
  {A : Type u} [CommRing A] [IsLocalRing A] {p : X.pt A}

/-- Raw partial derivative as a derivation of raw rings. Useful on
the locus where `z` gives a chart. -/
def derivRaw (f : X ⟶ S) (z : ι → X.Raw) (i : ι) :
    f.rawMap.Tangent (RingHom.id X.Raw) :=
  .mk (fun g x ↦ (f.mapOs x).partDeriv (fun j ↦ z j x) i (g x))
    (fun g h ↦ funext fun x ↦ map_add _ (g x) (h x))
    (fun g h ↦ funext fun x ↦ RingHom.Tangent.leibniz _ (g x) (h x))
    (fun r ↦ funext fun x ↦ RingHom.Tangent.base _ (r (f x)))

variable (f) (z : ι → X.Raw)

/-- Tangent along a coordinate direction (if `z` gives a chart). -/
def coordDir (p : X.pt A) (i : ι) : f.Tangent p :=
  (f.mapOs p.support).partDir p.evalOs (fun j ↦ z j p.support) i

/-! ## Finite differences -/

open Scheme.pt

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Dimension
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A : Type u} [CommRing A] {k : Type u} [Field k]

namespace Scheme.Hom

variable (f : X ⟶ Sp k) [LocallyOfFiniteType f]

include f in
lemma height_lt_top (x : X) : Order.height x < ⊤ := by
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  rw [height_eq_resTrdeg f, ← i.resTrdeg_comp_of_isPreimmersion, ← Sp.height_affine]
  exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt (height_le_dim a) (Sp.finite_affine (i ≫ f)))

end Scheme.Hom

open Scheme.IdealSheafData TopologicalSpace

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_DimensionSmooth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

namespace Hom
variable (f : X ⟶ Sp k) [Smooth f]
include f

lemma isDomain_os (x : X) : IsDomain (X.Os x) :=
  (f.smoothAt x).isDomain

end Hom
end Scheme
end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_AbArrow
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arrows on abelian sheaves; low-degree Godement cochains

Abelian sheaf maps API patterned on `CxSh`. `AbSh.D0`, `D1`, `D2`
explicit discontinuous cochains in Godement degrees 0,1,2.

`δ0` has sign global minus coaction; `δ1` alternates global minus
duplication plus coaction. The comparison with the actual Godement
total complex is developed separately. Includes naturality, exactness
(vertical), `Hom.Connecting` (connecting cocycle in degree 1, sign +δ).
Also `AbSh.sub` for open subgroups and `AbSh.Hom.kernel`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function Site

variable {S : Site} {T : Site} {R : Site} {Q : Site}

namespace AbSh

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

def id (A : AbSh S) : A.Hom A :=
  ⟨fun _ => .id _, .id _⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), g.map.comp f.map⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl

instance instZero : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ => Sheets.good_zero _ _⟩⟩

instance instAdd : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩

instance instNeg : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩

instance instSub : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩

instance instSMulNat : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩

instance instSMulInt : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

end Hom

structure Arrow (A : AbSh T) (B : AbSh S) where
  base : Geom S T
  app (p : S.pt) : A.stalk (base p) →+ B.stalk p
  map : (base.pullSheets A.sheets).Map B.sheets (fun p => app p)

@[implicit_reducible]
def Hom.arrow {A : AbSh S} {B : AbSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map := by rw [Geom.pull_id]; exact u.map

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R} {D : AbSh Q}

@[implicit_reducible]
def ofHom (f : Geom S T) (u : (f.pullAb A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

@[implicit_reducible]
def id (A : AbSh T) : A.Arrow A := (Hom.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map := u.map.pull_trans v.map

end Arrow

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

@[implicit_reducible]
def Arrow.const (f : Geom S T) (u : X →+ Y) : (AbSh.const T X).Arrow (AbSh.const S Y) where
  base := f
  app _ := u
  map := show (f.pullSheets (.const T X)).Map _ _ from
    (f.pull_const X).symm ▸ Sheets.map_const S u

end AbSh

@[implicit_reducible]
def CxSh.Arrow.term {A : CxSh T} {B : CxSh S} (u : A.Arrow B) (i : ℤ) :
    (A.term i).Arrow (B.term i) :=
  ⟨u.base, fun p => (u.app p).f i, u.map i⟩

namespace AbSh

/-! ## Discontinuous cochains -/

@[implicit_reducible]
def sky (A : AbSh S) : AbSh S where
  stalk p := .of (G (fun q => A.stalk q) p)
  sheets := G.sheets _
  additive := inferInstanceAs (Sheets.Additive (G.sheets (fun q => A.stalk q)))

def coact (A : AbSh S) : A.Hom A.sky where
  app := A.sheets.coactAddHom
  map := G.sheets_coact A.sheets

abbrev D0 (A : AbSh S) := ∀ p, A.stalk p
abbrev D1 (A : AbSh S) := ∀ p, G (fun q => A.stalk q) p

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

def sky (f : A.Hom B) : A.sky.Hom B.sky :=
  ⟨fun _ => G.mapAddHom f.app, G.sheets_map _⟩

def d0 (f : A.Hom B) : A.D0 →+ B.D0 where
  toFun x p := f.app p (x p)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

def d1 (f : A.Hom B) : A.D1 →+ B.D1 := f.sky.d0

@[simp] lemma sky_id : (id A).sky = id _ := by
  ext p x
  exact G.map_id _

@[simp] lemma sky_comp (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).sky = g.sky.comp f.sky := by
  ext p x
  exact (G.map_map _ _ x).symm

@[simp] lemma id_d0 (x) : (id A).d0 x = x := rfl

@[simp] lemma id_d1 (x) : (id A).d1 x = x := by
  unfold d1; rw [sky_id]
  exact id_d0 (A := A.sky) x

end Hom

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}

@[implicit_reducible]
def sky (f : A.Arrow B) : A.sky.Arrow B.sky :=
  ⟨f.base, fun _ => f.base.gOverAddHom f.app, f.base.sheets_gOver _⟩

def d0 (f : A.Arrow B) : A.D0 →+ B.D0 where
  toFun x p := f.app p (x (f.base p))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

@[simp] lemma id_d0 (x) : (id A).d0 x = x := rfl

end Arrow

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

@[simp] lemma arrow_d0 (f : A.Hom B) : f.arrow.d0 = f.d0 := rfl

end Hom

namespace Hom
variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

/-! ### Additivity and exactness -/

@[simp] lemma sky_zero : (0 : A.Hom B).sky = 0 := by
  ext p x
  change G.map (fun q (_ : A.stalk q) => (0 : B.stalk q)) x = 0
  induction x using G.inductionOn with
  | of_germ => rw [G.map_germ]; exact G.germ_zero _

@[simp] lemma sky_add (f g : A.Hom B) : (f+g).sky = f.sky + g.sky := by
  ext p x
  change G.map (fun q y => f.app q y + g.app q y) x =
    G.map (fun q => f.app q) x + G.map (fun q => g.app q) x
  induction x using G.inductionOn with
  | of_germ => rw [G.map_germ,G.map_germ,G.map_germ]; exact G.germ_add ..

@[simp] lemma zero_d0 : (0 : A.Hom B).d0 = 0 := rfl

@[simp] lemma add_d0 (f g : A.Hom B) : (f+g).d0 = f.d0 + g.d0 := rfl

@[simp] lemma zero_d1 : (0 : A.Hom B).d1 = 0 := by
  unfold d1; rw [sky_zero,zero_d0]

@[simp] lemma add_d1 (f g : A.Hom B) : (f+g).d1 = f.d1 + g.d1 := by
  unfold d1; rw [sky_add,add_d0]

/-! ### Low connecting homomorphism, differential with positive sign -/

end Hom

/-! ## Subgroups and kernels -/

abbrev Subgroups (A : AbSh S) := ∀ p, AddSubgroup (A.stalk p)
abbrev IsOpenSub (A : AbSh S) (P : A.Subgroups) := A.sheets.Open (fun p x => x ∈ P p)

@[implicit_reducible]
def sub (A : AbSh S) (P : A.Subgroups) (h : A.IsOpenSub P) : AbSh S where
  stalk p := .of (P p)
  sheets := h.sub
  additive := {
    zero := A.additive.zero
    add := fun _ _ _ hs ht => A.additive.add hs ht
    neg := fun _ _ hs => A.additive.neg hs
  }

def subtype (A : AbSh S) (P : A.Subgroups) (h : A.IsOpenSub P) :
    (A.sub P h).Hom A :=
  ⟨fun p => (P p).subtype, h.map_val⟩

namespace Arrow

variable {A : AbSh T} {B : AbSh S}

@[implicit_reducible]
def liftSub (f : A.Arrow B) {Q : B.Subgroups} (h : B.IsOpenSub Q)
    (hf : ∀ p x, f.app p x ∈ Q p) :
    A.Arrow (B.sub Q h) :=
  ⟨f.base, fun p => (f.app p).codRestrict (Q p) (hf p), f.map⟩

@[implicit_reducible]
def restrict (f : A.Arrow B) {P : A.Subgroups} {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P (f.base p), f.app p x ∈ Q p) :
    (A.sub P h).Arrow (B.sub Q k) where
  base := f.base
  app p := ((f.app p).comp (P _).subtype).codRestrict (Q p) (fun x => hf p _ x.2)
  map := f.map.comp (f.base.pull_map (A.subtype P h).map)

end Arrow

namespace Hom

variable {A : AbSh S} {B : AbSh S}

lemma kernel_open (f : A.Hom B) :
    A.IsOpenSub (fun p => (f.app p).ker) :=
  f.map.open_equal (0 : A.Hom B).map

@[implicit_reducible]
def kernel (f : A.Hom B) : AbSh S :=
  A.sub _ f.kernel_open

end Hom
end AbSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_GIter
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating the Godement comonad

Here and in Godement resolutions we index **starting at zero**:
`GIter A 0` is `G A`.

We expose basic operations on `GIter` for extending structures
(definitionally landing in the corresponding ones on `G` at zero
or successor). Moreover operations like (-), (+), (•) are implemented
via these primitives, for good defeq even with the iteration count
a variable.

As `G` preserves finite products, to check laws one can represent any
finite number of inputs as projections from a *single* element
(`inductionOn₂` etc.) and then combine using `map₂_map`. Or induct
on the iteration count, reducing to facts already known about `G`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Geom

open Site
variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {X : S.pt → Type*} {Y : S.pt → Type*} {Z : S.pt → Type*}
variable {p : S.pt}

variable (f : Geom S T)

lemma sheets_it (n : ℕ) (m : ∀ p, A (f p) → X p) :
    (f.pullSheets (GIter.sheets A n)).Map (GIter.sheets X n) (fun _ => f.it n m) := by
  cases n with
  | zero => exact f.sheets_gOver m
  | succ n => exact f.sheets_gOver (fun _ => f.it n m)

variable {n : ℕ}

lemma it_it (g : Geom R S) {Z : R.pt → Type*}
    (m : ∀ p, A (f p) → X p) (k : ∀ p, X (g p) → Z p)
    (p : R.pt) (x : GIter A n (f (g p))) :
    g.it n k (f.it n m x) = (f.comp g).it n (fun q a => k q (m (g q) a)) (p := p) x := by
  induction n generalizing p with
  | zero => exact f.gOver_gOver m g k p x
  | succ n ih =>
    rw [it_succ, it_succ, it_succ, f.gOver_gOver _ g _ p]
    congr 1
    funext q a
    exact ih q a

lemma it_map (m : ∀ p, B (f p) → X p) (k : ∀ q, A q → B q)
    (a : GIter A n (f p)) :
    f.it n m (GIter.map n k a) = f.it n (fun q x => m q (k (f q) x)) a := by
  induction n generalizing p with
  | zero => exact f.gOver_map m k a
  | succ n ih =>
    rw [it_succ, GIter.map_succ, it_succ, gOver_map]
    simp only [ih]

lemma map_it (m : ∀ p, A (f p) → X p) (k : ∀ p, X p → Y p) (a : GIter A n (f p)) :
    GIter.map n k (f.it n m a) = f.it n (fun q x => k q (m q x)) a := by
  induction n generalizing p with
  | zero => exact f.map_gOver m k a
  | succ n ih =>
    rw [GIter.map_succ, it_succ, it_succ, map_gOver]
    simp only [ih]

end OAI.NumberTheory.Transcendence.Geom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_PushCx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HEquiv_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_inverse_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.inverse_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.HLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_cl _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.cycle _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.fLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_flip _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.flip_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.flip_flip _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.whisker_app _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_cl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_symm_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.bdry_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.reindexH_HEquiv _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.desc_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct image of complexes

`f.pushCx`: Termwise direct image.
`f.counitCx A`: the arrow from that to A over f.
`f.pushSection A U`: identifies sections of push with sections of A.
The counit is universal, also in the fibered sense
(`f.intoPush`, `f.intoPush_ext`).
This gives the strictly functorial `Arrow.push` over a commuting square.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace Geom

variable (f : Geom S T)

@[implicit_reducible]
def pushCx (A : CxSh S) : CxSh T where
  stalk q := {
    E i := (f.pushAb (A.term i)).stalk q
    d h := (f.pushAbHom (A.d h)).app q
    d_d {i j k} h h' t := by
      obtain ⟨U,x,s,rfl⟩ := f.pushGerm_surj (a := A.sheets i) t
      change f.pushGerm (a := A.sheets k) x
        ((A.sectionCx (f.overSh U)).d h' ((A.sectionCx (f.overSh U)).d h s)) = _
      rw [Cx.d_d]
      exact f.pushGerm_zero _ }
  sheets i := f.pushSheets (A.sheets i)
  additive i := show (f.pushSheets (A.sheets i)).Additive from inferInstance
  d_map h := (f.pushAbHom (A.d h)).map

section
variable (A : CxSh S)

/-- Restriction to the source. -/
@[implicit_reducible]
def counitCx : (f.pushCx A).Arrow A where
  base := f
  app p := {
    f i := f.counitAdd (a := A.sheets i) p
    comm {i j} h x := by
      obtain ⟨U,z,s,rfl⟩ := f.pushGerm_surj (a := A.sheets i) x
      rfl }
  map i := (f.counit (A.sheets i)).map

def pushSection (U : Sh T) :
    (f.pushCx A).sectionCx U ⟶ₖ A.sectionCx (f.pullSh U) :=
  (f.counitCx A).onSection (.canonical f U)

lemma pushSection_bijective (U : Sh T) (i : ℤ) :
    Function.Bijective ((f.pushSection A U).f i) :=
  (f.adj U.sheets (A.sheets i)).symm.bijective

variable {U V : T.Obj} {p : S.pt} {q : T.pt}

def pushCxGerm (x : T.ptOver U q) :
    A.sectionCx (f.overSh U) ⟶ₖ (f.pushCx A).stalk q where
  f i := f.pushGermAdd (a := A.sheets i) x
  comm _ _ := rfl

lemma pushCxGerm_surj (i : ℤ) (t : ((f.pushCx A).stalk q).E i) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (A.sectionCx (f.overSh U)).E i),
      (f.pushCxGerm A x).f i s = t :=
  f.pushGerm_surj (a := A.sheets i) t

end

end Geom

namespace CxSh

variable (B : CxSh T)
variable {U V : T.Obj} {q : T.pt}

abbrev chartCx (U : T.Obj) := B.sectionCx (T.yon U)

def chartEval (x : T.ptOver U q) : B.chartCx U ⟶ₖ B.stalk q :=
  B.sectionEval (T.yon U) q x

def chartRes (g : V ⟶ U) : B.chartCx U ⟶ₖ B.chartCx V :=
  B.res (T.yonMap g)

lemma chartEval_res (g : V ⟶ U) (y : T.ptOver V q) (i s) :
    (B.chartEval y).f i ((B.chartRes g).f i s) =
      (B.chartEval (T.map g q y)).f i s := rfl

lemma chartEval_surj (i) (t : (B.stalk q).E i) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (B.chartCx U).E i),
      (B.chartEval x).f i s = t :=
  (B.sheets i).exists_sec t

lemma chartEval_surj_over (i) (t : (B.stalk q).E i) (x : T.ptOver U q) :
    ∃ (V : T.Obj) (y : T.ptOver V q) (g : V ⟶ U), T.map g q y = x ∧
      ∃ s : (B.chartCx V).E i, (B.chartEval y).f i s = t :=
  (B.sheets i).exists_sec_over x t

lemma chartEval_surj₂ (C : CxSh T) (i j) (z : (B.stalk q).E i) (w : (C.stalk q).E j) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (B.chartCx U).E i) (t : (C.chartCx U).E j),
      (B.chartEval x).f i s = z ∧ (C.chartEval x).f j t = w := by
  obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
  obtain ⟨V,y,g,rfl,t,rfl⟩ := C.chartEval_surj_over j w x
  exact ⟨V,y,_,t,B.chartEval_res g y i s,rfl⟩

section

variable {Z : Cx} (k : ∀ U, T.ptOver U q → (B.chartCx U ⟶ₖ Z))
variable (h : ∀ ⦃U V⦄ (g : V ⟶ U) y i s,
  (k V y).f i ((B.chartRes g).f i s) = (k U (T.map g q y)).f i s)

def secLiftFn (i : ℤ) : (B.stalk q).E i → Z.E i :=
  Sheets.secLift (a := B.sheets i)
    (fun U x s => (k U x).f i s)
    (fun _ _ g y _ => h g y i _)

lemma secLiftFn_eval (x : T.ptOver U q) (i s) :
    B.secLiftFn k h i ((B.chartEval x).f i s) = (k U x).f i s := by
  unfold secLiftFn
  exact Sheets.secLift_app _ _ x s

def secLift : B.stalk q ⟶ₖ Z where
  f i := {
    toFun := B.secLiftFn k h i
    map_zero' := by
      obtain ⟨U,⟨x⟩⟩ := T.inhabited q
      rw [← map_zero ((B.chartEval x).f i), secLiftFn_eval, map_zero]
    map_add' := by
      intro z w
      obtain ⟨U,x,s,t,rfl,rfl⟩ := B.chartEval_surj₂ B i i z w
      rw [← map_add, secLiftFn_eval, secLiftFn_eval, secLiftFn_eval, map_add] }
  comm {i j} e z := by
    obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Cx.Hom.comm, secLiftFn_eval, secLiftFn_eval, Cx.Hom.comm]

lemma secLift_eval (x : T.ptOver U q) (i s) :
    (B.secLift k h).f i ((B.chartEval x).f i s) = (k U x).f i s :=
  B.secLiftFn_eval k h x i s

end

namespace Arrow

variable {B} (f : Geom S T) {A : CxSh S}
variable (k : Cx.NatX B.presheaf (f.pushPre A))

def ofPresheafApp (p : S.pt) : B.stalk (f p) ⟶ₖ A.stalk p :=
  B.secLift
    (fun U x => (A.sectionEval (f.overSh U) p x).comp (k.app (op U)))
    (by
      intro U V g y i s
      change (A.sectionEval (f.overSh V) p y).f i
        ((k.app _).f i ((B.presheaf.map g.op).f i s)) = _
      rw [← k.naturality_apply]
      rfl)

lemma ofPresheafApp_eval (p : S.pt) (x : T.ptOver U (f p)) (i s) :
    (ofPresheafApp f k p).f i ((B.chartEval x).f i s) =
      (A.sectionEval (f.overSh U) p x).f i ((k.app (op U)).f i s) := by
  rw [ofPresheafApp, secLift_eval]; rfl

@[implicit_reducible]
def ofPresheaf : B.Arrow A where
  base := f
  app := ofPresheafApp f k
  map i := by
    apply f.from_pull
    intro U s V y hy
    exact (A.map_sectionEval (U := f.overSh U) ((k.app (op U)).f i s) hy).congr
      (fun p x => (ofPresheafApp_eval f k p (y p x) i s).symm)

lemma presheaf_ofPresheaf : (ofPresheaf f k).presheaf = k :=
  Cx.NatX.ext fun _ => Cx.Hom.ext fun i s =>
    section_ext fun p x => ofPresheafApp_eval f k p x i s

lemma ofPresheaf_presheaf (u : B.Arrow A) :
    ofPresheaf u.base u.presheaf = u :=
  ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
    exact ofPresheafApp_eval u.base u.presheaf p x i s)

/-- Replace base by the specified one in the presheaf map. -/
def preOver (u : B.Arrow A) (f : Geom S T) (h : u.base = f) :
    Cx.NatX B.presheaf (f.pushPre A) := h ▸ u.presheaf

end Arrow
end CxSh

namespace Geom

variable (f : Geom S T) (g : Geom T R)
variable {B : CxSh R} {A : CxSh S}

/-- The inverse of the counit identification. -/
def sectionsPush (A : CxSh S) (U : Sh T) :
    A.sectionCx (f.pullSh U) ⟶ₖ (f.pushCx A).sectionCx U where
  f i := (f.adjAdd U.sheets (A.sheets i)).toAddMonoidHom
  comm {i j} h z := by
    apply (f.pushSection_bijective A U j).1
    rw [← Cx.Hom.comm]
    change (A.sectionCx (f.pullSh U)).d h
      ((f.adj U.sheets (A.sheets i)).symm (f.adj U.sheets (A.sheets i) z)) =
      (f.adj U.sheets (A.sheets j)).symm (f.adj U.sheets (A.sheets j) _)
    erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp] lemma pushSection_sectionsPush (A : CxSh S) (U : Sh T) (i s) :
    (f.pushSection A U).f i ((f.sectionsPush A U).f i s) = s :=
  (f.adj U.sheets (A.sheets i)).symm_apply_apply s

@[simp] lemma sectionsPush_pushSection (A : CxSh S) (U : Sh T) (i s) :
    (f.sectionsPush A U).f i ((f.pushSection A U).f i s) = s :=
  (f.adj U.sheets (A.sheets i)).apply_symm_apply s

def pushPushPre (A : CxSh S) :
    Cx.NatX (g.pushPre (f.pushCx A)) ((g.comp f).pushPre A) where
  app U := f.pushSection A (g.overSh U.unop)
  naturality _ := rfl

def pushPushPreInv (A : CxSh S) :
    Cx.NatX ((g.comp f).pushPre A) (g.pushPre (f.pushCx A)) where
  app U := f.sectionsPush A (g.overSh U.unop)
  naturality {U V} i := Cx.Hom.ext fun j s => by
    apply (f.pushSection_bijective A (g.overSh V.unop) j).1
    change ((f.pushPushPre g A).app V).f _ (((g.pushPre _).map i).f j _) = _
    rw [← Cx.NatX.naturality_apply]
    exact (congrArg ((((g.comp f).pushPre A).map i).f j)
      (f.pushSection_sectionsPush A (g.overSh U.unop) j s)).trans
        (f.pushSection_sectionsPush A (g.overSh V.unop) j _).symm

@[implicit_reducible]
def intoPush (u : B.Arrow A) (h : u.base = g.comp f) : B.Arrow (f.pushCx A) :=
  .ofPresheaf g ((f.pushPushPreInv g A).comp (u.preOver _ h))

end Geom

namespace CxSh

section

variable {A : CxSh T} {B : CxSh T}

lemma Hom.arrow_injective : Function.Injective (arrow : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ e
  cases e
  rfl

/-- Arrow over identity is just a chain map. -/
def Arrow.vertical (u : A.Arrow B) (h : u.base = .id T) : A.Hom B where
  app := (h ▸ u.app : ∀ p : T.pt, A.stalk (Geom.id T p) ⟶ₖ B.stalk p)
  map i := by
    rcases u with ⟨f,u,hu⟩
    change f = _ at h
    subst f
    have e := hu i
    rw [Geom.pull_id] at e
    exact e

@[simp] lemma Arrow.arrow_vertical (u : A.Arrow B) (h) :
    (u.vertical h).arrow = u := by
  rcases u with ⟨f,u,hu⟩
  change f = _ at h
  subst f
  rfl

end

namespace Arrow

variable {S' : Site} {S'' : Site} {T' : Site} {T'' : Site}
variable {A : CxSh S} {B : CxSh S'} {C : CxSh S''}

/-- Direct image map over commuting squares; often called base change. -/
@[implicit_reducible]
def push (u : A.Arrow B) (f : Geom S T) (g : Geom S' T') (i : Geom T' T)
    (h : i.comp g = f.comp u.base) :
    (f.pushCx A).Arrow (g.pushCx B) :=
  g.intoPush i (u.comp (f.counitCx A)) h.symm

end Arrow

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}
variable (f : Geom S T)

def push (u : A.Hom B) (f : Geom S T) : (f.pushCx A).Hom (f.pushCx B) where
  app q := {
    f i := (f.pushAbHom (u.term i)).app q
    comm {i j} h x := by
      obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i x
      exact congrArg ((f.pushCxGerm B x).f j)
        ((u.onSection (f.overSh U)).comm h s) }
  map i := (f.pushAbHom (u.term i)).map

@[simp] lemma push_zero : (0 : A.Hom B).push f = 0 :=
  ext fun q => Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i z
    exact map_zero ((f.pushCxGerm B x).f i)

@[simp] lemma push_add (u v : A.Hom B) : (u+v).push f = u.push f + v.push f :=
  ext fun q => Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i z
    exact map_add ((f.pushCxGerm B x).f i)
      ((u.onSection (f.overSh U)).f i s) ((v.onSection (f.overSh U)).f i s)

end Hom

end CxSh

namespace CxSh.Arrow

variable {A : CxSh T} {B : CxSh S}

/-- Map on global sections. -/
def global (u : A.Arrow B) : A.globalCx ⟶ₖ B.globalCx :=
  u.onSection (.unit _ _)

@[simp] lemma global_id : (id A).global = .id _ := rfl

end CxSh.Arrow
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Step
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HEquiv_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_inverse_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.inverse_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_cl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_symm_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.bdry_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.reindexH_HEquiv _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated skies

For `A : CxSh S`, write `A.step n` for the (n+1)-fold iterate of the
skyscraper monad (`A.sky` at n=0).

More generally applied to a family `X` of stalk complexes it's called
`CxSh.stage X n`. The first one is `coind X` (coinduction). This file
also gives cofaces.

Note: as elsewhere constant-ring scalar instances (`Scalar`) are
intended for ordinary rings like the base field. If using types of germs,
sections etc. as scalars, be careful not to confuse with the pointwise
action.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

open Site (G GIter)

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace CxSh

variable {A : CxSh S}
variable {X : S.pt → Cx} {Y : S.pt → Cx} {Z : S.pt → Cx}

@[implicit_reducible]
def stage (X : S.pt → Cx) (n : ℕ) : CxSh S where
  stalk p := {
    E i := AddCommGrpCat.of (GIter (fun q => (X q).E i) n p)
    d h := GIter.mapAddHom n (fun q => (X q).d h)
    d_d h h' z := by
      change GIter.map n _ (GIter.map n _ z) = _
      rw [GIter.map_map]
      simp only [Cx.d_d]
      exact GIter.zero_map _ }
  sheets i := GIter.sheets _ n
  additive _ := by change (GIter.sheets _ n).Additive; infer_instance
  d_map h := GIter.sheets_map n (fun q => (X q).d h)

instance instScalarStageOfScalar (n : ℕ) [∀ p, (X p).Scalar K] : (stage X n).Scalar K where
  scalar p := {
    inst i := GIter.constModule (A := fun q => (X q).E i) K
    d_smul h r z := by
      change GIter.map n _ (GIter.map n (fun _ => (r • ·)) z) =
        GIter.map n (fun _ => (r • ·)) (GIter.map n (fun q => (X q).d h) z)
      rw [GIter.map_map, GIter.map_map]
      simp }
  map i r := GIter.sheets_map n (fun _ x => r • x)

/-- Coinduction (product of skyscrapers). -/
abbrev coind (X : S.pt → Cx) := stage X 0

/-- Iterating the stalk-skyscraper monad n+1 times. -/
abbrev step (A : CxSh S) := stage A.stalk

/-- Once. -/
abbrev sky (A : CxSh S) := step A 0

@[implicit_reducible]
def stageMap (n : ℕ) (m : ∀ p, X p ⟶ₖ Y p) : (stage X n).Hom (stage Y n) where
  app _ := {
    f i := GIter.mapAddHom n (fun p => (m p).f i)
    comm {i j} h x := by
      change GIter.map n (fun p => (Y p).d h) (GIter.map n (fun p => (m p).f i) x) =
        GIter.map n (fun p => (m p).f j) (GIter.map n (fun p => (X p).d h) x)
      rw [GIter.map_map, GIter.map_map]
      simp only [Cx.Hom.comm] }
  map i := GIter.sheets_map n (fun p => (m p).f i)

lemma stageMap_id (X : S.pt → Cx) (n : ℕ) :
    stageMap n (fun p => .id (X p)) = .id _ :=
  Hom.ext fun _ => Cx.Hom.ext fun _ x => GIter.map_id x

lemma stageMap_comp (n : ℕ) (k : ∀ p, Y p ⟶ₖ Z p) (m : ∀ p, X p ⟶ₖ Y p) :
    stageMap n (fun p => (k p).comp (m p)) = (stageMap n k).comp (stageMap n m) :=
  Hom.ext fun _ => Cx.Hom.ext fun i x =>
    (GIter.map_map (fun p => (k p).f i) (fun p => (m p).f i) x).symm

namespace Hom

variable {B : CxSh S} {C : CxSh S}

@[implicit_reducible]
def step (u : A.Hom B) (n : ℕ) : (A.step n).Hom (B.step n) := stageMap n u.app

@[simp] lemma step_id (n : ℕ) : (id A).step n = id _ := stageMap_id ..

lemma step_comp (v : B.Hom C) (u : A.Hom B) (n : ℕ) :
    (v.comp u).step n = (v.step n).comp (u.step n) :=
  stageMap_comp n v.app u.app

@[simp] lemma step_zero (n : ℕ) : (0 : A.Hom B).step n = 0 :=
  ext fun _ => Cx.Hom.ext fun _ x => GIter.zero_map x

@[simp] lemma step_add (u v : A.Hom B) (n : ℕ) :
    (u+v).step n = u.step n + v.step n :=
  ext fun _ => Cx.Hom.ext fun i x =>
    (GIter.add_map (fun p => (u.app p).f i) (fun p => (v.app p).f i) x).symm

abbrev sky (u : A.Hom B) : A.sky.Hom B.sky := u.step 0

end Hom

@[implicit_reducible]
def stageArrow {Y : T.pt → Cx} (n : ℕ) (f : Geom T S)
    (m : ∀ p, X (f p) ⟶ₖ Y p) : (stage X n).Arrow (stage Y n) where
  base := f
  app _ := {
    f i := f.itAddHom n (fun p => (m p).f i)
    comm {i j} h x := by
      change GIter.map n (fun p => (Y p).d h) (f.it n (fun p => (m p).f i) x) =
        f.it n (fun p => (m p).f j) (GIter.map n (fun p => (X p).d h) x)
      rw [f.map_it, f.it_map]
      simp only [Cx.Hom.comm] }
  map i := f.sheets_it (A := fun q => (X q).E i) n (fun p => (m p).f i)

@[implicit_reducible]
def Arrow.step {B : CxSh T} (u : A.Arrow B) (n : ℕ) : (A.step n).Arrow (B.step n) :=
  stageArrow n u.base u.app

lemma Hom.arrow_step {B : CxSh S} (u : A.Hom B) (n : ℕ) :
    (u.step n).arrow = u.arrow.step n :=
  Arrow.ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i x =>
    (congrFun (Geom.id_it (fun p => (u.app p).f i) p) x).symm)

namespace Arrow
variable {B : CxSh T} {C : CxSh R}

@[simp] lemma step_id (n : ℕ) : (id A).step n = id _ := by
  rw [id, ← Hom.arrow_step, Hom.step_id]
  rfl

lemma step_comp (v : B.Arrow C) (u : A.Arrow B) (n : ℕ) :
    (v.comp u).step n = (v.step n).comp (u.step n) := by
  refine ext_apply rfl (fun p _ i x => ?_)
  exact (u.base.it_it (A := fun q => (A.stalk q).E i)
    (X := fun q => (B.stalk q).E i) (Z := fun q => (C.stalk q).E i)
    v.base (fun q => (u.app q).f i) (fun q => (v.app q).f i) p x).symm

abbrev sky (u : A.Arrow B) : A.sky.Arrow B.sky := u.step 0

lemma Semilinear.step [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Arrow B} (h : u.Semilinear σ) (n : ℕ) :
    (u.step n).Semilinear σ := by
  intro p i r x
  change u.base.it n (fun p => (u.app p).f i) (GIter.map n (fun _ => (r • ·)) x) =
    GIter.map n (fun _ => (σ r • ·)) (u.base.it n (fun p => (u.app p).f i) x)
  rw [u.base.it_map, u.base.map_it]
  simp only [fun p => h p i r]

end Arrow

lemma Hom.Semilinear.step {B : CxSh S} [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Hom B} (h : u.Semilinear σ) (n : ℕ) :
    (u.step n).Semilinear σ := by
  change (u.step n).arrow.Semilinear σ
  rw [Hom.arrow_step]; exact h.arrow.step n

lemma Hom.Linear.step {B : CxSh S} [A.Scalar K] [B.Scalar K]
    {u : A.Hom B} (h : u.Linear K) (n : ℕ) : (u.step n).Linear K :=
  h.semi.step n

def coact (A : CxSh S) : A.Hom A.sky where
  app p := {
    f i := (A.sheets i).coactAddHom p
    comm h x := ((A.d_map h).coact p x).symm }
  map i := G.sheets_coact (A.sheets i)

lemma coact_linear [A.Scalar K] : A.coact.Linear K :=
  fun p i r => ((A.sheets i).map_scalar r).coact p

lemma coact_naturality {B : CxSh S} (u : A.Hom B) :
    B.coact.comp u = u.sky.comp A.coact :=
  Hom.ext fun p => Cx.Hom.ext fun i x => (u.map i).coact p x

lemma coact_naturalityArrow {B : CxSh T} (u : A.Arrow B) :
    B.coact.arrow.comp u = u.sky.comp A.coact.arrow :=
  Arrow.ext ((Geom.comp_id u.base).trans (Geom.id_comp u.base).symm)
    fun p => heq_of_eq <| Cx.Hom.ext fun i x =>
      (u.base.map_pull_iff_coact _ _ _).mp (u.map i) p x

section
variable (X)

/-- Counit at individual points. -/
def extract (p : S.pt) : (coind X).stalk p ⟶ₖ X p where
  f i := G.extractAddHom (A := fun q => (X q).E i)
  comm h x := (G.extract_map (fun q => (X q).d h) x).symm

end

@[simp] lemma extract_coact (p : S.pt) :
    (extract _ p).comp (A.coact.app p) = .id _ :=
  Cx.Hom.ext fun i x => (A.sheets i).extract_coact p x

lemma Hom.sky_square {B : CxSh S} {C : CxSh S} {D : CxSh S}
    {u : A.Hom B} {v : C.Hom D} {i : A.Hom C} {j : B.Hom D}
    (h : j.comp u = v.comp i) : j.sky.comp u.sky = v.sky.comp i.sky :=
  (step_comp j u 0).symm.trans ((congrArg sky h).trans (step_comp v i 0))

lemma Arrow.sky_naturality {B : CxSh T} {C : CxSh S} {D : CxSh T}
    {u : A.Arrow B} {v : C.Arrow D} {i : A.Hom C} {j : B.Hom D}
    (h : j.arrow.comp u = v.comp i.arrow) :
    j.sky.arrow.comp u.sky = v.sky.comp i.sky.arrow := by
  rw [Hom.arrow_step, Hom.arrow_step, ← step_comp, ← step_comp, h]

variable (A)

/-- Coface. -/
def coface {n : ℕ} : Fin (n+2) → (A.step n).Hom (A.step (n+1)) :=
  Nat.rec (motive := fun n => Fin (n+2) → (A.step n).Hom (A.step (n+1)))
    (Fin.cases (A.step 0).coact (fun _ => A.coact.sky))
    (fun n m => Fin.cases (A.step (n+1)).coact (fun i => (m i).sky)) n

lemma coface_zero {n : ℕ} : A.coface (0 : Fin (n+2)) = (A.step n).coact := by
  cases n <;> rfl

lemma coface_succ {n : ℕ} (i : Fin (n+2)) :
    A.coface i.succ = (A.coface i).sky := rfl

lemma coface_coact :
    (A.coface 0).comp A.coact = (A.coface 1).comp A.coact :=
  coact_naturality A.coact

lemma coface_coface {n : ℕ} {i j : Fin (n+2)} (h : i ≤ j) :
    (A.coface j.succ).comp (A.coface i) = (A.coface i.castSucc).comp (A.coface j) := by
  have h0 (n : ℕ) (j : Fin (n+2)) :
      (A.coface j.succ).comp (A.coface 0) = (A.coface 0).comp (A.coface j) := by
    rw [coface_zero, coface_zero, coface_succ]
    exact (coact_naturality (A.coface j)).symm
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact h0 0 j
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 1 := le_antisymm (Fin.le_last _) h
    exact Hom.sky_square A.coface_coact.symm
  | succ n ih =>
    cases i using Fin.cases
    · exact h0 _ j
    cases j using Fin.cases
    · simp at h
    rename_i i j
    exact Hom.sky_square (ih (Fin.succ_le_succ_iff.mp h))

lemma coface_linear [A.Scalar K] {n : ℕ} (i : Fin (n+2)) :
    (A.coface i).Linear K := by
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact (A.step 0).coact_linear
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (A.coact_linear (K := K)).step 0
  | succ n ih =>
    cases i using Fin.cases
    · exact (A.step _).coact_linear
    rename_i i
    exact (ih i).step 0

variable {A}

lemma Arrow.coface {B : CxSh T} (u : A.Arrow B) {n : ℕ} (i : Fin (n+2)) :
    (B.coface i).arrow.comp (u.step n) =
      (u.step (n+1)).comp (A.coface i).arrow := by
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact coact_naturalityArrow (u.step 0)
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact sky_naturality (coact_naturalityArrow u)
  | succ n ih =>
    cases i using Fin.cases
    · exact coact_naturalityArrow (u.step (n+1))
    rename_i i
    exact sky_naturality (ih i)

lemma Hom.coface {B : CxSh S} (u : A.Hom B) {n : ℕ} (i : Fin (n+2)) :
    (B.coface i).comp (u.step n) = (u.step (n+1)).comp (A.coface i) := by
  apply arrow_injective
  rw [comp_arrow, comp_arrow, arrow_step, arrow_step]
  exact u.arrow.coface i

end CxSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_ToposInterop_Sheaves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equivalence with Mathlib site sheaves

* `Site.topology`, `mem_topology_iff`: jointly surjective on our chosen points.
* `Sh.presheaf`: chart sections with their restriction maps. Always a sheaf.
* `Sh.toSheaf h` also allows giving any topology equal to the above.
* `Site.shFunctor`: fully faithful, equivalence when stalk universe ≥ site.
* `Site.unitAssocSh`: natural transformation to germ chart sections, locally
  bijective; this exhibits our concrete associated sheaf as sheafification.

Category typeclass instances under scope `OAI.NumberTheory.Transcendence.ToposInterop`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

universe u v

namespace Site

variable (S : Site)

def topology : GrothendieckTopology S.Obj where
  sieves U := {R | ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ R.arrows i}
  top_mem' U _ x := ⟨U,x,𝟙 U,S.map_id ..,trivial⟩
  pullback_stable' {_ _ R} f h p x := by
    obtain ⟨V,y,g,e,hg⟩ := h p (S.map f p x)
    obtain ⟨W,z,i,j,ei,_,sq⟩ := S.refine_square f g x y e.symm
    refine ⟨W,z,i,ei,show R.arrows (i ≫ f) from ?_⟩
    rw [sq]
    exact R.downward_closed hg j
  transitive' _ _ h _ k p x := by
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    obtain ⟨W,z,g,rfl,hg⟩ := k hf p y
    exact ⟨W,z,g ≫ f,S.map_comp ..,hg⟩

lemma mem_topology_iff {U : S.Obj} (R : Sieve U) :
    R ∈ S.topology U ↔ ∀ p (x : S.ptOver U p),
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ R.arrows i :=
  Iff.rfl

end Site

variable {S : Site.{u}}

namespace Sh

@[implicit_reducible]
def presheaf (A : Sh.{u,v} S) : S.Objᵒᵖ ⥤ Type (max u v) where
  obj U := A.sheets.Sec U.unop
  map f := ↾(fun s => s.res f.unop)
  map_id _ := by ext s p x; exact congrArg (s p) (S.map_id ..)
  map_comp _ _ := by ext s p x; exact congrArg (s p) (S.map_comp ..)

theorem isSheaf (A : Sh S) : Presheaf.IsSheaf S.topology A.presheaf := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R h s hs
  rw [S.mem_topology_iff] at h
  have step (p : S.pt) (x : S.ptOver U p) :
      ∃ a : A p, ∀ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U) hf,
        S.map f p y = x → a = (s f hf : A.sheets.Sec V).app p y := by
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    refine ⟨(s f hf : A.sheets.Sec V).app p y, fun W z g hg e => ?_⟩
    obtain ⟨Z,w,i,j,rfl,rfl,sq⟩ := S.refine_square f g y z e.symm
    exact congrArg (fun t : A.sheets.Sec Z => t p w) (hs i j hf hg sq)
  choose a ha using step
  have good : A.sheets.Good a := by
    apply A.sheets.locality
    intro p x
    obtain ⟨V,y,f,e,hf⟩ := h p x
    refine ⟨V,y,f,e,(s f hf : A.sheets.Sec V).good.congr fun q z => ?_⟩
    exact (ha _ _ _ z f hf rfl).symm
  refine ⟨A.sheets.mkSec a good, ?_, fun t ht => ?_⟩
  · intro V f hf
    exact Sheets.Hom.ext (funext fun p => funext fun y => ha p _ _ y f hf rfl)
  · refine Sheets.Hom.ext (funext fun p => funext fun x => ?_)
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    exact (congrArg (fun z : A.sheets.Sec V => z p y) (ht f hf)).trans
      (ha p _ _ y f hf rfl).symm

@[implicit_reducible]
def toSheaf (A : Sh.{u,v} S) {J : GrothendieckTopology S.Obj}
    (h : S.topology = J) : Sheaf J (Type (max u v)) :=
  ⟨A.presheaf, h ▸ A.isSheaf⟩

variable {A B : Sh.{u,v} S}

def onPresheaf (f : A.Hom B) : A.presheaf ⟶ B.presheaf where
  app _ := ↾(fun s => f.comp s)
  naturality _ _ _ := rfl

theorem bijective_onPresheaf : Function.Bijective (onPresheaf : A.Hom B → _) := by
  constructor
  · intro f g h
    ext p x
    obtain ⟨U,y,s,rfl⟩ := A.sheets.exists_sec x
    exact congrArg (fun k : A.presheaf ⟶ B.presheaf =>
      (k.app (op U) s).app p y) h
  · intro k
    refine ⟨Sheets.ofCharts (fun U => k.app (op U))
      (fun _ _ i s => k.naturality_apply i.op s), ?_⟩
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ ?_)
    intro s
    exact Sheets.ofCharts_comp ..

end Sh

end OAI.NumberTheory.Transcendence
end
end
end


