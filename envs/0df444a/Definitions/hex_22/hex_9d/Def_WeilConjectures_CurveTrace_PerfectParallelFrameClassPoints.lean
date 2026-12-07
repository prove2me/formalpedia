-- Prove2me | Definitions.hex_22.hex_9d.Def_WeilConjectures_CurveTrace_PerfectParallelFrameClassPoints
-- name    : WeilConjectures_CurveTrace_PerfectParallelFrameClassPoints
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:26.555385+00:00
-- url     : https://prove2.me/theorems/229db2f2-14ea-5415-9e90-5fb426434f16
-- title:
--   Geometric points of a frame cover over a field and of its base, and the action of Frobenius and deck transformations on them
-- statement:
--   Let $k$ be a field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a $k$-scheme, $L$ an abelian sheaf on the small étale site of $X$, $M$ a finite abelian group and $R$ a finite frame cover of $L$ with values in $M$, with total space $P\to X$. Write $X_{\bar k}=X\times_k\operatorname{Spec}\bar k$ and likewise $P_{\bar k}$.
--
--   - `basePoints`: the set of $\bar k$-points of $X_{\bar k}$ over $\operatorname{Spec}\bar k$ (sections of $X_{\bar k}\to\operatorname{Spec}\bar k$); `coverPoints` is the same set for $P$ (abbreviations).
--   - `underlying`: the morphism $\operatorname{Spec}\bar k\to X$ underlying a base point; `underlying_over` says it lies over $\operatorname{Spec}\bar k\to\operatorname{Spec}k$, and `underlying_injective` that a base point is determined by it.
--   - `basePointOf`, `basePointOf_underlying`: the base point below a cover point, and its underlying morphism.
--   - `totalPointEquiv`: a bijection between cover points and pairs $(x,t)$ of a base point $x$ and a point $t$ of $P$ over the underlying morphism of $x$.
--   - `fibre_nonempty`, `chosenLift`: every base point has a point of $P$ above it, and a chosen one.
--
--   Assume now that $k$ is finite with $p^e$ elements. Let $\varphi$ be the Frobenius permutation of the base points (`descendedPointFrobeniusPermutation`) and $\beta$ the automorphism of $\operatorname{Spec}\bar k$ given by the Frobenius of $\bar k$ over $k$ (`pointFieldAutomorphism`).
--
--   - `underlying_frobenius`, `underlying_frobenius_pow`: the underlying morphism of $\varphi^r(x)$ is $(\beta^r)^{-1}$ followed by that of $x$.
--   - `geometricDeck_projection`: the deck transformation of $P_{\bar k}$ attached to $g\in\operatorname{Aut}(M)$ lies over the deck transformation of $P$.
--   - `underlying_mixed`: the underlying morphism of the image of a cover point $t$ under the permutation attached to $g$ and the $r$-th power of Frobenius is $(\beta^r)^{-1}$ followed by that of $t$ followed by the deck transformation of $g$.
--
--   **Formalization Note.** Schemes, $k$ and $M$ are in universe $0$; $\bar k$ is `AlgebraicClosure k`. The cardinality hypothesis is `Nat.card k = p ^ e`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite M]` is not a hypothesis of `coverPoints`, `basePointOf`; `[Finite k]` is not a hypothesis of `pointFieldAutomorphism`; `[CharP k p]` is not a hypothesis of `geometricDeck_projection`; `(he : Nat.card k = p ^ e)` is not a hypothesis of `pointFieldAutomorphism`, `geometricDeck_projection`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_56.hex_d4.Def_WeilConjectures_CurveTrace_LccGaloisAction
import Definitions.hex_b0.hex_9d.Def_WeilConjectures_CurveTrace_LccGaloisComponent
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_0a.hex_05.Def_WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
import Definitions.hex_f9.hex_2f.Def_WeilConjectures_CurveTrace_PerfectFinitePointMixedPermutation
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_74.hex_17.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutationPowers
import Definitions.hex_13.hex_e8.Def_WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameClass

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)

abbrev _root_.WeilConjectures.CurveTrace.FrameClass.basePoints := WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure k))))

abbrev _root_.WeilConjectures.CurveTrace.FrameClass.coverPoints := WeilConjectures.CurveTrace.FrameClass.basePoints (R.P.hom ≫ c)

abbrev _root_.WeilConjectures.CurveTrace.FrameClass.underlying (x : WeilConjectures.CurveTrace.FrameClass.basePoints c) := x.val ≫ pullback.fst c (WeilConjectures.Etale.toBase k)

theorem _root_.WeilConjectures.CurveTrace.FrameClass.underlying_over (x : WeilConjectures.CurveTrace.FrameClass.basePoints c) : WeilConjectures.CurveTrace.FrameClass.underlying c x ≫ c = WeilConjectures.Etale.toBase k := by
  rw [WeilConjectures.CurveTrace.FrameClass.underlying, Category.assoc, pullback.condition, ← Category.assoc, x.property, Category.id_comp]

def _root_.WeilConjectures.CurveTrace.FrameClass.basePointOf (t : WeilConjectures.CurveTrace.FrameClass.coverPoints c R) : WeilConjectures.CurveTrace.FrameClass.basePoints c :=
  ⟨pullback.lift (WeilConjectures.CurveTrace.FrameClass.underlying (R.P.hom ≫ c) t ≫ R.P.hom) (𝟙 _)
    (by rw [Category.assoc, WeilConjectures.CurveTrace.FrameClass.underlying_over, Category.id_comp]), by simp [WeilConjectures.Etale.geomToSpec]⟩

@[simp] theorem _root_.WeilConjectures.CurveTrace.FrameClass.basePointOf_underlying (t : WeilConjectures.CurveTrace.FrameClass.coverPoints c R) :
    WeilConjectures.CurveTrace.FrameClass.underlying c (WeilConjectures.CurveTrace.FrameClass.basePointOf c R t) = WeilConjectures.CurveTrace.FrameClass.underlying (R.P.hom ≫ c) t ≫ R.P.hom := by
  simp [WeilConjectures.CurveTrace.FrameClass.underlying, WeilConjectures.CurveTrace.FrameClass.basePointOf]


def _root_.WeilConjectures.CurveTrace.FrameClass.totalPointEquiv : WeilConjectures.CurveTrace.FrameClass.coverPoints c R ≃ Σ x : WeilConjectures.CurveTrace.FrameClass.basePoints c, WeilConjectures.Etale.FibPt R.P.hom (WeilConjectures.CurveTrace.FrameClass.underlying c x) where
  toFun t := ⟨WeilConjectures.CurveTrace.FrameClass.basePointOf c R t, ⟨WeilConjectures.CurveTrace.FrameClass.underlying (R.P.hom ≫ c) t, (WeilConjectures.CurveTrace.FrameClass.basePointOf_underlying c R t).symm⟩⟩
  invFun z := ⟨pullback.lift z.2.val (𝟙 _) (by
    rw [← Category.assoc, z.2.property, WeilConjectures.CurveTrace.FrameClass.underlying_over, Category.id_comp]), by simp [WeilConjectures.Etale.geomToSpec]⟩
  left_inv t := by
    apply Subtype.ext
    apply pullback.hom_ext
    · simp [WeilConjectures.CurveTrace.FrameClass.underlying]
    · simpa [WeilConjectures.Etale.geomToSpec] using t.property.symm
  right_inv z := by
    rcases z with ⟨x, t⟩
    have hx : WeilConjectures.CurveTrace.FrameClass.basePointOf c R
        ⟨pullback.lift t.val (𝟙 _) (by rw [← Category.assoc, t.property, WeilConjectures.CurveTrace.FrameClass.underlying_over, Category.id_comp]),
          by simp [WeilConjectures.Etale.geomToSpec]⟩ = x := by
      apply Subtype.ext
      apply pullback.hom_ext
      · simpa [WeilConjectures.CurveTrace.FrameClass.basePointOf, WeilConjectures.CurveTrace.FrameClass.underlying] using t.property
      · simpa [WeilConjectures.CurveTrace.FrameClass.basePointOf, WeilConjectures.Etale.geomToSpec] using x.property.symm
    apply Sigma.ext hx
    apply (Subtype.heq_iff_coe_eq (fun f => by dsimp only; rw [hx])).mpr
    simp [WeilConjectures.CurveTrace.FrameClass.underlying]


theorem _root_.WeilConjectures.CurveTrace.FrameClass.fibre_nonempty (x : WeilConjectures.CurveTrace.FrameClass.basePoints c) : Nonempty (WeilConjectures.Etale.FibPt R.P.hom (WeilConjectures.CurveTrace.FrameClass.underlying c x)) := by
  have : AlgebraicGeometry.Etale R.P.hom := R.etale
  obtain ⟨y, hy⟩ := R.surjective.surj (WeilConjectures.CurveTrace.FrameClass.underlying c x default)
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed R.P.hom (WeilConjectures.CurveTrace.FrameClass.underlying c x) y hy
  exact ⟨⟨l, hl⟩⟩

def _root_.WeilConjectures.CurveTrace.FrameClass.chosenLift (x : WeilConjectures.CurveTrace.FrameClass.basePoints c) : WeilConjectures.Etale.FibPt R.P.hom (WeilConjectures.CurveTrace.FrameClass.underlying c x) :=
  (WeilConjectures.CurveTrace.FrameClass.fibre_nonempty c R x).some

theorem _root_.WeilConjectures.CurveTrace.FrameClass.underlying_injective : Function.Injective (WeilConjectures.CurveTrace.FrameClass.underlying c) := by
  intro x y h
  apply Subtype.ext
  apply pullback.hom_ext
  · exact h
  · exact x.property.trans y.property.symm

variable [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (he : Nat.card k = p ^ e)


theorem _root_.WeilConjectures.CurveTrace.FrameClass.underlying_frobenius (x : WeilConjectures.CurveTrace.FrameClass.basePoints c) :
    WeilConjectures.CurveTrace.FrameClass.underlying c (WeilConjectures.CurveTrace.descendedPointFrobeniusPermutation p c e he x) =
      (WeilConjectures.CurveTrace.descendedPointFieldIso (k := k) p e).inv ≫ WeilConjectures.CurveTrace.FrameClass.underlying c x := by
  change ((WeilConjectures.CurveTrace.descendedPointFieldIso (k := k) p e).inv ≫
    (x.val ≫ inv (WeilConjectures.Etale.tauSigma p c))) ≫ pullback.fst c (WeilConjectures.Etale.toBase k) = _
  rw [Category.assoc, Category.assoc, WeilConjectures.CurveTrace.inverseTau_comp_projection]

def _root_.WeilConjectures.CurveTrace.FrameClass.pointFieldAutomorphism : Aut (Spec (.of (AlgebraicClosure k))) :=
  WeilConjectures.CurveTrace.descendedPointFieldIso (k := k) p e

theorem _root_.WeilConjectures.CurveTrace.FrameClass.underlying_frobenius_pow (r : ℕ) (x : WeilConjectures.CurveTrace.FrameClass.basePoints c) :
    WeilConjectures.CurveTrace.FrameClass.underlying c ((WeilConjectures.CurveTrace.descendedPointFrobeniusPermutation p c e he ^ r) x) =
      (WeilConjectures.CurveTrace.FrameClass.pointFieldAutomorphism (k := k) p e ^ r).inv ≫ WeilConjectures.CurveTrace.FrameClass.underlying c x := by
  induction r generalizing x with
  | zero =>
    change WeilConjectures.CurveTrace.FrameClass.underlying c x = (𝟙 _) ≫ WeilConjectures.CurveTrace.FrameClass.underlying c x
    exact (Category.id_comp _).symm
  | succ r ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, WeilConjectures.CurveTrace.FrameClass.underlying_frobenius]
    change (WeilConjectures.CurveTrace.FrameClass.pointFieldAutomorphism (k := k) p e ^ r).inv ≫
      ((WeilConjectures.CurveTrace.FrameClass.pointFieldAutomorphism (k := k) p e).inv ≫ WeilConjectures.CurveTrace.FrameClass.underlying c x) =
      ((WeilConjectures.CurveTrace.FrameClass.pointFieldAutomorphism (k := k) p e ^ r) * WeilConjectures.CurveTrace.FrameClass.pointFieldAutomorphism (k := k) p e).inv ≫ WeilConjectures.CurveTrace.FrameClass.underlying c x
    simp only [Aut.Aut_mul_def, Iso.trans_inv, Category.assoc]


theorem _root_.WeilConjectures.CurveTrace.FrameClass.geometricDeck_projection (g : WeilConjectures.CurveTrace.FrameCover.Group M) :
    (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck c R g.toAdd).hom ≫
        pullback.fst (R.P.hom ≫ c) (WeilConjectures.Etale.toBase k) =
      pullback.fst (R.P.hom ≫ c) (WeilConjectures.Etale.toBase k) ≫ (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr g.toAdd).left := by
  simp [WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck, WeilConjectures.CurveTrace.ParallelComponents.frameDeckOver,
    Over.pullback]
  rfl


theorem _root_.WeilConjectures.CurveTrace.FrameClass.underlying_mixed (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) (t : WeilConjectures.CurveTrace.FrameClass.coverPoints c R) :
    WeilConjectures.CurveTrace.FrameClass.underlying (R.P.hom ≫ c) (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameMixedPoints c R p e he g.toAdd r t) =
      (WeilConjectures.CurveTrace.FrameClass.pointFieldAutomorphism (k := k) p e ^ r).inv ≫
        (WeilConjectures.CurveTrace.FrameClass.underlying (R.P.hom ≫ c) t ≫ (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr g.toAdd).left) := by
  rw [WeilConjectures.CurveTrace.ParallelComponents.geometricFrameMixedPoints, WeilConjectures.CurveTrace.finitePointPermutation_mul_pow_apply]
  change ((𝟙 _) ≫
    ((((WeilConjectures.CurveTrace.descendedPointFrobeniusPermutation p (R.P.hom ≫ c) e he) ^ r) t).val ≫
      (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck c R g.toAdd).hom)) ≫ _ = _
  rw [Category.id_comp, Category.assoc, WeilConjectures.CurveTrace.FrameClass.geometricDeck_projection, ← Category.assoc]
  change WeilConjectures.CurveTrace.FrameClass.underlying (R.P.hom ≫ c) ((WeilConjectures.CurveTrace.descendedPointFrobeniusPermutation p (R.P.hom ≫ c) e he ^ r) t) ≫
      (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr g.toAdd).left = _
  rw [WeilConjectures.CurveTrace.FrameClass.underlying_frobenius_pow, Category.assoc]
  change (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck c R g.toAdd).hom ≫
    WeilConjectures.Etale.geomToSpec (R.P.hom ≫ c) = WeilConjectures.Etale.geomToSpec (R.P.hom ≫ c) ≫ 𝟙 _
  rw [Category.comp_id]
  exact WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck_base c R g.toAdd

end WeilConjectures.CurveTrace.FrameClass

end


