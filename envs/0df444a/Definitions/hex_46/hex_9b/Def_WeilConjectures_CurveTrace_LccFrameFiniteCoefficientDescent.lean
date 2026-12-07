-- Prove2me | Definitions.hex_46.hex_9b.Def_WeilConjectures_CurveTrace_LccFrameFiniteCoefficientDescent
-- name    : WeilConjectures_CurveTrace_LccFrameFiniteCoefficientDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:59:36.874036+00:00
-- url     : https://prove2.me/theorems/469b4fc2-77a1-5b09-8ee5-cefa9d0c7d8f
-- title:
--   For a finite frame cover of a sheaf killed by $n\neq0$ on a nonempty scheme, the sheaf is isomorphic to the sheaf of equivariant homomorphisms from its dual coefficient module into the regular sheaf
-- statement:
--   Let $X$ be a nonempty scheme, $L$ an abelian sheaf on its small étale site, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, and $n\ne0$ with $n\cdot\mathrm{id}_L=0$. Let $D$ be the dual coefficient module of $R$ (`dualCoefficient`), `homCoefficients R n hn` the sheaf of additive equivariant maps from $D$ to the regular sheaf of the cover, and `homDescentMap R n hn` the morphism from $L$ to it.
--
--   - `FiniteFrameCover.finiteBidualFibreEquiv`: a bijection between $M$ (lifted to universe $1$) and $\operatorname{Hom}_{\mathbb Z/n}(D,\mathbb Z/n)$, composed of the evaluation isomorphism of $M$ with its double dual and of the dual of `dualCoefficientEquiv`.
--   - `FiniteFrameCover.finiteHomDescent_fibre_bijective`: for every algebraically closed field $\Omega$ and every geometric point $s\colon\operatorname{Spec}\Omega\to X$, the map induced by `homDescentMap` on stalks at $s$ is bijective.
--   - `FiniteFrameCover.finiteHomDescent_isIso`: `homDescentMap R n hn` is an isomorphism.
--   - `FiniteFrameCover.finiteHomDescentIso`: the resulting isomorphism $L\cong$ `homCoefficients R n hn`.
--
--   **Formalization Note.** Schemes, $M$, $\Omega$ are in universe $0$. In `finiteBidualFibreEquiv` the $\mathbb Z/n$-module structure of $D$ is the one obtained from its structure over the group algebra.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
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
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_1b.hex_11.Def_WeilConjectures_CurveTrace_LccFrameBidual
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_b8.hex_30.Def_WeilConjectures_CurveTrace_LccFrameDualFunctionals
import Definitions.hex_e5.hex_06.Def_WeilConjectures_CurveTrace_LccFrameFibreCoordinates
import Definitions.hex_87.hex_22.Def_WeilConjectures_CurveTrace_LccFrameHomDescentMap
import Definitions.hex_c7.hex_c5.Def_WeilConjectures_CurveTrace_LccFrameHomFibreCoordinates
import Definitions.hex_09.hex_44.Def_WeilConjectures_CurveTrace_LccFrameHomFibreDescent
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_b4.hex_8e.Def_WeilConjectures_CurveTrace_PerfectCoefficientBidual
import Definitions.hex_a8.hex_d6.Def_WeilConjectures_CurveTrace_PerfectFiniteCoefficientReflexivity
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_a8.hex_0e.Def_WeilConjectures_TraceFormula_FinitenessCoverConv
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.FrameHomFibre.lccFrameHomFibreCoordinatesModule

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteFrameCover

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [Nonempty X] {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : n • 𝟙 L = 0)

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.finiteBidualFibreEquiv :
    letI : Module (ZMod n) (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn) := Module.compHom _
      (algebraMap (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n))
    ULift.{1} M ≃ (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn →ₗ[ZMod n] ULift.{1} (ZMod n)) := by
  letI := R.coefficientModule hn
  letI : Module.IsReflexive (ZMod n) M := WeilConjectures.CurveTrace.FiniteCoefficients.finite_reflexive n M
  letI : Module (ZMod n) (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn) := Module.compHom _
    (algebraMap (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n))
  exact (ULift.moduleEquiv : ULift.{1} M ≃ₗ[ZMod n] M).toEquiv.trans
    (((Module.evalEquiv (ZMod n) M).trans (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficientEquiv R n hn).dualMap).toEquiv.trans
      (WeilConjectures.CurveTrace.upTargetEquiv (ZMod n) (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn)))

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X)

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.finiteHomDescent_fibre_bijective :
    Function.Bijective ((Scheme.pointSmallEtale s).sheafFiber.map (WeilConjectures.CurveTrace.FiniteFrameCover.homDescentMap R n hn)) := by
  have : AlgebraicGeometry.Etale R.P.hom := R.etale
  obtain ⟨y, hy⟩ := R.surjective.surj (s (default : Spec (.of Ω)))
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed R.P.hom s y hy
  let t : WeilConjectures.Etale.FibPt R.P.hom s := ⟨l, hl⟩
  let e := (WeilConjectures.CurveTrace.FiniteFrameCover.fibreEquiv R s t).toEquiv.trans (WeilConjectures.CurveTrace.FiniteFrameCover.finiteBidualFibreEquiv R n hn)
  have he : ∀ v, WeilConjectures.CurveTrace.FrameHomFibre.equiv R s n t (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn)
      ((Scheme.pointSmallEtale s).sheafFiber.map (WeilConjectures.CurveTrace.FiniteFrameCover.homDescentMap R n hn) v) = e v := by
    intro v
    apply DFunLike.coe_injective
    funext q
    exact WeilConjectures.CurveTrace.FiniteFrameCover.homDescent_fibre_value R n hn s t v q
  constructor
  · intro a b hab
    apply e.injective
    rw [← he a, ← he b, hab]
  · intro b
    obtain ⟨a, ha⟩ := e.surjective (WeilConjectures.CurveTrace.FrameHomFibre.equiv R s n t (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn) b)
    refine ⟨a, (WeilConjectures.CurveTrace.FrameHomFibre.equiv R s n t (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn)).injective ?_⟩
    exact (he a).trans ha

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.finiteHomDescent_isIso : IsIso (WeilConjectures.CurveTrace.FiniteFrameCover.homDescentMap R n hn) := by
  have hP := WeilConjectures.Etale.isConservative_pointSmallEtale_ulift (fun x : X => WeilConjectures.Etale.algPt X x) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, WeilConjectures.Etale.algPt_default X x⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun x : X =>
      WeilConjectures.Etale.Point.ulift.{0, 1} (Scheme.pointSmallEtale (WeilConjectures.Etale.algPt X x)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map (WeilConjectures.CurveTrace.FiniteFrameCover.homDescentMap R n hn)) := by
    rintro ⟨_, ⟨x⟩⟩
    change IsIso ((WeilConjectures.Etale.Point.ulift.{0, 1} (Scheme.pointSmallEtale (WeilConjectures.Etale.algPt X x))).sheafFiber.map
      (WeilConjectures.CurveTrace.FiniteFrameCover.homDescentMap R n hn))
    rw [WeilConjectures.Etale.isIso_map_iff_of_iso (WeilConjectures.Etale.sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    exact WeilConjectures.CurveTrace.FiniteFrameCover.finiteHomDescent_fibre_bijective R n hn (WeilConjectures.Etale.algPt X x)
  exact (hP.jointlyReflectIsomorphisms Ab.{1}).isIso _

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.finiteHomDescentIso : L ≅ WeilConjectures.CurveTrace.FiniteFrameCover.homCoefficients R n hn := by
  letI := WeilConjectures.CurveTrace.FiniteFrameCover.finiteHomDescent_isIso R n hn
  exact asIso (WeilConjectures.CurveTrace.FiniteFrameCover.homDescentMap R n hn)

end WeilConjectures.CurveTrace.FiniteFrameCover

end


