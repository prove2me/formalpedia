-- Prove2me | Definitions.hex_df.hex_5c.Def_WeilConjectures_CurveTrace_LccFrameFibreFunctionals
-- name    : WeilConjectures_CurveTrace_LccFrameFibreFunctionals
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:48:37.323194+00:00
-- url     : https://prove2.me/theorems/df5cc968-5a85-594f-b07e-3836378e6bc5
-- title:
--   At a geometric point, the regular map of a finite frame cover attached to an additive map $\ell$, read at the identity automorphism, is $\ell$ applied to the coordinates of the germ
-- statement:
--   Let $X$ be a scheme, $L$ an abelian sheaf on its small étale site, $M$ a finite abelian group and $R$ a finite frame cover of $L$ with values in $M$, with total space $P$. Let $G$ be the group `FrameCover.Group M` of additive automorphisms of $M$. Let $\Omega$ be an algebraically closed field, $s\colon\operatorname{Spec}\Omega\to X$ a geometric point and $t$ a point of $P$ over $s$. The bijection `FrameFibre.pointEquiv R s t` identifies $G$ with the set of points of $P$ over $s$, and `FrameFibre.coordinates R s t A` identifies the stalk at $s$ of the regular sheaf with coefficients in an abelian group $A$ with the group of functions $G\to A$.
--
--   - `FiniteFrameCover.pointEquiv_one`: `pointEquiv` sends the identity element of $G$ to $t$.
--   - `FiniteFrameCover.regularFunctional_fibre`: for an abelian group $A$, an additive map $\ell\colon M\to A$ and a germ $v\in L_s$, the image of $v$ under the stalk at $s$ of the regular map `FrameCover.regularMap` attached to $\ell$, read through `coordinates`, takes at the identity element of $G$ the value $\ell(x)$, where $x\in M$ is the image of $v$ under `fibreCoordinates R s t`.
--   - `FiniteFrameCover.lccFrameFibreFunctionalsIsFinite`: a local instance, the projection $P\to X$ is finite.
--
--   **Formalization Note.** Schemes, $M$ and $\Omega$ are in universe $0$; $A$ is in universe $1$ and the coordinates of a germ live in a lift of $M$ to universe $1$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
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
import Mathlib.CategoryTheory.Adjunction.CompositionIso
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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_e5.hex_06.Def_WeilConjectures_CurveTrace_LccFrameFibreCoordinates
import Definitions.hex_2c.hex_79.Def_WeilConjectures_CurveTrace_LccFramePullbackCoordinates
import Definitions.hex_4c.hex_5e.Def_WeilConjectures_CurveTrace_LccFrameRegularMap
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_56.hex_d4.Def_WeilConjectures_CurveTrace_LccGaloisAction
import Definitions.hex_54.hex_9a.Def_WeilConjectures_CurveTrace_PerfectFrameFibreCoordinates
import Definitions.hex_a5.hex_b8.Def_WeilConjectures_CurveTrace_PerfectFrameFibreCoordinatesHeavy
import Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction
import Definitions.hex_9e.hex_ee.Def_WeilConjectures_CurveTrace_PerfectRegularFibresHeavy
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_dd.hex_20.Def_WeilConjectures_Etale_ProLimitSep
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_a8.hex_0e.Def_WeilConjectures_TraceFormula_FinitenessCoverConv
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.FiniteFrameCover

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) (t : WeilConjectures.Etale.FibPt R.P.hom s)

local instance _root_.WeilConjectures.CurveTrace.FiniteFrameCover.lccFrameFibreFunctionalsIsFinite : IsFinite R.P.hom := R.finite_projection

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.pointEquiv_one : WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t 1 = t := by
  apply Subtype.ext
  change t.val ≫ (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr (AddEquiv.refl M)).left = t.val
  rw [WeilConjectures.CurveTrace.FrameCover.deck_refl]
  rfl

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.regularFunctional_fibre (A : Ab.{1}) (ℓ : M →+ A) (v : WeilConjectures.CurveTrace.FiniteFrameCover.fibre (L := L) s) :
    WeilConjectures.CurveTrace.FrameFibre.coordinates R s t A
      ((Scheme.pointSmallEtale s).sheafFiber.map (WeilConjectures.CurveTrace.FrameCover.regularMap R.toRelRepr A ℓ) v) 1 =
        ℓ (WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates R s t v).down := by
  change WeilConjectures.CurveTrace.GaloisPush.regularFibreEquiv R.P s A
    ((Scheme.pointSmallEtale s).sheafFiber.map (WeilConjectures.CurveTrace.FrameCover.regularMap R.toRelRepr A ℓ) v)
      (WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t 1) = _
  rw [WeilConjectures.CurveTrace.FiniteFrameCover.pointEquiv_one R s t]
  obtain ⟨V, x, v, rfl⟩ := (Scheme.pointSmallEtale s).toPresheafFiber_jointly_surjective v
  let f := WeilConjectures.CurveTrace.FrameCover.regularMap R.toRelRepr A ℓ
  have h := congrArg (fun k => k.hom v)
    ((Scheme.pointSmallEtale s).toPresheafFiber_naturality f.hom V x)
  change (Scheme.pointSmallEtale s).sheafFiber.map f
      ((Scheme.pointSmallEtale s).toPresheafFiber V x L.obj v) =
    (Scheme.pointSmallEtale s).toPresheafFiber V x
      (WeilConjectures.CurveTrace.GaloisPush.regularSheaf R.P A).obj (f.hom.app (op V) v) at h
  exact (congrArg (fun a => WeilConjectures.CurveTrace.GaloisPush.regularFibreEquiv R.P s A a t) h).trans
    ((WeilConjectures.CurveTrace.GaloisPush.regularFibreEquiv_germ R.P s A V x (f.hom.app (op V) v) t).trans
      (congrArg (fun a : WeilConjectures.TraceFormula.Finiteness.abOf M => ℓ a.down) (WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates_germ R s t V x v).symm))

end WeilConjectures.CurveTrace.FiniteFrameCover

end


