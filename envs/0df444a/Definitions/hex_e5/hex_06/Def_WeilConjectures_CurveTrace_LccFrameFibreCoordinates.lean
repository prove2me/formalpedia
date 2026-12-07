-- Prove2me | Definitions.hex_e5.hex_06.Def_WeilConjectures_CurveTrace_LccFrameFibreCoordinates
-- name    : WeilConjectures_CurveTrace_LccFrameFibreCoordinates
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:23:37.768933+00:00
-- url     : https://prove2.me/theorems/e506346e-2c4c-5ffe-9689-1f524e5b54da
-- title:
--   The stalk of a sheaf with a finite frame cover at a geometric point is identified with the coefficient group by a point of the cover
-- statement:
--   Let $X$ be a scheme, $L$ an abelian sheaf on its small étale site, $M$ an abelian group, $R$ a finite frame cover of $L$ with values in $M$ with total space $P$ and frame $z\colon M\to L(P)$, $\Omega$ an algebraically closed field, $s\colon\operatorname{Spec}\Omega\to X$ a geometric point and $t$ a point of $P$ over $s$.
--
--   - `FiniteFrameCover.fibre`: the stalk $L_s$ (an abbreviation).
--   - `FiniteFrameCover.fibreCoordinates`: the additive map $L_s\to M$ reading the coordinates of a germ at the point $t$.
--   - `FiniteFrameCover.fibreCoordinates_germ`: its value on the germ of a section $v$ over $V$ at a lift $x$ of $s$ is the value of the pulled coordinates of $v$ at the point of $V\times_XP$ determined by $x$ and $t$.
--   - `FiniteFrameCover.framePoint`, `FiniteFrameCover.pulledPoint`: the lift of $s$ to $P$ given by $t$, and the lift of $s$ to $V\times_XP$ given by a lift $x$ to $V$ and by $t$; `pulledPoint_base`, `pulledPoint_frame` give its images in $V$ and in $P$.
--   - `FiniteFrameCover.fibreFromCoordinates`: the additive map $M\to L_s$ sending $m$ to the germ of $z(m)$ at $t$; `fibreFrom_coordinates`: it is a left inverse of `fibreCoordinates`.
--   - `FiniteFrameCover.nativeFibreEquiv`: an additive isomorphism $L_s\cong M$ obtained from the trivialization of $L$ on $P$.
--   - `FiniteFrameCover.fibreCoordinates_bijective`, `FiniteFrameCover.fibreEquiv`: if $M$ is finite, `fibreCoordinates` is bijective, giving an additive isomorphism $L_s\cong M$.
--
--   **Formalization Note.** Schemes, $M$, $\Omega$ are in universe $0$; $M$ appears as the abelian group `abOf M` in universe $1$. The file does not state that `nativeFibreEquiv` and `fibreEquiv` coincide. The file also declares the local instance `lccFrameFibreCoordinatesIsFinite`, not named above.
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
import Definitions.hex_ec.hex_c1.Def_WeilConjectures_CurveTrace_LccFrameCoordinates
import Definitions.hex_99.hex_de.Def_WeilConjectures_CurveTrace_LccFrameGermCoordinates
import Definitions.hex_2c.hex_79.Def_WeilConjectures_CurveTrace_LccFramePullbackCoordinates
import Definitions.hex_4c.hex_5e.Def_WeilConjectures_CurveTrace_LccFrameRegularMap
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_97.hex_bc.Def_WeilConjectures_CurveTrace_PerfectConstantFibres
import Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction
import Definitions.hex_9e.hex_ee.Def_WeilConjectures_CurveTrace_PerfectRegularFibresHeavy
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_dd.hex_20.Def_WeilConjectures_Etale_ProLimitSep
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_fa.hex_fc.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivialization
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
  {M : Type} [AddCommGroup M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) (t : WeilConjectures.Etale.FibPt R.P.hom s)

local instance _root_.WeilConjectures.CurveTrace.FiniteFrameCover.lccFrameFibreCoordinatesIsFinite : IsFinite R.P.hom := R.finite_projection

abbrev _root_.WeilConjectures.CurveTrace.FiniteFrameCover.fibre := (Scheme.pointSmallEtale s).sheafFiber.obj L

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates : WeilConjectures.CurveTrace.FiniteFrameCover.fibre (L := L) s →+ WeilConjectures.TraceFormula.Finiteness.abOf M :=
  (Pi.evalAddMonoidHom (fun _ : WeilConjectures.Etale.FibPt R.P.hom s => WeilConjectures.TraceFormula.Finiteness.abOf M) t).comp
    ((WeilConjectures.CurveTrace.GaloisPush.regularFibreEquiv R.P s (WeilConjectures.TraceFormula.Finiteness.abOf M)).toAddMonoidHom.comp
      ((Scheme.pointSmallEtale s).sheafFiber.map
        (WeilConjectures.CurveTrace.FrameCover.regularMap R.toRelRepr (WeilConjectures.TraceFormula.Finiteness.abOf M) AddEquiv.ulift.symm.toAddMonoidHom)).hom)

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates_germ (V : X.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (v : WeilConjectures.TraceFormula.Finiteness.Γs L V) :
    WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates R s t ((Scheme.pointSmallEtale s).toPresheafFiber V x L.obj v) =
      ULift.up (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R.toRelRepr V v
        ((WeilConjectures.Etale.fibLift R.P.hom s x.left (Over.w x) t) (default : Spec (.of Ω)))) := by
  let f := WeilConjectures.CurveTrace.FrameCover.regularMap R.toRelRepr (WeilConjectures.TraceFormula.Finiteness.abOf M) AddEquiv.ulift.symm.toAddMonoidHom
  have h := congrArg (fun k => k.hom v)
    ((Scheme.pointSmallEtale s).toPresheafFiber_naturality f.hom V x)
  change (Scheme.pointSmallEtale s).sheafFiber.map f
      ((Scheme.pointSmallEtale s).toPresheafFiber V x L.obj v) =
    (Scheme.pointSmallEtale s).toPresheafFiber V x
      (WeilConjectures.CurveTrace.GaloisPush.regularSheaf R.P (WeilConjectures.TraceFormula.Finiteness.abOf M)).obj (f.hom.app (op V) v) at h
  change WeilConjectures.CurveTrace.GaloisPush.regularFibreEquiv R.P s (WeilConjectures.TraceFormula.Finiteness.abOf M)
    ((Scheme.pointSmallEtale s).sheafFiber.map f
      ((Scheme.pointSmallEtale s).toPresheafFiber V x L.obj v)) t = _
  rw [h, WeilConjectures.CurveTrace.GaloisPush.regularFibreEquiv_germ]
  rfl

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.framePoint : (Scheme.pointSmallEtale s).fiber.obj R.P := Over.homMk t.val t.property

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.fibreFromCoordinates : WeilConjectures.TraceFormula.Finiteness.abOf M →+ WeilConjectures.CurveTrace.FiniteFrameCover.fibre (L := L) s :=
  ((Scheme.pointSmallEtale s).toPresheafFiber R.P (WeilConjectures.CurveTrace.FiniteFrameCover.framePoint R s t) L.obj).hom.comp
    (R.z.comp AddEquiv.ulift.toAddMonoidHom)

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.pulledPoint (V : X.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale s).fiber.obj (WeilConjectures.CurveTrace.FrameCover.pullObject R.toRelRepr V) :=
  Over.homMk (WeilConjectures.Etale.fibLift R.P.hom s x.left (Over.w x) t) (by
    change WeilConjectures.Etale.fibLift R.P.hom s x.left (Over.w x) t ≫
      (pullback.snd V.hom R.P.hom ≫ R.P.hom) = s
    rw [← Category.assoc, WeilConjectures.Etale.fibLift_snd]
    exact t.property)

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.pulledPoint_base (V : X.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale s).fiber.map (WeilConjectures.CurveTrace.FrameCover.pullToBase R.toRelRepr V)
      (WeilConjectures.CurveTrace.FiniteFrameCover.pulledPoint R s t V x) = x := by
  apply Over.OverMorphism.ext
  exact WeilConjectures.Etale.fibLift_fst R.P.hom s x.left (Over.w x) t

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.pulledPoint_frame (V : X.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale s).fiber.map (WeilConjectures.CurveTrace.FrameCover.pullToFrame R.toRelRepr V)
      (WeilConjectures.CurveTrace.FiniteFrameCover.pulledPoint R s t V x) = WeilConjectures.CurveTrace.FiniteFrameCover.framePoint R s t := by
  apply Over.OverMorphism.ext
  exact WeilConjectures.Etale.fibLift_snd R.P.hom s x.left (Over.w x) t

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.fibreFrom_coordinates (v : WeilConjectures.CurveTrace.FiniteFrameCover.fibre (L := L) s) :
    WeilConjectures.CurveTrace.FiniteFrameCover.fibreFromCoordinates R s t (WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates R s t v) = v := by
  obtain ⟨V, x, v, rfl⟩ := (Scheme.pointSmallEtale s).toPresheafFiber_jointly_surjective v
  have h := WeilConjectures.CurveTrace.FrameCover.germ_coordinates s R.toRelRepr (WeilConjectures.CurveTrace.FiniteFrameCover.pulledPoint R s t V x)
    (WeilConjectures.CurveTrace.FrameCover.pullToFrame R.toRelRepr V)
    (L.obj.map (WeilConjectures.CurveTrace.FrameCover.pullToBase R.toRelRepr V).op v)
  rw [WeilConjectures.CurveTrace.FiniteFrameCover.pulledPoint_frame] at h
  have hb := (Scheme.pointSmallEtale s).toPresheafFiber_w_apply
    (WeilConjectures.CurveTrace.FrameCover.pullToBase R.toRelRepr V) (WeilConjectures.CurveTrace.FiniteFrameCover.pulledPoint R s t V x) L.obj v
  rw [WeilConjectures.CurveTrace.FiniteFrameCover.pulledPoint_base] at hb
  exact (congrArg (WeilConjectures.CurveTrace.FiniteFrameCover.fibreFromCoordinates R s t) (WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates_germ R s t V x v)).trans
    (h.symm.trans hb)


def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.nativeFibreEquiv : WeilConjectures.CurveTrace.FiniteFrameCover.fibre (L := L) s ≃+ WeilConjectures.TraceFormula.Finiteness.abOf M := by
  let e := ((WeilConjectures.Etale.sheafFiberPullbackIso R.P.hom t.val).app L) ≪≫
    (Scheme.pointSmallEtale t.val).sheafFiber.mapIso R.trivialization ≪≫
      WeilConjectures.CurveTrace.ConstantFibres.sheafIso (Scheme.pointSmallEtale t.val) (WeilConjectures.TraceFormula.Finiteness.abOf M)
  exact Eq.ndrec (motive := fun p => WeilConjectures.CurveTrace.FiniteFrameCover.fibre (L := L) p ≃+ WeilConjectures.TraceFormula.Finiteness.abOf M)
    e.addCommGroupIsoToAddEquiv t.property

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates_bijective [Finite M] : Function.Bijective (WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates R s t) := by
  have hi : Function.Injective (WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates R s t) :=
    Function.LeftInverse.injective (WeilConjectures.CurveTrace.FiniteFrameCover.fibreFrom_coordinates R s t)
  refine ⟨hi, ?_⟩
  let e := WeilConjectures.CurveTrace.FiniteFrameCover.nativeFibreEquiv R s t
  have h := Finite.surjective_of_injective (hi.comp e.symm.injective)
  intro m
  obtain ⟨a, ha⟩ := h m
  exact ⟨e.symm a, ha⟩

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.fibreEquiv [Finite M] : WeilConjectures.CurveTrace.FiniteFrameCover.fibre (L := L) s ≃+ WeilConjectures.TraceFormula.Finiteness.abOf M :=
  AddEquiv.ofBijective (WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates R s t) (WeilConjectures.CurveTrace.FiniteFrameCover.fibreCoordinates_bijective R s t)

end WeilConjectures.CurveTrace.FiniteFrameCover

end


