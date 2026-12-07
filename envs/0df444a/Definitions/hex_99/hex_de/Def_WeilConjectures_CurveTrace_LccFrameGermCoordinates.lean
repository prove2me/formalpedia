-- Prove2me | Definitions.hex_99.hex_de.Def_WeilConjectures_CurveTrace_LccFrameGermCoordinates
-- name    : WeilConjectures_CurveTrace_LccFrameGermCoordinates
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:43.239544+00:00
-- url     : https://prove2.me/theorems/99dea1d0-1c76-527b-b566-51e072a66b4a
-- title:
--   Germs at a geometric point of sections of a sheaf with a frame, in terms of their coordinates
-- statement:
--   Let $X$ be a scheme, $\Omega$ a separably closed field and $s\colon\operatorname{Spec}\Omega\to X$ a geometric point. For an étale $X$-scheme $V$, a lift of $s$ to $V$ is a point $x$ of the fibre of $V$ at $s$; a section $v\in L(V)$ of a sheaf $L$ has a germ at $(V,x)$ in the stalk $L_s$.
--
--   - `FrameCover.piecePoint`: for a lift $x$ of $s$ to $V$ and a locally constant function $c$ on $V$, the lift of $s$ to the open and closed piece of $V$ where $c$ takes the value $c(x)$.
--   - `FrameCover.piecePoint_map`: its image in $V$ is $x$.
--
--   Let $L$ be an abelian sheaf, $M$ an abelian group and $R$ a relative frame representation of $L$ with values in $M$ over an étale $U$, with $P\to U$ and frame $z\colon M\to L(P)$.
--
--   - `FrameCover.germ_Phi`: for $a\colon V\to P$ and a locally constant $c\colon V\to M$, the germ at $(V,x)$ of the section $\Phi_a(c)$ with coordinates $c$ equals the germ at $(P,a(x))$ of $z(c(x))$.
--   - `FrameCover.germ_coordinates`: for $v\in L(V)$, the germ of $v$ at $(V,x)$ equals the germ at $(P,a(x))$ of $z$ applied to the value at $x$ of the coordinates of $v$.
--
--   **Formalization Note.** Schemes, $\Omega$ and $M$ are in universe $0$. Germs are `toPresheafFiber` of the point of the small étale site attached to $s$; the value $c(x)$ is the value of $c$ at the image of the unique point of $\operatorname{Spec}\Omega$.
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_ec.hex_c1.Def_WeilConjectures_CurveTrace_LccFrameCoordinates
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.FrameCover

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

def _root_.WeilConjectures.CurveTrace.FrameCover.piecePoint {V : X.Etale} (x : (Scheme.pointSmallEtale s).fiber.obj V)
    {α : Type*} (c : LocallyConstant V.left α) :
    (Scheme.pointSmallEtale s).fiber.obj (WeilConjectures.TraceFormula.Finiteness.pcObj c (c (x.left (default : Spec (.of Ω))))) := by
  let m := c (x.left (default : Spec (.of Ω)))
  let V' := WeilConjectures.TraceFormula.Finiteness.pcObj c m
  let k : V' ⟶ V := WeilConjectures.TraceFormula.Finiteness.pcHom c m
  have hrange : Set.range (show Spec (.of Ω) ⟶ V.left from x.left) ⊆
      Set.range (WeilConjectures.TraceFormula.Finiteness.pcOpen c m).ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    change c (x.left p) = m
    rw [show p = (default : Spec (.of Ω)) from Subsingleton.elim _ _]
  let l : Spec (.of Ω) ⟶ V'.left := IsOpenImmersion.lift (WeilConjectures.TraceFormula.Finiteness.pcOpen c m).ι x.left hrange
  have hl : l ≫ k.left = x.left := IsOpenImmersion.lift_fac _ _ _
  exact Over.homMk l (by
    change l ≫ k.left ≫ V.hom = s
    rw [← Category.assoc, hl]
    exact Over.w x)

theorem _root_.WeilConjectures.CurveTrace.FrameCover.piecePoint_map {V : X.Etale} (x : (Scheme.pointSmallEtale s).fiber.obj V)
    {α : Type*} (c : LocallyConstant V.left α) :
    (Scheme.pointSmallEtale s).fiber.map
      (WeilConjectures.TraceFormula.Finiteness.pcHom c (c (x.left (default : Spec (.of Ω))))) (WeilConjectures.CurveTrace.FrameCover.piecePoint s x c) = x := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

variable {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X} {M : Type} [AddCommGroup M]
  {U : X.Etale} (R : WeilConjectures.TraceFormula.Finiteness.RelRepr L M U)

theorem _root_.WeilConjectures.CurveTrace.FrameCover.germ_Phi {V : X.Etale} (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (a : V ⟶ R.P) (c : LocallyConstant V.left M) :
    (Scheme.pointSmallEtale s).toPresheafFiber V x L.obj (WeilConjectures.TraceFormula.Finiteness.Phi R.z a c) =
      (Scheme.pointSmallEtale s).toPresheafFiber R.P
        ((Scheme.pointSmallEtale s).fiber.map a x) L.obj
        (R.z (c (x.left (default : Spec (.of Ω))))) := by
  let m := c (x.left (default : Spec (.of Ω)))
  let k := WeilConjectures.TraceFormula.Finiteness.pcHom c m
  let x' := WeilConjectures.CurveTrace.FrameCover.piecePoint s x c
  have hx' : (Scheme.pointSmallEtale s).fiber.map k x' = x := WeilConjectures.CurveTrace.FrameCover.piecePoint_map s x c
  have h := (Scheme.pointSmallEtale s).toPresheafFiber_w_apply k x' L.obj (WeilConjectures.TraceFormula.Finiteness.Phi R.z a c)
  rw [hx', WeilConjectures.TraceFormula.Finiteness.map_Phi R.z a c k m (WeilConjectures.TraceFormula.Finiteness.apply_pcHom c m)] at h
  rw [← h]
  have h' := (Scheme.pointSmallEtale s).toPresheafFiber_w_apply (k ≫ a) x' L.obj (R.z m)
  rw [Functor.map_comp] at h'
  simpa only [ConcreteCategory.comp_apply, hx'] using h'

theorem _root_.WeilConjectures.CurveTrace.FrameCover.germ_coordinates {V : X.Etale} (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (a : V ⟶ R.P) (v : WeilConjectures.TraceFormula.Finiteness.Γs L V) :
    (Scheme.pointSmallEtale s).toPresheafFiber V x L.obj v =
      (Scheme.pointSmallEtale s).toPresheafFiber R.P
        ((Scheme.pointSmallEtale s).fiber.map a x) L.obj
        (R.z (WeilConjectures.CurveTrace.FrameCover.coordinates R V a v (x.left (default : Spec (.of Ω))))) := by
  simpa only [WeilConjectures.CurveTrace.FrameCover.Phi_coordinates] using WeilConjectures.CurveTrace.FrameCover.germ_Phi s R x a (WeilConjectures.CurveTrace.FrameCover.coordinates R V a v)

end WeilConjectures.CurveTrace.FrameCover

end


