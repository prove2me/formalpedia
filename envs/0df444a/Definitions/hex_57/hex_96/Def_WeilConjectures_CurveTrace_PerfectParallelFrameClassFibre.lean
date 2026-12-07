-- Prove2me | Definitions.hex_57.hex_96.Def_WeilConjectures_CurveTrace_PerfectParallelFrameClassFibre
-- name    : WeilConjectures_CurveTrace_PerfectParallelFrameClassFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:21.589983+00:00
-- url     : https://prove2.me/theorems/579690e0-b4b1-5b91-82d8-a82604e8e059
-- title:
--   The action of an automorphism of a geometric point on the fibre of a frame cover, in group coordinates
-- statement:
--   Let $X$ be a scheme, $L$ an abelian sheaf on its small étale site, $M$ a finite abelian group and $R$ a finite frame cover of $L$ with values in $M$, with total space $P\to X$. Let $G=\operatorname{Aut}(M)$, acting on $P$ by deck transformations. Let $s\colon\operatorname{Spec}\Omega\to X$ be a point with values in a field $\Omega$ and $\alpha$ an automorphism of $\operatorname{Spec}\Omega$ with $\alpha\,;s=s$. The fibre $P_s$ is the set of points of $P$ over $s$; a point $t\in P_s$ gives a bijection $\mathrm{pt}_t\colon G\simeq P_s$ (`FrameFibre.pointEquiv`).
--
--   - `fibreFrobenius`: the map $P_s\to P_s$, $t\mapsto\alpha\,;t$.
--   - `displacement`: for $t\in P_s$, the element $d_t\in G$ with $\mathrm{pt}_t(d_t)=\alpha\,;t$; `displacement_spec` states this equation.
--   - `pointEquiv_mul`: $\mathrm{pt}_t(ab)$ is $\mathrm{pt}_t(a)$ followed by the deck transformation of $b$.
--   - `frobenius_coordinates`: $\alpha\,;\mathrm{pt}_t(h)=\mathrm{pt}_t(d_t\,h)$.
--   - `fibreMixed`: for $g\in G$, the map $P_s\to P_s$ sending $t$ to $\alpha\,;t$ followed by the deck transformation of $g$.
--   - `mixed_coordinates`: `fibreMixed g` sends $\mathrm{pt}_t(h)$ to $\mathrm{pt}_t(d_t\,h\,g)$.
--   - `mixed_fixed_iff`: $\mathrm{pt}_t(h)$ is fixed by `fibreMixed g` if and only if $d_t=h\,g^{-1}h^{-1}$.
--
--   Here $u\,;v$ denotes $u$ followed by $v$.
--
--   **Formalization Note.** Schemes, $M$ and $\Omega$ are in universe $0$; $\Omega$ is any field. $G$ is the multiplicative group `Multiplicative (AddAut M)`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite M]` is not a hypothesis of `fibreFrobenius`, `fibreMixed`; `(hs : α.hom ≫ s = s)` is not a hypothesis of `pointEquiv_mul`.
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
import Mathlib.GroupTheory.QuotientGroup.Basic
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
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_56.hex_d4.Def_WeilConjectures_CurveTrace_LccGaloisAction
import Definitions.hex_54.hex_9a.Def_WeilConjectures_CurveTrace_PerfectFrameFibreCoordinates
import Definitions.hex_d7.hex_d4.Def_WeilConjectures_CurveTrace_PerfectRegularFibres
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameClass

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ X)
  (α : Aut (Spec (.of Ω))) (hs : α.hom ≫ s = s)

def _root_.WeilConjectures.CurveTrace.FrameClass.fibreFrobenius (t : WeilConjectures.Etale.FibPt R.P.hom s) : WeilConjectures.Etale.FibPt R.P.hom s :=
  ⟨α.hom ≫ t.val, by rw [Category.assoc, t.property, hs]⟩

def _root_.WeilConjectures.CurveTrace.FrameClass.displacement (t : WeilConjectures.Etale.FibPt R.P.hom s) : WeilConjectures.CurveTrace.FrameCover.Group M :=
  (WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t).symm (WeilConjectures.CurveTrace.FrameClass.fibreFrobenius R s α hs t)

@[simp] theorem _root_.WeilConjectures.CurveTrace.FrameClass.displacement_spec (t : WeilConjectures.Etale.FibPt R.P.hom s) :
    (WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t (WeilConjectures.CurveTrace.FrameClass.displacement R s α hs t)).val = α.hom ≫ t.val :=
  congrArg Subtype.val ((WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t).apply_symm_apply _)

theorem _root_.WeilConjectures.CurveTrace.FrameClass.pointEquiv_mul (t : WeilConjectures.Etale.FibPt R.P.hom s) (a b : WeilConjectures.CurveTrace.FrameCover.Group M) :
    (WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t (a * b)).val =
      (WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t a).val ≫ (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr b.toAdd).left :=
  (congrArg Subtype.val (WeilConjectures.CurveTrace.FrameFibre.pointEquiv_post R s t b a)).symm

theorem _root_.WeilConjectures.CurveTrace.FrameClass.frobenius_coordinates (t : WeilConjectures.Etale.FibPt R.P.hom s) (h : WeilConjectures.CurveTrace.FrameCover.Group M) :
    WeilConjectures.CurveTrace.FrameClass.fibreFrobenius R s α hs (WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t h) =
      WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t (WeilConjectures.CurveTrace.FrameClass.displacement R s α hs t * h) := by
  apply Subtype.ext
  rw [WeilConjectures.CurveTrace.FrameClass.pointEquiv_mul, WeilConjectures.CurveTrace.FrameClass.displacement_spec]
  exact (Category.assoc _ _ _).symm

def _root_.WeilConjectures.CurveTrace.FrameClass.fibreMixed (g : WeilConjectures.CurveTrace.FrameCover.Group M) (t : WeilConjectures.Etale.FibPt R.P.hom s) : WeilConjectures.Etale.FibPt R.P.hom s :=
  WeilConjectures.CurveTrace.GaloisPush.postDeck R.P s (WeilConjectures.CurveTrace.FrameCover.deckIso R.toRelRepr g.toAdd)
    (WeilConjectures.CurveTrace.FrameClass.fibreFrobenius R s α hs t)

theorem _root_.WeilConjectures.CurveTrace.FrameClass.mixed_coordinates (g : WeilConjectures.CurveTrace.FrameCover.Group M) (t : WeilConjectures.Etale.FibPt R.P.hom s)
    (h : WeilConjectures.CurveTrace.FrameCover.Group M) :
    WeilConjectures.CurveTrace.FrameClass.fibreMixed R s α hs g (WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t h) =
      WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t (WeilConjectures.CurveTrace.FrameClass.displacement R s α hs t * h * g) := by
  rw [WeilConjectures.CurveTrace.FrameClass.fibreMixed, WeilConjectures.CurveTrace.FrameClass.frobenius_coordinates, WeilConjectures.CurveTrace.FrameFibre.pointEquiv_post]

theorem _root_.WeilConjectures.CurveTrace.FrameClass.mixed_fixed_iff (g : WeilConjectures.CurveTrace.FrameCover.Group M) (t : WeilConjectures.Etale.FibPt R.P.hom s)
    (h : WeilConjectures.CurveTrace.FrameCover.Group M) :
    WeilConjectures.CurveTrace.FrameClass.fibreMixed R s α hs g (WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t h) = WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t h ↔
      WeilConjectures.CurveTrace.FrameClass.displacement R s α hs t = h * g⁻¹ * h⁻¹ := by
  rw [WeilConjectures.CurveTrace.FrameClass.mixed_coordinates, (WeilConjectures.CurveTrace.FrameFibre.pointEquiv R s t).injective.eq_iff]
  constructor
  · intro H
    calc
      WeilConjectures.CurveTrace.FrameClass.displacement R s α hs t = (WeilConjectures.CurveTrace.FrameClass.displacement R s α hs t * h * g) * g⁻¹ * h⁻¹ := by simp [mul_assoc]
      _ = h * g⁻¹ * h⁻¹ := by rw [H]
  · intro H
    rw [H]
    simp [mul_assoc]

end WeilConjectures.CurveTrace.FrameClass

end


