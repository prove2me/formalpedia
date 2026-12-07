-- Prove2me | Definitions.hex_2a.hex_d1.Def_WeilConjectures_CurveTrace_PerfectClosedConstantUnit
-- name    : WeilConjectures_CurveTrace_PerfectClosedConstantUnit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:05.190485+00:00
-- url     : https://prove2.me/theorems/2ad1914e-0578-5115-8ebd-d0338d55820e
-- title:
--   The canonical map from a constant sheaf to the pushforward of the constant sheaf of a closed subscheme, on sections and under a pair of automorphisms
-- statement:
--   Let $i\colon Z\to X$ be a morphism of schemes and $A$ an abelian group; sheaves are abelian sheaves on small étale sites.
--
--   - `closedConstantUnit`: the map $\underline A_X\to i_*\underline A_Z$ obtained from the unit of $(i^*,i_*)$ and $i^*\underline A_X\cong\underline A_Z$.
--   - `closedConstantUnit_sections`: on global sections it is pullback of sections of the constant sheaf along $i$ followed by the identification $\Gamma(Z,\underline A)\cong\Gamma(X,i_*\underline A)$.
--
--   Assume $i$ is a closed immersion and let $f$, $z$ be automorphisms of $X$, $Z$ with $z\,;i=i\,;f$.
--
--   - `closedConstantUnit_coefficient_square`: $f^*$ of the map above followed by the isomorphism $f^*i_*\underline A_Z\cong i_*\underline A_Z$ equals $f^*\underline A_X\cong\underline A_X$ followed by the map above.
--   - `closedConstantUnit_sections_intertwine`: on global sections, the map above intertwines pullback of sections of $\underline A_X$ along $f$ with pullback along $f$ followed by that isomorphism on $i_*\underline A_Z$.
--
--   **Formalization Note.** Schemes are in universe $0$, $A$ in universe $1$.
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
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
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
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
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
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_bf.hex_a3.Def_WeilConjectures_CurveTrace_PerfectClosedSemilinearSections
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_4a.hex_f0.Def_WeilConjectures_CurveTrace_PerfectConstantSectionsFunctoriality
import Definitions.hex_cb.hex_fb.Def_WeilConjectures_CurveTrace_PerfectConstantSectionsFunctorialityComplement
import Definitions.hex_58.hex_72.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackAcyclic
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Definitions.hex_7b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectSectionsConstantDetection
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} (i : Z ⟶ X) (A : Ab.{1})

def _root_.WeilConjectures.CurveTrace.closedConstantUnit : WeilConjectures.Etale.const X A ⟶ (FiniteFields.Etale.smallEtalePushforward i).obj (WeilConjectures.Etale.const Z A) :=
  (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction i).unit.app (WeilConjectures.Etale.const X A) ≫
    (FiniteFields.Etale.smallEtalePushforward i).map (WeilConjectures.Etale.constIso i A).hom

theorem _root_.WeilConjectures.CurveTrace.closedConstantUnit_sections :
    WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map (WeilConjectures.CurveTrace.closedConstantUnit i A) =
      WeilConjectures.CurveTrace.constantSectionsPullback i A ≫ (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso i (WeilConjectures.Etale.const Z A)).hom := by
  have h := congrArg (fun v => v ≫ WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map
    ((FiniteFields.Etale.smallEtalePushforward i).map (WeilConjectures.Etale.constIso i A).hom))
    (WeilConjectures.CurveTrace.globalSections_pushforward_unit_square (WeilConjectures.Etale.const X A) i)
  have hn := congrArg (fun v => (WeilConjectures.CurveTrace.Godement.sectionsPullback i).app (WeilConjectures.Etale.const X A) ≫ v)
    (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso_naturality i (WeilConjectures.Etale.constIso i A).hom).symm
  simp only [Category.assoc] at h
  simpa only [WeilConjectures.CurveTrace.closedConstantUnit, Functor.map_comp, WeilConjectures.CurveTrace.constantSectionsPullback, Category.assoc] using h.trans hn

variable [IsClosedImmersion i] (f : Aut X) (z : Aut Z) (hz : z.hom ≫ i = i ≫ f.hom)

include hz in
theorem _root_.WeilConjectures.CurveTrace.closedConstantUnit_sections_intertwine :
    WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map (WeilConjectures.CurveTrace.closedConstantUnit i A) ≫
      (WeilConjectures.CurveTrace.Godement.sectionsPullback f.hom).app ((FiniteFields.Etale.smallEtalePushforward i).obj (WeilConjectures.Etale.const Z A)) ≫
        WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map (WeilConjectures.CurveTrace.closedSemilinearConstantCoefficientIso i f z hz A).hom =
    WeilConjectures.CurveTrace.constantSectionsPullback f.hom A ≫ WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map (WeilConjectures.CurveTrace.closedConstantUnit i A) := by
  have h := congrArg (fun v => WeilConjectures.CurveTrace.constantSectionsPullback i A ≫ v)
    (WeilConjectures.CurveTrace.closedSemilinearConstantSections_square i f z hz A)
  have hc : WeilConjectures.CurveTrace.constantSectionsPullback i A ≫ WeilConjectures.CurveTrace.constantSectionsPullback z.hom A =
      WeilConjectures.CurveTrace.constantSectionsPullback f.hom A ≫ WeilConjectures.CurveTrace.constantSectionsPullback i A :=
    (WeilConjectures.CurveTrace.constantSectionsPullback_comp z.hom i A).trans
      ((congrArg (fun t => WeilConjectures.CurveTrace.constantSectionsPullback t A) hz).trans
        (WeilConjectures.CurveTrace.constantSectionsPullback_comp i f.hom A).symm)
  have hc' := congrArg (fun v => v ≫ (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso i (WeilConjectures.Etale.const Z A)).hom) hc
  simp only [Category.assoc] at h hc'
  have hs := h.trans hc'
  rw [WeilConjectures.CurveTrace.closedConstantUnit_sections]
  simpa only [WeilConjectures.CurveTrace.closedConstantUnit_sections, Category.assoc] using hs

include hz in
set_option maxHeartbeats 600000 in
theorem _root_.WeilConjectures.CurveTrace.closedConstantUnit_coefficient_square :
    (FiniteFields.Etale.smallEtalePullback f.hom).map (WeilConjectures.CurveTrace.closedConstantUnit i A) ≫
        (WeilConjectures.CurveTrace.closedSemilinearConstantCoefficientIso i f z hz A).hom =
      (WeilConjectures.Etale.constIso f.hom A).hom ≫ WeilConjectures.CurveTrace.closedConstantUnit i A := by
  have hn := congrArg (fun v => v ≫ WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map
    (WeilConjectures.CurveTrace.closedSemilinearConstantCoefficientIso i f z hz A).hom)
    ((WeilConjectures.CurveTrace.Godement.sectionsPullback f.hom).naturality (WeilConjectures.CurveTrace.closedConstantUnit i A))
  have hs := WeilConjectures.CurveTrace.closedConstantUnit_sections_intertwine i A f z hz
  simp only [Category.assoc] at hn
  have hm : WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map
        ((FiniteFields.Etale.smallEtalePullback f.hom).map (WeilConjectures.CurveTrace.closedConstantUnit i A) ≫
          (WeilConjectures.CurveTrace.closedSemilinearConstantCoefficientIso i f z hz A).hom) =
      WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map ((WeilConjectures.Etale.constIso f.hom A).hom ≫ WeilConjectures.CurveTrace.closedConstantUnit i A) := by
    apply (cancel_epi ((WeilConjectures.CurveTrace.Godement.sectionsPullback f.hom).app (WeilConjectures.Etale.const X A))).1
    simpa only [Functor.map_comp, Functor.comp_map, WeilConjectures.CurveTrace.constantSectionsPullback, Category.assoc] using hn.symm.trans hs
  apply (cancel_epi (WeilConjectures.Etale.constIso f.hom A).inv).1
  apply WeilConjectures.CurveTrace.constantHom_eq_of_sections_map_eq A _
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun v => WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map (WeilConjectures.Etale.constIso f.hom A).inv ≫ v) hm

end WeilConjectures.CurveTrace

end


