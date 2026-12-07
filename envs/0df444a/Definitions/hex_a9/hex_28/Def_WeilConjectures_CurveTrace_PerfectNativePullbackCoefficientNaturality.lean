-- Prove2me | Definitions.hex_a9.hex_28.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficientNaturality
-- name    : WeilConjectures_CurveTrace_PerfectNativePullbackCoefficientNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:36:41.898486+00:00
-- url     : https://prove2.me/theorems/a9288278-219e-5f43-8d7c-452b941a4f43
-- title:
--   On derived global sections, pullback along an isomorphism of schemes followed by a coefficient map is natural with respect to compatible morphisms of the sheaves on both sides
-- statement:
--   Let $f\colon X\to Y$ be an isomorphism of schemes, $F$, $F'$ abelian sheaves on the small étale site of $Y$, $H$, $H'$ abelian sheaves on that of $X$, and $u\colon F\to F'$, $v\colon H\to H'$, $a\colon f^*F\to H$, $a'\colon f^*F'\to H'$ morphisms with $a'\circ f^*u=v\circ a$. `Godement.pullbackCoefficientOnDerived f F a` is the morphism $R\Gamma(Y,F)\to R\Gamma(X,H)$ given by pullback along $f$ followed by the map induced by $a$.
--
--   The file contains one theorem.
--
--   - `Godement.pullbackCoefficientOnDerived_naturality`: in the derived category of abelian groups, $R\Gamma(Y,u)$ followed by `pullbackCoefficientOnDerived f F' a'` equals `pullbackCoefficientOnDerived f F a` followed by $R\Gamma(X,v)$.
--
--   **Formalization Note.** Schemes are in universe $0$ and abelian groups in universe $1$. The compatibility hypothesis is included explicitly in the statement.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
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
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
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
import Mathlib.CategoryTheory.Category.Basic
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
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_b3.hex_c0.Def_WeilConjectures_CurveTrace_PerfectDerivedMapComposition
import Definitions.hex_0b.hex_ed.Def_WeilConjectures_CurveTrace_PerfectGodementNativeGroupSquare
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_d0.hex_15.Def_WeilConjectures_CurveTrace_PerfectNormalizedStrictCoefficientNaturality
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_a3.hex_91.Thm_WeilConjectures_CurveTrace_Godement_strictPullbackCoefficient_naturality
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {F F' : FiniteFields.Etale.SmallEtaleAbelianSheaf Y} {H H' : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  (u : F ⟶ F') (v : H ⟶ H')
  (a : (FiniteFields.Etale.smallEtalePullback f).obj F ⟶ H) (a' : (FiniteFields.Etale.smallEtalePullback f).obj F' ⟶ H')
  (h : (FiniteFields.Etale.smallEtalePullback f).map u ≫ a' = a ≫ v)

include h in
set_option maxHeartbeats 800000 in
theorem _root_.WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived_naturality :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map
      (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap Y u))) ≫
        DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f F' a') =
      DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f F a) ≫
        DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map
          (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap X v))) := by
  have hl := WeilConjectures.CurveTrace.comparison_maps_comp (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso Y F).hom
    (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso Y F').hom (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso X H').hom
    _ _ _ _ (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso_coefficient Y u)
    (WeilConjectures.CurveTrace.Godement.pullbackCoefficient_sections_derived_square f F' a')
  have hr := WeilConjectures.CurveTrace.comparison_maps_comp (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso Y F).hom
    (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso X H).hom (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso X H').hom
    _ _ _ _ (WeilConjectures.CurveTrace.Godement.pullbackCoefficient_sections_derived_square f F a)
    (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso_coefficient X v)
  have hs := congrArg (fun z => DerivedCategory.Q.map z.hom)
    (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_naturality f u v a a' h)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at hs
  apply (cancel_mono (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso X H').hom).1
  exact hl.trans ((congrArg ((WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso Y F).hom ≫ ·) hs).trans hr.symm)

end WeilConjectures.CurveTrace.Godement

end


