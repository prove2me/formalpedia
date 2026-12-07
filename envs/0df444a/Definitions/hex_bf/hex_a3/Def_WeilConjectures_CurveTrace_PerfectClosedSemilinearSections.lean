-- Prove2me | Definitions.hex_bf.hex_a3.Def_WeilConjectures_CurveTrace_PerfectClosedSemilinearSections
-- name    : WeilConjectures_CurveTrace_PerfectClosedSemilinearSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:37.936523+00:00
-- url     : https://prove2.me/theorems/bfa3ac69-172b-5d65-80a4-7e1a8ab5fd8d
-- title:
--   Global sections of a pushforward from a closed subscheme, compatibly with a pair of automorphisms
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion, $f$ an automorphism of $X$ and $z$ an automorphism of $Z$ with $z\,;i=i\,;f$ ($u\,;v$ is $u$ followed by $v$). Sheaves are abelian sheaves on small étale sites; $\Gamma$ denotes global sections, and for a morphism $h$ the map $\Gamma(-)\to\Gamma(h^*-)$ is the pullback of sections.
--
--   - `closedSemilinearPullbackSquare`: the square formed by $z$, $i$, $i$, $f$ is cartesian.
--   - `closedSemilinearCoefficientMap`: for sheaves $F$, $H$ on $Z$ and $a\colon z^*F\to H$, the map $f^*i_*F\to i_*H$ obtained from the base change morphism $f^*i_*\to i_*z^*$ of this square followed by $i_*a$.
--   - `closedSemilinearSections_square`: under the identifications $\Gamma(Z,-)\cong\Gamma(X,i_*-)$, the map $\Gamma(X,i_*F)\to\Gamma(X,i_*H)$ given by pullback along $f$ followed by the coefficient map above corresponds to the map $\Gamma(Z,F)\to\Gamma(Z,H)$ given by pullback along $z$ followed by $a$.
--   - `closedSemilinearConstantCoefficientIso`: for an abelian group $A$, the isomorphism $f^*i_*\underline A_Z\cong i_*\underline A_Z$ obtained from base change and $z^*\underline A_Z\cong\underline A_Z$.
--   - `closedSemilinearConstantSections_square`: the analogous compatibility for the constant sheaf $\underline A_Z$.
--
--   **Formalization Note.** Schemes are in universe $0$ and abelian groups in universe $1$. Global sections are `CompactSupportModel.sectionsFunctor`, defined as morphisms from the constant sheaf $\mathbb Z$.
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
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_4a.hex_f0.Def_WeilConjectures_CurveTrace_PerfectConstantSectionsFunctoriality
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_c3.hex_6c.Thm_WeilConjectures_CurveTrace_globalSections_baseChange_square
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (f : Aut X) (z : Aut Z) (hz : z.hom ≫ i = i ≫ f.hom)

include hz in
theorem _root_.WeilConjectures.CurveTrace.closedSemilinearPullbackSquare : IsPullback z.hom i i f.hom :=
  IsPullback.of_horiz_isIso ⟨hz⟩

variable (F H : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (a : (FiniteFields.Etale.smallEtalePullback z.hom).obj F ⟶ H)

include hz in
def _root_.WeilConjectures.CurveTrace.closedSemilinearCoefficientMap :
    (FiniteFields.Etale.smallEtalePullback f.hom).obj ((FiniteFields.Etale.smallEtalePushforward i).obj F) ⟶
      (FiniteFields.Etale.smallEtalePushforward i).obj H :=
  (WeilConjectures.Etale.bcMap (WeilConjectures.CurveTrace.closedSemilinearPullbackSquare i f z hz)).app F ≫ (FiniteFields.Etale.smallEtalePushforward i).map a

include hz in
 theorem _root_.WeilConjectures.CurveTrace.closedSemilinearSections_square :
    (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso i F).hom ≫
      (WeilConjectures.CurveTrace.Godement.sectionsPullback f.hom).app ((FiniteFields.Etale.smallEtalePushforward i).obj F) ≫
        WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map (WeilConjectures.CurveTrace.closedSemilinearCoefficientMap i f z hz F H a) =
    (WeilConjectures.CurveTrace.Godement.sectionsPullback z.hom).app F ≫ WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map a ≫
      (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso i H).hom := by
  have h := congrArg (fun v => v ≫ WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map
    ((FiniteFields.Etale.smallEtalePushforward i).map a))
    (WeilConjectures.CurveTrace.globalSections_baseChange_square (WeilConjectures.CurveTrace.closedSemilinearPullbackSquare i f z hz) F)
  simp only [Category.assoc] at h
  have hn := congrArg (fun v => (WeilConjectures.CurveTrace.Godement.sectionsPullback z.hom).app F ≫ v)
    (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso_naturality i a).symm
  simpa only [WeilConjectures.CurveTrace.closedSemilinearCoefficientMap, Functor.map_comp, Category.assoc] using h.trans hn

variable (A : Ab.{1})

include hz in
def _root_.WeilConjectures.CurveTrace.closedSemilinearConstantCoefficientIso :
    (FiniteFields.Etale.smallEtalePullback f.hom).obj ((FiniteFields.Etale.smallEtalePushforward i).obj (WeilConjectures.Etale.const Z A)) ≅
      (FiniteFields.Etale.smallEtalePushforward i).obj (WeilConjectures.Etale.const Z A) :=
  asIso ((WeilConjectures.Etale.bcMap (WeilConjectures.CurveTrace.closedSemilinearPullbackSquare i f z hz)).app (WeilConjectures.Etale.const Z A)) ≪≫
    (FiniteFields.Etale.smallEtalePushforward i).mapIso (WeilConjectures.Etale.constIso z.hom A)

include hz in
theorem _root_.WeilConjectures.CurveTrace.closedSemilinearConstantSections_square :
    (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso i (WeilConjectures.Etale.const Z A)).hom ≫
      (WeilConjectures.CurveTrace.Godement.sectionsPullback f.hom).app ((FiniteFields.Etale.smallEtalePushforward i).obj (WeilConjectures.Etale.const Z A)) ≫
        WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map (WeilConjectures.CurveTrace.closedSemilinearConstantCoefficientIso i f z hz A).hom =
    WeilConjectures.CurveTrace.constantSectionsPullback z.hom A ≫ (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso i (WeilConjectures.Etale.const Z A)).hom :=
  WeilConjectures.CurveTrace.closedSemilinearSections_square i f z hz (WeilConjectures.Etale.const Z A) (WeilConjectures.Etale.const Z A) (WeilConjectures.Etale.constIso z.hom A).hom

end WeilConjectures.CurveTrace

end


