-- Prove2me | Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
-- name    : WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:15.501018+00:00
-- url     : https://prove2.me/theorems/4f85328b-fa68-58f6-8d2a-d39a7af641db
-- title:
--   Global sections of a constant torsion sheaf on a finite scheme over an algebraically closed field, as a complex of $\mathbb Z/n$-modules in degree $0$
-- statement:
--   Let $K$ be an algebraically closed field, $g\colon Z\to\operatorname{Spec}K$ a finite morphism, $F$ an abelian sheaf on the small étale site of $Z$ with $n\cdot\mathrm{id}_F=0$, $M$ a $\mathbb Z/n$-module and $i\colon F\cong\underline M_Z$ an isomorphism with the constant sheaf. The global sections $\Gamma(Z,F)$ form a $\mathbb Z/n$-module (`finitePointSectionsModule`).
--
--   - `finitePointConstantSections_moduleFinite`, `finitePointConstantSections_moduleProjective`: if $M$ is a finite (resp. projective) $\mathbb Z/n$-module, so is $\Gamma(Z,F)$.
--   - `finitePointModuleModel`: the complex of $\mathbb Z/n$-modules with $\Gamma(Z,F)$ in degree $0$.
--   - `finitePointModuleModelForgetIso`: its underlying complex of abelian groups is isomorphic to the complex with the group $\Gamma(Z,F)$ in degree $0$.
--   - `finitePointModuleModel_finite`, `finitePointModuleModel_projective`: under the same hypotheses on $M$, every term of this complex is finite (resp. projective).
--
--   **Formalization Note.** Schemes and $K$ are in universe $0$, modules in universe $1$. The two definitions do not depend on $g$, $M$ or $i$.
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
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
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
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_0a.hex_dc.Def_WeilConjectures_CurveTrace_PerfectFinitePointSectionsProjective
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z)
  (n : ℕ) (hF : n • 𝟙 F = 0) (M : ModuleCat.{1} (ZMod n))
  (i : F ≅ WeilConjectures.Etale.const Z (AddCommGrpCat.of M))

include g i in
theorem _root_.WeilConjectures.CurveTrace.finitePointConstantSections_moduleFinite [Module.Finite (ZMod n) M] :
    Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) := by
  letI (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) : Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF t) :=
    WeilConjectures.CurveTrace.finitePointConstantFibre_moduleFinite g F n hF M i t
  exact WeilConjectures.CurveTrace.finitePointSections_moduleFinite g F n hF

include g i in
theorem _root_.WeilConjectures.CurveTrace.finitePointConstantSections_moduleProjective [Module.Projective (ZMod n) M] :
    Module.Projective (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) := by
  letI (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) : Module.Projective (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF t) :=
    WeilConjectures.CurveTrace.finitePointConstantFibre_moduleProjective g F n hF M i t
  exact WeilConjectures.CurveTrace.finitePointSections_moduleProjective g F n hF

def _root_.WeilConjectures.CurveTrace.finitePointModuleModel : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ :=
  (CochainComplex.singleFunctor _ 0).obj (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF)

def _root_.WeilConjectures.CurveTrace.finitePointModuleModelForgetIso :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (WeilConjectures.CurveTrace.finitePointModuleModel F n hF) ≅
    (CochainComplex.singleFunctor Ab.{1} 0).obj (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.obj F) :=
  (singleMapHomologicalComplex (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}) (ComplexShape.up ℤ) 0).app
    (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

include g i in
theorem _root_.WeilConjectures.CurveTrace.finitePointModuleModel_finite [Module.Finite (ZMod n) M] (q : ℤ) :
    Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.finitePointModuleModel F n hF).X q) := by
  by_cases h : q = 0
  · subst q
    letI := WeilConjectures.CurveTrace.finitePointConstantSections_moduleFinite g F n hF M i
    exact Module.Finite.equiv
      (singleObjXSelf (ComplexShape.up ℤ) 0 (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF)).symm.toLinearEquiv
  · have hz : IsZero ((WeilConjectures.CurveTrace.finitePointModuleModel F n hF).X q) :=
      isZero_single_obj_X (ComplexShape.up ℤ) 0 (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) q h
    letI : Subsingleton ((WeilConjectures.CurveTrace.finitePointModuleModel F n hF).X q) := ModuleCat.subsingleton_of_isZero hz
    exact Module.Finite.of_finite

include g i in
theorem _root_.WeilConjectures.CurveTrace.finitePointModuleModel_projective [Module.Projective (ZMod n) M] (q : ℤ) :
    Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.finitePointModuleModel F n hF).X q) := by
  by_cases h : q = 0
  · subst q
    letI := WeilConjectures.CurveTrace.finitePointConstantSections_moduleProjective g F n hF M i
    exact Module.Projective.of_equiv'
      (singleObjXSelf (ComplexShape.up ℤ) 0 (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF)).symm.toLinearEquiv
  · have hz : IsZero ((WeilConjectures.CurveTrace.finitePointModuleModel F n hF).X q) :=
      isZero_single_obj_X (ComplexShape.up ℤ) 0 (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) q h
    letI : Subsingleton ((WeilConjectures.CurveTrace.finitePointModuleModel F n hF).X q) := ModuleCat.subsingleton_of_isZero hz
    infer_instance

end WeilConjectures.CurveTrace

end


