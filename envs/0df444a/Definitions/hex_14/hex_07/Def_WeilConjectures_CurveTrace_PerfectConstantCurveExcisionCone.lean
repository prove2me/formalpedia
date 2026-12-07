-- Prove2me | Definitions.hex_14.hex_07.Def_WeilConjectures_CurveTrace_PerfectConstantCurveExcisionCone
-- name    : WeilConjectures_CurveTrace_PerfectConstantCurveExcisionCone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T10:32:29.181127+00:00
-- url     : https://prove2.me/theorems/14072621-0071-5f10-81c0-6527aa06f043
-- title:
--   Smooth proper integral curve over an algebraically closed field, finite closed subscheme: the cone of the map from the complex of the curve to sections on the subscheme has finite projective terms
-- statement:
--   Let $k$ be an algebraically closed field, $X$ an integral scheme, $c\colon X\to\operatorname{Spec}k$ a proper morphism, smooth of relative dimension $1$, $i\colon Z\to X$ a closed immersion with $c\circ i$ finite, $n\ne0$ nonzero in $k$, and $M$ a finite projective $\mathbb Z/n$-module. Let `constantCurveBoundaryMap i c n M hn` be the morphism from `constantCurvePerfectComplex c n hn M` to the complex $A_Z$ with $\Gamma(Z,\underline M_Z)$ in degree $0$ (`finitePointModuleModel`), and $g$ the second morphism of the short complex `Godement.excisionLambdaShortComplex` of $\underline M_X$ along $i$.
--
--   - `constantCurveBoundaryCone`: the mapping cone of `constantCurveBoundaryMap`, a complex of $\mathbb Z/n$-modules.
--   - `constantCurveBoundaryConeComparison`: the morphism from `constantCurveBoundaryCone` to the mapping cone of $g$ induced by the homotopy `constantCurveBoundaryMap_square`.
--   - `constantCurveBoundaryConeComparison_quasiIso`: this morphism is a quasi-isomorphism.
--   - `boundaryConeFinite`, `boundaryConeProjective`: every term of $A_Z$ is a finite, respectively projective, $\mathbb Z/n$-module.
--   - `constantCurveBoundaryCone_finite`, `constantCurveBoundaryCone_projective`: every term of `constantCurveBoundaryCone` is a finite, respectively projective, $\mathbb Z/n$-module.
--   - `boundaryConeProperFinite`, `boundaryConeProperProjective`: two local instances, every term of `constantCurvePerfectComplex c n hn M` is a finite, respectively projective, $\mathbb Z/n$-module.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`, $M$ in universe $1$. In `boundaryConeFinite` and `boundaryConeProjective` the variables $i$ and $c$ are included explicitly.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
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
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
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
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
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
import Mathlib.CategoryTheory.Abelian.Basic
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
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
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
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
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
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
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
import Definitions.hex_e8.hex_8e.Def_WeilConjectures_CurveTrace_PerfectConstantCurveActionModel
import Definitions.hex_e8.hex_70.Def_WeilConjectures_CurveTrace_PerfectConstantCurveBoundaryMap
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_fe.hex_7e.Def_WeilConjectures_CurveTrace_PerfectGodementExcision
import Definitions.hex_2b.hex_af.Def_WeilConjectures_CurveTrace_PerfectMappingConeTerms
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_a1.hex_37.Thm_WeilConjectures_CurveTrace_mappingCone_mapOfHomotopy_quasiIso
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex CochainComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [IsFinite (i ≫ c)] (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
  (M : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

def _root_.WeilConjectures.CurveTrace.constantCurveBoundaryCone : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ :=
  mappingCone (WeilConjectures.CurveTrace.constantCurveBoundaryMap i c n M hn)


def _root_.WeilConjectures.CurveTrace.constantCurveBoundaryConeComparison : WeilConjectures.CurveTrace.constantCurveBoundaryCone i c n hn M ⟶
    mappingCone (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i (WeilConjectures.Etale.const X (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M X)).g :=
  mappingCone.mapOfHomotopy (WeilConjectures.CurveTrace.constantCurveBoundaryMap_square i c n M hn)

theorem _root_.WeilConjectures.CurveTrace.constantCurveBoundaryConeComparison_quasiIso :
    QuasiIso (WeilConjectures.CurveTrace.constantCurveBoundaryConeComparison i c n hn M) := by
  have : QuasiIso (WeilConjectures.CurveTrace.constantCurveSectionsEquiv i c n M hn).hom :=
    (WeilConjectures.CurveTrace.constantCurveSectionsEquiv i c n M hn).quasiIso_hom
  have : QuasiIso (WeilConjectures.CurveTrace.constantExcisionClosedEquiv i c n M).hom :=
    (WeilConjectures.CurveTrace.constantExcisionClosedEquiv i c n M).quasiIso_hom
  exact WeilConjectures.CurveTrace.mappingCone_mapOfHomotopy_quasiIso _

local instance _root_.WeilConjectures.CurveTrace.boundaryConeProperFinite (q : ℤ) :
    Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.constantCurvePerfectComplex c n hn M).X q) := by
  have := WeilConjectures.CurveTrace.constantCurvePerfect_finite c n hn M q
  exact Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.boundaryConeProperProjective (q : ℤ) :
    Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.constantCurvePerfectComplex c n hn M).X q) :=
  WeilConjectures.CurveTrace.constantCurvePerfect_projective c n hn M q

include i c in
 theorem boundaryConeFinite (q : ℤ) :
    Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M Z)).X q) :=
  WeilConjectures.CurveTrace.finitePointModuleModel_finite (i ≫ c) _ n _ M (Iso.refl _) q

include i c in
 theorem boundaryConeProjective (q : ℤ) :
    Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M Z)).X q) :=
  WeilConjectures.CurveTrace.finitePointModuleModel_projective (i ≫ c) _ n _ M (Iso.refl _) q

theorem _root_.WeilConjectures.CurveTrace.constantCurveBoundaryCone_finite (q : ℤ) :
    Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.constantCurveBoundaryCone i c n hn M).X q) := by
  letI (r : ℤ) : Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M Z)).X r) := boundaryConeFinite i c n M r
  exact WeilConjectures.CurveTrace.mappingConeTerm_finite (WeilConjectures.CurveTrace.constantCurveBoundaryMap i c n M hn) q

theorem _root_.WeilConjectures.CurveTrace.constantCurveBoundaryCone_projective (q : ℤ) :
    Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.constantCurveBoundaryCone i c n hn M).X q) := by
  letI (r : ℤ) : Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M Z)).X r) := boundaryConeProjective i c n M r
  exact WeilConjectures.CurveTrace.mappingConeTerm_projective (WeilConjectures.CurveTrace.constantCurveBoundaryMap i c n M hn) q

end WeilConjectures.CurveTrace

end


