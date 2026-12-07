-- Prove2me | Definitions.hex_e8.hex_70.Def_WeilConjectures_CurveTrace_PerfectConstantCurveBoundaryMap
-- name    : WeilConjectures_CurveTrace_PerfectConstantCurveBoundaryMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:07:42.713864+00:00
-- url     : https://prove2.me/theorems/e870e0a8-bc3f-5dcb-bc24-d496c89158e4
-- title:
--   Smooth proper integral curve over an algebraically closed field, finite closed subscheme, constant finite projective coefficients: the map from the complex of the curve to sections on the subscheme
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion of schemes, $k$ an algebraically closed field, $c\colon X\to\operatorname{Spec}k$ a morphism, $n\ne0$ and $M$ a finite projective $\mathbb Z/n$-module, with constant sheaves $\underline M_X$, $\underline M_Z$. Let $E$ be the short complex `Godement.excisionLambdaShortComplex` of $\underline M_X$ along $i$, with terms $E_1$, $E_2$, $E_3$ (complexes of $\mathbb Z/n$-modules) and second morphism $g\colon E_2\to E_3$, and let $A_Z$ be `finitePointModuleModel` of $\underline M_Z$, the complex with $\Gamma(Z,\underline M_Z)$ in degree $0$.
--
--   - `constantExcisionClosedEquiv`: if $c$ is locally of finite type and $c\circ i$ is finite, a homotopy equivalence between $A_Z$ and $E_3$, composed of a homotopy equivalence chosen from `exists_curveClosedConstantLambdaHomotopyEquiv` and of the inverse of `constantExcisionClosedIso`.
--   - `constantCurveSectionsEquiv`: if $X$ is integral, $c$ is proper and smooth of relative dimension $1$ and $n$ is nonzero in $k$, a homotopy equivalence between `constantCurvePerfectComplex c n hn M` and $E_2$, obtained by restriction of scalars from the homotopy equivalence of the chosen model `constantCurveActionModel`.
--   - `constantCurveBoundaryMap`: under all these hypotheses, the morphism of complexes from `constantCurvePerfectComplex c n hn M` to $A_Z$ composed of the direct map of `constantCurveSectionsEquiv`, of $g$, and of the inverse map of `constantExcisionClosedEquiv`.
--   - `constantCurveBoundaryMap_square`: a homotopy between `constantCurveBoundaryMap` followed by the direct map of `constantExcisionClosedEquiv`, and the direct map of `constantCurveSectionsEquiv` followed by $g$.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`, $M$ in universe $1$. The compiled definition `constantCurveSectionsEquiv` carries the closed immersion $i$ but not the hypotheses that $c$ is locally of finite type and $c\circ i$ finite. The last declaration is a definition (a homotopy is data). In the compiled signatures, some hypotheses declared as variables in the file are absent: `[LocallyOfFiniteType c]` is not a hypothesis of `constantCurveSectionsEquiv`; `[IsFinite (i ≫ c)]` is not a hypothesis of `constantCurveSectionsEquiv`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_d1.hex_4f.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointCoefficientIso
import Definitions.hex_3f.hex_f5.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointHomotopy
import Definitions.hex_48.hex_3c.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointLambda
import Definitions.hex_e8.hex_8e.Def_WeilConjectures_CurveTrace_PerfectConstantCurveActionModel
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_fe.hex_7e.Def_WeilConjectures_CurveTrace_PerfectGodementExcision
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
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

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {k : Type} [Field k] [IsAlgClosed k] (c : X ⟶ Spec (.of k))
  [LocallyOfFiniteType c] [IsFinite (i ≫ c)]
  (n : ℕ) [NeZero n] (M : ModuleCat.{1} (ZMod n))
  [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]


def _root_.WeilConjectures.CurveTrace.constantExcisionClosedEquiv : HomotopyEquiv
    (WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M Z))
    (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i (WeilConjectures.Etale.const X (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M X)).X₃ :=
  (Classical.choose (WeilConjectures.CurveTrace.exists_curveClosedConstantLambdaHomotopyEquiv i n M c)).trans
    (HomotopyEquiv.ofIso (WeilConjectures.CurveTrace.constantExcisionClosedIso i n M).symm)

variable [IsIntegral X] [SmoothOfRelativeDimension 1 c] [IsProper c] (hn : (n : k) ≠ 0)


def _root_.WeilConjectures.CurveTrace.constantCurveSectionsEquiv : HomotopyEquiv
    (WeilConjectures.CurveTrace.constantCurvePerfectComplex c n hn M)
    (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i (WeilConjectures.Etale.const X (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M X)).X₂ :=
  (WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor.{0} n).mapHomotopyEquiv
    (WeilConjectures.CurveTrace.constantCurveActionModel c n hn M).equiv


def _root_.WeilConjectures.CurveTrace.constantCurveBoundaryMap :
    WeilConjectures.CurveTrace.constantCurvePerfectComplex c n hn M ⟶
      WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M Z) :=
  (WeilConjectures.CurveTrace.constantCurveSectionsEquiv i c n M hn).hom ≫
    (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i (WeilConjectures.Etale.const X (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M X)).g ≫ (WeilConjectures.CurveTrace.constantExcisionClosedEquiv i c n M).inv


def _root_.WeilConjectures.CurveTrace.constantCurveBoundaryMap_square : Homotopy
    (WeilConjectures.CurveTrace.constantCurveBoundaryMap i c n M hn ≫ (WeilConjectures.CurveTrace.constantExcisionClosedEquiv i c n M).hom)
    ((WeilConjectures.CurveTrace.constantCurveSectionsEquiv i c n M hn).hom ≫
      (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i (WeilConjectures.Etale.const X (AddCommGrpCat.of M)) n
        (WeilConjectures.CurveTrace.constantModuleKilled n M X)).g) := by
  simpa only [WeilConjectures.CurveTrace.constantCurveBoundaryMap, Category.assoc] using
    ((WeilConjectures.CurveTrace.constantExcisionClosedEquiv i c n M).homotopyInvHomId.compLeftId
      ((WeilConjectures.CurveTrace.constantCurveSectionsEquiv i c n M hn).hom ≫
        (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i (WeilConjectures.Etale.const X (AddCommGrpCat.of M)) n
          (WeilConjectures.CurveTrace.constantModuleKilled n M X)).g))

end WeilConjectures.CurveTrace

end


