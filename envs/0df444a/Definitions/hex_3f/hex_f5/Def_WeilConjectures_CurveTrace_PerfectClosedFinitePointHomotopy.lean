-- Prove2me | Definitions.hex_3f.hex_f5.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointHomotopy
-- name    : WeilConjectures_CurveTrace_PerfectClosedFinitePointHomotopy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:49:10.870292+00:00
-- url     : https://prove2.me/theorems/3ff5bb53-1256-5abf-84f0-01ac063fafe8
-- title:
--   For a constant sheaf with finite projective value on a finite closed subscheme, the map from its global sections to the Godement sections of its pushforward is part of a homotopy equivalence
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion of schemes, $n\ne0$, and $M$ a finite projective $\mathbb Z/n$-module, with constant sheaf $\underline M_Z$ on the small étale site of $Z$. Let $A$ be the complex of $\mathbb Z/n$-modules with $\Gamma(Z,\underline M_Z)$ in degree $0$ (`finitePointModuleModel`), $B$ the complex of $\mathbb Z/n$-modules of global sections of the normalized Godement resolution of $i_*\underline M_Z$ (`closedFinitePointLambdaComplex`), and $\lambda\colon A\to B$ the morphism `closedFinitePointLambdaMap`.
--
--   - `exists_closedConstantLambdaHomotopyEquiv`: if $X$ is locally Noetherian and there is a finite morphism $g\colon Z\to\operatorname{Spec}K$ with $K$ an algebraically closed field, there is a homotopy equivalence between $A$ and $B$ whose direct morphism is $\lambda$.
--   - `exists_curveClosedConstantLambdaHomotopyEquiv`: if $k$ is an algebraically closed field, $c\colon X\to\operatorname{Spec}k$ is locally of finite type and $c\circ i$ is finite, there is a homotopy equivalence between $A$ and $B$ whose direct morphism is $\lambda$.
--
--   **Formalization Note.** Schemes are in universe $0$, the fields in `Type`, modules in universe $1$. In the first statement the morphism $g$ is included explicitly as a hypothesis; in the second the hypothesis that $X$ is locally Noetherian is omitted explicitly. Both assert existence only. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsLocallyNoetherian X]` is not a hypothesis of `exists_curveClosedConstantLambdaHomotopyEquiv`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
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
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Shrink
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
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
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
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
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
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_24.hex_69.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointInjective
import Definitions.hex_48.hex_3c.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointLambda
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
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

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsLocallyNoetherian X]
  {K : Type} [Field K] [IsAlgClosed K] (g : Z ⟶ Spec (.of K)) [IsFinite g]
  (n : ℕ) [NeZero n] (M : ModuleCat.{1} (ZMod n))
  [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

include g in

theorem _root_.WeilConjectures.CurveTrace.exists_closedConstantLambdaHomotopyEquiv :
    ∃ e : HomotopyEquiv
      (WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M Z))
      (WeilConjectures.CurveTrace.closedFinitePointLambdaComplex i (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
        (WeilConjectures.CurveTrace.constantModuleKilled n M Z)),
      e.hom = WeilConjectures.CurveTrace.closedFinitePointLambdaMap i (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
        (WeilConjectures.CurveTrace.constantModuleKilled n M Z) := by
  let F := WeilConjectures.Etale.const Z (AddCommGrpCat.of M)
  let hF := WeilConjectures.CurveTrace.constantModuleKilled n M Z
  let S := WeilConjectures.CurveTrace.finitePointModuleModel F n hF
  let T := WeilConjectures.CurveTrace.closedFinitePointLambdaComplex i F n hF
  have : Injective (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) :=
    WeilConjectures.CurveTrace.finitePointConstantSections_injective n M g
  letI (q : ℤ) : Injective (S.X q) := by
    change Injective (((single (ModuleCat.{1} (ZMod n)) (ComplexShape.up ℤ) 0).obj
      (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF)).X q)
    infer_instance
  letI (q : ℤ) : Injective (T.X q) := WeilConjectures.CurveTrace.closedConstantLambdaComplex_injective i n M q
  have : S.IsStrictlyGE 0 := by
    unfold S WeilConjectures.CurveTrace.finitePointModuleModel
    infer_instance
  have : T.IsStrictlyGE 0 := by
    unfold T WeilConjectures.CurveTrace.closedFinitePointLambdaComplex WeilConjectures.CurveTrace.Godement.Normalized.groupComplex
    infer_instance
  have : S.IsKInjective := CochainComplex.isKInjective_of_injective S 0
  have : T.IsKInjective := CochainComplex.isKInjective_of_injective T 0
  exact (CochainComplex.IsKInjective.quasiIso_iff (WeilConjectures.CurveTrace.closedFinitePointLambdaMap i F n hF)).1
    (WeilConjectures.CurveTrace.closedFinitePointLambdaMap_quasiIso i F n hF g)

variable {k : Type} [Field k] [IsAlgClosed k]

omit [IsLocallyNoetherian X] in

theorem _root_.WeilConjectures.CurveTrace.exists_curveClosedConstantLambdaHomotopyEquiv
    (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] [IsFinite (i ≫ c)] :
    ∃ e : HomotopyEquiv
      (WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M Z))
      (WeilConjectures.CurveTrace.closedFinitePointLambdaComplex i (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
        (WeilConjectures.CurveTrace.constantModuleKilled n M Z)),
      e.hom = WeilConjectures.CurveTrace.closedFinitePointLambdaMap i (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
        (WeilConjectures.CurveTrace.constantModuleKilled n M Z) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
  exact WeilConjectures.CurveTrace.exists_closedConstantLambdaHomotopyEquiv i (i ≫ c) n M

end WeilConjectures.CurveTrace

end


