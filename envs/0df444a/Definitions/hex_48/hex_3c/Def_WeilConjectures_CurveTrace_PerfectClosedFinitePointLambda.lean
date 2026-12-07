-- Prove2me | Definitions.hex_48.hex_3c.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointLambda
-- name    : WeilConjectures_CurveTrace_PerfectClosedFinitePointLambda
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:17.122747+00:00
-- url     : https://prove2.me/theorems/483c0507-75ef-5833-b5c5-0d701576ba4d
-- title:
--   The $\mathbb Z/n$-module complex of Godement sections of a pushforward from a closed subscheme finite over a separably closed field is quasi-isomorphic to global sections in degree $0$
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion of schemes and $F$ an abelian sheaf on the small étale site of $Z$ with $n\cdot\mathrm{id}_F=0$.
--
--   - `closedFinitePointLambdaComplex`: the complex of $\mathbb Z/n$-modules of global sections of the normalized Godement resolution of $i_*F$.
--   - `closedFinitePointLambdaForgetIso`: its underlying complex of abelian groups is isomorphic to the complex of Godement sections of $i_*F$.
--   - `closedFinitePointLambdaAbMap`, `closedFinitePointLambdaMap`: the morphism from the complex with $\Gamma(Z,F)$ in degree $0$ to this complex, on abelian groups and as a morphism of complexes of $\mathbb Z/n$-modules.
--   - `closedFinitePointLambdaAbMap_quasiIso`, `closedFinitePointLambdaMap_quasiIso`: if $Z$ is finite over a separably closed field, both are quasi-isomorphisms.
--
--   **Formalization Note.** Schemes are in universe $0$. The module structure comes from the group complex for the trivial monoid, transported along the identification of its group algebra with $\mathbb Z/n$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsClosedImmersion i]` is not a hypothesis of `closedFinitePointLambdaComplex`, `closedFinitePointLambdaForgetIso`, `closedFinitePointLambdaAbMap`, `closedFinitePointLambdaMap`.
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
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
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
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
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
import Mathlib.LinearAlgebra.Finsupp.Defs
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
import Mathlib.RingTheory.Finiteness.Projective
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
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_b1.hex_79.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointNormalized
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_c6.hex_40.Def_WeilConjectures_CurveTrace_PerfectZModComplexMapLift
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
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
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) (hF : n • 𝟙 F = 0)

def _root_.WeilConjectures.CurveTrace.closedFinitePointLambdaComplex : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ :=
  ((WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor.{0} n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (WeilConjectures.CurveTrace.Godement.Normalized.groupComplex X ((FiniteFields.Etale.smallEtalePushforward i).obj F) n
      (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePushforward i) n F hF) (1 : PUnit →* End _))

def _root_.WeilConjectures.CurveTrace.closedFinitePointLambdaForgetIso :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (WeilConjectures.CurveTrace.closedFinitePointLambdaComplex i F n hF) ≅
    WeilConjectures.CurveTrace.Godement.Normalized.sections X ((FiniteFields.Etale.smallEtalePushforward i).obj F) :=
  WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso X ((FiniteFields.Etale.smallEtalePushforward i).obj F) n
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePushforward i) n F hF) (1 : PUnit →* End _)

def _root_.WeilConjectures.CurveTrace.closedFinitePointLambdaAbMap :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (WeilConjectures.CurveTrace.finitePointModuleModel F n hF) ⟶
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (WeilConjectures.CurveTrace.closedFinitePointLambdaComplex i F n hF) :=
  (WeilConjectures.CurveTrace.finitePointModuleModelForgetIso F n hF).hom ≫ WeilConjectures.CurveTrace.closedFinitePointNormalizedMap i F ≫
    (WeilConjectures.CurveTrace.closedFinitePointLambdaForgetIso i F n hF).inv


def _root_.WeilConjectures.CurveTrace.closedFinitePointLambdaMap :
    WeilConjectures.CurveTrace.finitePointModuleModel F n hF ⟶ WeilConjectures.CurveTrace.closedFinitePointLambdaComplex i F n hF :=
  WeilConjectures.CurveTrace.zmodComplexMapLift n (WeilConjectures.CurveTrace.closedFinitePointLambdaAbMap i F n hF)

variable {K : Type} [Field K] [IsSepClosed K] (g : Z ⟶ Spec (.of K)) [IsFinite g]

include g in
theorem _root_.WeilConjectures.CurveTrace.closedFinitePointLambdaAbMap_quasiIso :
    QuasiIso (WeilConjectures.CurveTrace.closedFinitePointLambdaAbMap i F n hF) := by
  have : QuasiIso (WeilConjectures.CurveTrace.finitePointModuleModelForgetIso F n hF).hom := quasiIso_of_isIso _
  have : QuasiIso (WeilConjectures.CurveTrace.closedFinitePointNormalizedMap i F) :=
    WeilConjectures.CurveTrace.closedFinitePointNormalizedMap_quasiIso i g F
  have : QuasiIso (WeilConjectures.CurveTrace.closedFinitePointLambdaForgetIso i F n hF).inv := quasiIso_of_isIso _
  have : QuasiIso (WeilConjectures.CurveTrace.closedFinitePointNormalizedMap i F ≫
      (WeilConjectures.CurveTrace.closedFinitePointLambdaForgetIso i F n hF).inv) := quasiIso_comp _ _
  exact quasiIso_comp _ _

include g in
theorem _root_.WeilConjectures.CurveTrace.closedFinitePointLambdaMap_quasiIso :
    QuasiIso (WeilConjectures.CurveTrace.closedFinitePointLambdaMap i F n hF) := by
  have := WeilConjectures.CurveTrace.closedFinitePointLambdaAbMap_quasiIso i F n hF g
  exact WeilConjectures.CurveTrace.zmodComplexMapLift_quasiIso n (WeilConjectures.CurveTrace.closedFinitePointLambdaAbMap i F n hF)

end WeilConjectures.CurveTrace

end


