-- Prove2me | Definitions.hex_24.hex_69.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointInjective
-- name    : WeilConjectures_CurveTrace_PerfectClosedFinitePointInjective
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:23:41.368784+00:00
-- url     : https://prove2.me/theorems/2469d619-4aa3-52a6-abf6-77915eeb4413
-- title:
--   Injective $\mathbb Z/n$-modules from a finite projective constant sheaf: Godement sections of its pushforward from a closed subscheme of a locally Noetherian $X$; sections on a finite $\bar K$-scheme
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion with $X$ locally Noetherian, $n\neq0$ and $M$ a finite projective $\mathbb Z/n$-module, with constant sheaf $\underline M_Z$ on the small étale site of $Z$.
--
--   - `closedConstantLambdaComplex_injective`: every term of the complex of $\mathbb Z/n$-modules of Godement sections of $i_*\underline M_Z$ (`closedFinitePointLambdaComplex`) is an injective object of the category of $\mathbb Z/n$-modules.
--   - `finitePointConstantSections_injective`: if $Z$ is finite over an algebraically closed field, the $\mathbb Z/n$-module $\Gamma(Z,\underline M_Z)$ is an injective object. This statement requires neither the closed immersion $i$ nor $X$ locally Noetherian.
--
--   **Formalization Note.** Schemes are in universe $0$, $M$ in universe $1$.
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
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_48.hex_3c.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointLambda
import Definitions.hex_95.hex_1f.Def_WeilConjectures_CurveTrace_PerfectClosedFlatStalks
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_be.hex_5f.Def_WeilConjectures_CurveTrace_PerfectGroupAlgebraInjective
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_2a.hex_d9.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalarInjective
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_89.hex_31.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalarsComplement
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_c7.hex_c8.Def_WeilConjectures_P1Proper_N18Finite
import Definitions.hex_8b.hex_b8.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosedComplement
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_f6.hex_b5.Thm_WeilConjectures_CurveTrace_constructible_stalk_finite
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsLocallyNoetherian X]
  (n : ℕ) [NeZero n] (M : ModuleCat.{1} (ZMod n))
  [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]


theorem _root_.WeilConjectures.CurveTrace.closedConstantLambdaComplex_injective (q : ℤ) :
    Injective ((WeilConjectures.CurveTrace.closedFinitePointLambdaComplex i (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M Z)).X q) := by
  let F := WeilConjectures.Etale.const Z (AddCommGrpCat.of M)
  let hF := WeilConjectures.CurveTrace.constantModuleKilled n M Z
  let PF := (FiniteFields.Etale.smallEtalePushforward i).obj F
  let hPF := WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePushforward i) n F hF
  letI : Finite M := Module.finite_of_finite (ZMod n)
  have hc := WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_closedImmersion i
    (WeilConjectures.Etale.isConstructibleTorsion_constant Z (AddCommGrpCat.of M))
  have hp := WeilConjectures.CurveTrace.closedPushforward_flatStalks i F n hF (WeilConjectures.CurveTrace.constantModule_flatStalks (X := Z) n M)
  have hi (x : X) : Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x))
      n PF hPF (1 : PUnit →* End PF)) := by
    let B := (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x)).obj PF
    let hB := WeilConjectures.CurveTrace.TorsionActions.throughKilled (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x)) n PF hPF
    letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B hB
    have : Finite B := WeilConjectures.CurveTrace.constructible_stalk_finite PF hc (WeilConjectures.Etale.geomPt X x)
    have : Module.Flat (ZMod n) B := hp _ (WeilConjectures.Etale.geomPt X x)
    have : Module.Finite (ZMod n) B := Module.Finite.of_finite
    have : Module.FinitePresentation (ZMod n) B :=
      (Module.finitePresentation_iff_finite (ZMod n) B).2 inferInstance
    have hpB : Module.Projective (ZMod n) B := Module.Flat.projective_of_finitePresentation
    exact WeilConjectures.CurveTrace.TrivialGroupScalars.coefficient_injective n B hB
      (WeilConjectures.CurveTrace.TorsionActions.throughAction (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x)) PF (1 : PUnit →* End PF)) hpB
  have : Injective ((WeilConjectures.CurveTrace.Godement.Normalized.groupComplex X PF n hPF (1 : PUnit →* End _)).X q) :=
    WeilConjectures.CurveTrace.Godement.Normalized.group_injective X PF n hPF (1 : PUnit →* End _) q hi
  change Injective ((WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor.{0} n).obj
    ((WeilConjectures.CurveTrace.Godement.Normalized.groupComplex X PF n hPF (1 : PUnit →* End _)).X q))
  infer_instance

variable {K : Type} [Field K] [IsAlgClosed K] (g : Z ⟶ Spec (.of K)) [IsFinite g]

omit [IsLocallyNoetherian X] [IsClosedImmersion i] in
include g in
theorem _root_.WeilConjectures.CurveTrace.finitePointConstantSections_injective :
    Injective (WeilConjectures.CurveTrace.finitePointSectionsModule (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M Z)) := by
  let F := WeilConjectures.Etale.const Z (AddCommGrpCat.of M)
  let hF := WeilConjectures.CurveTrace.constantModuleKilled n M Z
  let B := (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Z)).obj F
  let hB := WeilConjectures.CurveTrace.TorsionActions.throughKilled WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor n F hF
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B hB
  have hp := WeilConjectures.CurveTrace.finitePointConstantSections_moduleProjective g F n hF M (Iso.refl _)
  have : Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) :=
    WeilConjectures.CurveTrace.finitePointConstantSections_moduleFinite g F n hF M (Iso.refl _)
  have : Finite (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) := Module.finite_of_finite (ZMod n)
  have : Finite B := inferInstanceAs (Finite (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF))
  have : Module.Injective (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) :=
    WeilConjectures.CurveTrace.TrivialGroupScalars.coefficientModule_injective n B hB hp
  exact Module.injective_object_of_injective_module (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF)

end WeilConjectures.CurveTrace

end


