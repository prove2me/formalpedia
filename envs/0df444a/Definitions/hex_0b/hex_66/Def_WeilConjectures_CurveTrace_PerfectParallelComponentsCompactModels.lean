-- Prove2me | Definitions.hex_0b.hex_66.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsCompactModels
-- name    : WeilConjectures_CurveTrace_PerfectParallelComponentsCompactModels
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:57.13363+00:00
-- url     : https://prove2.me/theorems/0b6626f0-0939-5e5d-9b16-8a3a44163ed0
-- title:
--   Each connected component of the geometric frame cover of an open of a smooth proper curve has a smooth proper compactification finite over the curve
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a $k$-scheme, $U\subset X$ an open subscheme, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group and $R$ a finite frame cover of $L$ with values in $M$, with total space $P\to U$ (finite étale). Write $X_{\bar k}$, $U_{\bar k}$, $P_{\bar k}$ for the base changes to $\bar k$ (`geom c`, `frameOpen`, `frameTotal`) and $P_{\bar k}\to U_{\bar k}$ for the projection (`frameProjection`). Assume moreover that $c$ is proper, smooth of relative dimension $1$ and geometrically integral. The connected components of $P_{\bar k}$ are indexed by a finite set, and each component $P_i$ is an open subscheme of $P_{\bar k}$.
--
--   - `componentToOpen`, `componentToSpec`: for a component $P_i$, the composite $P_i\to P_{\bar k}\to U_{\bar k}$ and the composite $P_i\to U_{\bar k}\to X_{\bar k}\to\operatorname{Spec}\bar k$ (abbreviations).
--   - `componentToOpen_etale`, `componentToOpen_finite`: $P_i\to U_{\bar k}$ is étale and finite. Registered as instances.
--   - `componentToSpec_smooth`: $P_i\to\operatorname{Spec}\bar k$ is smooth of relative dimension $1$. Registered as an instance.
--   - `component_integral`: $P_i$ is integral. Registered as an instance.
--   - `component_finite_compactification`: for each component $P_i$ there exist an integral scheme $C$, a proper morphism $d\colon C\to\operatorname{Spec}\bar k$ smooth of relative dimension $1$, an open immersion $a\colon P_i\to C$ over $\operatorname{Spec}\bar k$ and a finite morphism $f\colon C\to X_{\bar k}$ over $\operatorname{Spec}\bar k$ extending $P_i\to U_{\bar k}\to X_{\bar k}$, such that the square formed by $P_i\to U_{\bar k}$, $a$, $U_{\bar k}\to X_{\bar k}$ and $f$ is cartesian; moreover there is a closed immersion $i\colon Z\to C$ whose image is the complement of the image of $a$, with $Z$ finite over $\operatorname{Spec}\bar k$.
--
--   **Formalization Note.** Schemes are in universe $0$. Three local instances record that $P_{\bar k}$ is Noetherian and that $P_{\bar k}\to U_{\bar k}$ is finite and étale. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[SmoothOfRelativeDimension 1 c]` is not a hypothesis of `componentToOpen`, `componentToSpec`, `componentToOpen_etale`, `componentToOpen_finite`; `[GeometricallyIntegral c]` is not a hypothesis of `componentToOpen`, `componentToSpec`, `componentToOpen_etale`, `componentToOpen_finite`, `componentToSpec_smooth`, `component_integral`. The file also declares the local instances `isNoetherianFrameTotalCompactModels`, `isFiniteFrameProjectionCompactModels`, `perfectParallelComponentsCompactModelsEtale`, not named above.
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
import Mathlib.Algebra.CharP.Frobenius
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
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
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
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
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
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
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
import Mathlib.Logic.Function.Iterate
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
import Definitions.hex_f3.hex_83.Def_WeilConjectures_CurveTrace_LccCurveCartesian
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_cb.hex_ec.Def_WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_62.hex_2f.Def_WeilConjectures_CurveTrace_PerfectFiniteLcc
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_7c.hex_49.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_finite_compactified_cover
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ParallelComponents.Coproduct

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)

local instance _root_.WeilConjectures.CurveTrace.ParallelComponents.Coproduct.isNoetherianFrameTotalCompactModels : IsNoetherian (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) := WeilConjectures.CurveTrace.ParallelComponents.Coproduct.frameTotal_noetherian c U R

local instance _root_.WeilConjectures.CurveTrace.ParallelComponents.Coproduct.isFiniteFrameProjectionCompactModels : IsFinite (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) := by
  have : IsFinite R.P.hom := R.finite_projection
  infer_instance

local instance _root_.WeilConjectures.CurveTrace.ParallelComponents.Coproduct.perfectParallelComponentsCompactModelsEtale : Etale (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) := by
  have : Etale R.P.hom := R.etale
  infer_instance

abbrev _root_.WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen (i : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :=
  WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) i ≫ WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R

abbrev _root_.WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToSpec (i : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :=
  WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R i ≫ WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)) ≫ WeilConjectures.Etale.geomToSpec c

instance _root_.WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen_etale (i : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :
    Etale (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R i) := by infer_instance

instance _root_.WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen_finite (i : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :
    IsFinite (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R i) := by infer_instance

instance _root_.WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToSpec_smooth (i : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :
    SmoothOfRelativeDimension 1 (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToSpec c U R i) := by
  have : SmoothOfRelativeDimension 1
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)) ≫ WeilConjectures.Etale.geomToSpec c) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToSpec c U R i))

instance _root_.WeilConjectures.CurveTrace.ParallelComponents.Coproduct.component_integral (i : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :
    IsIntegral (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.piece (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) i).toScheme := by
  have : ConnectedSpace (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.piece (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) i).toScheme :=
    Subtype.connectedSpace (WeilConjectures.CurveTrace.ParallelComponents.componentOpen_connected (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.enumeration (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) i))
  exact WeilConjectures.CurveTrace.integral_of_connected_smooth_curve (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToSpec c U R i)


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Coproduct.component_finite_compactification (s : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)) :
    ∃ (C : Scheme.{0}) (d : C ⟶ Spec (.of (AlgebraicClosure k)))
      (a : (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.piece (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) s).toScheme ⟶ C) (f : C ⟶ WeilConjectures.Etale.geom c),
      IsIntegral C ∧ IsProper d ∧ SmoothOfRelativeDimension 1 d ∧ IsOpenImmersion a ∧
      a ≫ d = WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToSpec c U R s ∧ f ≫ WeilConjectures.Etale.geomToSpec c = d ∧
      a ≫ f = WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R s ≫ WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)) ∧
      IsFinite f ∧ IsPullback (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R s) a
        (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) f ∧
      ∃ (Z : Scheme.{0}) (i : Z ⟶ C), IsClosedImmersion i ∧
        Set.range i = (Set.range a)ᶜ ∧ IsFinite (i ≫ d) := by
  have : IsIntegral (WeilConjectures.Etale.geom c) := inferInstance
  have : Nonempty (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpen c U) :=
    ⟨WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R s (Classical.choice inferInstance)⟩
  have : IsIntegral (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpen c U) :=
    isIntegral_of_isOpenImmersion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
  have : IsDominant (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R s) :=
    ⟨(WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R s).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsSeparated (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToSpec c U R s) := inferInstance
  obtain ⟨C, d, a, f, hC, hd, hs, ha, had, hfc, haf, hf, Z, i, hi, hia, hid⟩ :=
    WeilConjectures.CurveTrace.CurveExtension.exists_finite_compactified_cover (WeilConjectures.Etale.geomToSpec c)
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R s)
  letI := hC
  letI := ha
  letI := hf
  exact ⟨C, d, a, f, hC, hd, hs, ha, had, hfc, haf, hf,
    WeilConjectures.CurveTrace.CurveExtension.compactified_isPullback _ _ _ _ haf, Z, i, hi, hia, hid⟩

end WeilConjectures.CurveTrace.ParallelComponents.Coproduct

end


