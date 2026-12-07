-- Prove2me | Definitions.hex_09.hex_f2.Def_WeilConjectures_CurveTrace_TwistRootComponentPiece
-- name    : WeilConjectures_CurveTrace_TwistRootComponentPiece
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:44.731784+00:00
-- url     : https://prove2.me/theorems/09f25f95-9a4c-551b-9e88-3477d78a4683
-- title:
--   Connected components of the base change to the algebraic closure of a frame cover of an open of a smooth proper curve, and their compactifications finite over the curve
-- statement:
--   - `Twist.schemeComponentsEquiv`: an isomorphism of schemes induces a bijection between their sets of connected components.
--   - `Twist.componentOpen_image_iso`: for Noetherian schemes, it maps the open subscheme of a component onto the open subscheme of the corresponding component.
--
--   Let $k$ be a finite field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ proper, smooth of relative dimension $1$ and geometrically integral, $U\subset X$ an open subscheme, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group and $R$ a finite frame cover of $L$ with values in $M$, with total space $P\to U$. The scheme $P\times_k\operatorname{Spec}\bar k$ is identified with the geometric frame cover $P_{\bar k}=P\times_UU_{\bar k}$, whose components are indexed by a finite set.
--
--   - `Twist.componentIndex`: the bijection between the connected components of $P\times_k\operatorname{Spec}\bar k$ and the index set of the components of $P_{\bar k}$.
--   - `Twist.pieceComponentIso`, `Twist.pieceComponentIso_fac`: for a component $s$, the isomorphism between the corresponding component of $P_{\bar k}$ and the open subscheme of $s$, compatible with the inclusions and the identification. The compatibility `pieceComponentIso_fac` requires neither smoothness nor geometric integrality of $c$.
--   - `Twist.componentOpenToOpen`: the induced morphism from the open subscheme of $s$ to $U_{\bar k}$ (an abbreviation); `componentOpenToOpen_finite`: it is finite (instance); `componentOpenToOpen_structure`: followed by $U_{\bar k}\to X_{\bar k}\to\operatorname{Spec}\bar k$ it is the structure morphism of the component. The statement `componentOpenToOpen_structure` does not require $c$ to be geometrically integral.
--   - `Twist.componentFiniteCompactification_exists`: for each component $s$ there exist an integral scheme $C$, a proper morphism $d\colon C\to\operatorname{Spec}\bar k$ smooth of relative dimension $1$, an open immersion $j$ of the component into $C$ over $\operatorname{Spec}\bar k$, and a finite morphism $f\colon C\to X_{\bar k}$ over $\operatorname{Spec}\bar k$ extending the map of the component to $X_{\bar k}$.
--
--   **Formalization Note.** Schemes, $k$, $M$ are in universe $0$. Four local instances record quasi-compactness, smoothness and Noetherianity of the schemes involved. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[SmoothOfRelativeDimension 1 c]` is not a hypothesis of `componentIndex`, `pieceComponentIso`, `pieceComponentIso_fac`, `componentOpenToOpen`, `componentOpenToOpen_finite`; `[GeometricallyIntegral c]` is not a hypothesis of `componentIndex`, `pieceComponentIso`, `pieceComponentIso_fac`, `componentOpenToOpen`, `componentOpenToOpen_finite`, `componentOpenToOpen_structure`. The file also declares the local instances `pieceQuasiCompact`, `pieceSmooth`, `pieceGeomNoetherian`, `pieceFrameNoetherian`, not named above.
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
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_cb.hex_ec.Def_WeilConjectures_CurveTrace_PerfectComponentsCompactCohomology
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_0b.hex_66.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsCompactModels
import Definitions.hex_a0.hex_66.Def_WeilConjectures_CurveTrace_TraceCurveFinalTwistCoverProjection
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Coproduct.isNoetherianFrameTotalCompactModels

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ParallelComponents.Comparison

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (Index enumeration piece inclusion
  componentToOpen componentToSpec component_finite_compactification)

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000


def _root_.WeilConjectures.CurveTrace.Twist.schemeComponentsEquiv {Y Y' : Scheme.{0}} (φ : Y ≅ Y') :
    _root_.ConnectedComponents Y ≃ _root_.ConnectedComponents Y' where
  toFun := φ.hom.continuous.connectedComponentsMap
  invFun := φ.inv.continuous.connectedComponentsMap
  left_inv i := by
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe i
    change _root_.ConnectedComponents.mk ((φ.hom ≫ φ.inv) x) = _root_.ConnectedComponents.mk x
    rw [φ.hom_inv_id]
    rfl
  right_inv i := by
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe i
    change _root_.ConnectedComponents.mk ((φ.inv ≫ φ.hom) x) = _root_.ConnectedComponents.mk x
    rw [φ.inv_hom_id]
    rfl


theorem _root_.WeilConjectures.CurveTrace.Twist.componentOpen_image_iso {Y Y' : Scheme.{0}} [IsNoetherian Y] [IsNoetherian Y'] (φ : Y ≅ Y') (t : _root_.ConnectedComponents Y) :
    φ.hom '' (WeilConjectures.CurveTrace.ParallelComponents.componentOpen t : Set Y) = WeilConjectures.CurveTrace.ParallelComponents.componentOpen (WeilConjectures.CurveTrace.Twist.schemeComponentsEquiv φ t) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change _root_.ConnectedComponents.mk (φ.hom y) = WeilConjectures.CurveTrace.Twist.schemeComponentsEquiv φ t
    rw [← (WeilConjectures.CurveTrace.ParallelComponents.mem_componentOpen t y).1 hy]
    rfl
  · intro hx
    refine ⟨φ.inv x, ?_, ?_⟩
    · change _root_.ConnectedComponents.mk (φ.inv x) = t
      have : _root_.ConnectedComponents.mk (φ.inv x) =
          (WeilConjectures.CurveTrace.Twist.schemeComponentsEquiv φ).symm (_root_.ConnectedComponents.mk x) := rfl
      rw [this, (WeilConjectures.CurveTrace.ParallelComponents.mem_componentOpen _ x).1 hx, Equiv.symm_apply_apply]
    · change (φ.inv ≫ φ.hom) x = x
      rw [φ.inv_hom_id]
      rfl

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)

local instance _root_.WeilConjectures.CurveTrace.Twist.pieceQuasiCompact : QuasiCompact (U.ι ≫ c) := by
  have := LocallyOfFiniteType.isLocallyNoetherian c
  infer_instance

local instance _root_.WeilConjectures.CurveTrace.Twist.pieceSmooth : SmoothOfRelativeDimension 1 (U.ι ≫ c) :=
  smoothOfRelativeDimension_comp (n := 0) (m := 1) U.ι c

local instance _root_.WeilConjectures.CurveTrace.Twist.pieceGeomNoetherian : IsNoetherian (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)) :=
  WeilConjectures.CurveTrace.ParallelComponents.geometricFrameNoetherian (U.ι ≫ c) R

local instance _root_.WeilConjectures.CurveTrace.Twist.pieceFrameNoetherian : IsNoetherian (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) :=
  WeilConjectures.CurveTrace.ParallelComponents.Coproduct.frameTotal_noetherian c U R


def _root_.WeilConjectures.CurveTrace.Twist.componentIndex : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)) ≃
    WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) :=
  (WeilConjectures.CurveTrace.Twist.schemeComponentsEquiv (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).symm).trans
    (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.enumeration (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)).symm


def _root_.WeilConjectures.CurveTrace.Twist.pieceComponentIso (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.piece (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)).toScheme ≅ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme :=
  IsOpenImmersion.isoOfRangeEq (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom) (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).ι (by
      change Set.range ((WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom ∘
        (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.piece (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)).ι) = _
      rw [Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      change (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom ''
        (WeilConjectures.CurveTrace.ParallelComponents.componentOpen (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.enumeration (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)) : Set _) = _
      rw [WeilConjectures.CurveTrace.Twist.componentIndex, Equiv.trans_apply, Equiv.apply_symm_apply, WeilConjectures.CurveTrace.Twist.componentOpen_image_iso]
      congr 2
      exact (WeilConjectures.CurveTrace.Twist.schemeComponentsEquiv (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).symm).symm_apply_apply s)

omit [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] in
theorem _root_.WeilConjectures.CurveTrace.Twist.pieceComponentIso_fac (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s).hom ≫ (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).ι =
      WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _


abbrev _root_.WeilConjectures.CurveTrace.Twist.componentOpenToOpen (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme ⟶ WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpen c U :=
  (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s).inv ≫ WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)

instance _root_.WeilConjectures.CurveTrace.Twist.componentOpenToOpen_finite
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    IsFinite (WeilConjectures.CurveTrace.Twist.componentOpenToOpen c U R s) := by
  infer_instance

omit [GeometricallyIntegral c] in
theorem _root_.WeilConjectures.CurveTrace.Twist.componentOpenToOpen_structure
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    WeilConjectures.CurveTrace.Twist.componentOpenToOpen c U R s ≫ WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)) ≫ WeilConjectures.Etale.geomToSpec c =
      WeilConjectures.CurveTrace.ParallelComponents.frameComponentStructure (U.ι ≫ c) R s := by
  have hs : (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom ≫ WeilConjectures.Etale.geomToSpec (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R) =
      WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R ≫ WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)) ≫ WeilConjectures.Etale.geomToSpec c :=
    WeilConjectures.CurveTrace.Trace.FinalTwist.frameTotalGeometricIso_snd c U R
  have hι : (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).ι = (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s).inv ≫
      WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom := by
    rw [Iso.eq_inv_comp, WeilConjectures.CurveTrace.Twist.pieceComponentIso_fac]
  change _ = (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).ι ≫ WeilConjectures.Etale.geomToSpec (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)
  rw [hι]
  simp only [Category.assoc, hs]


theorem _root_.WeilConjectures.CurveTrace.Twist.componentFiniteCompactification_exists
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :
    ∃ (C : Scheme.{0}) (d : C ⟶ Spec (.of (AlgebraicClosure k)))
      (j : (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme ⟶ C) (f : C ⟶ WeilConjectures.Etale.geom c),
      IsIntegral C ∧ IsProper d ∧ SmoothOfRelativeDimension 1 d ∧ IsOpenImmersion j ∧
      j ≫ d = WeilConjectures.CurveTrace.ParallelComponents.frameComponentStructure (U.ι ≫ c) R s ∧ IsFinite f ∧ f ≫ WeilConjectures.Etale.geomToSpec c = d ∧
      j ≫ f = WeilConjectures.CurveTrace.Twist.componentOpenToOpen c U R s ≫ WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)) := by
  obtain ⟨C, d, a, f, hC, hd, hs, ha, had, hfc, haf, hf, -, -⟩ :=
    WeilConjectures.CurveTrace.ParallelComponents.Coproduct.component_finite_compactification c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)
  refine ⟨C, d, (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s).inv ≫ a, f, hC, hd, hs, ?_, ?_, hf, hfc, ?_⟩
  · infer_instance
  · rw [Category.assoc, had, ← WeilConjectures.CurveTrace.Twist.componentOpenToOpen_structure]
    simp only [WeilConjectures.CurveTrace.Twist.componentOpenToOpen, WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToSpec, Category.assoc]
  · rw [Category.assoc, haf]
    simp only [WeilConjectures.CurveTrace.Twist.componentOpenToOpen, Category.assoc]

end WeilConjectures.CurveTrace.Twist

end


