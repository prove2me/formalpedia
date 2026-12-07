-- Prove2me | Definitions.hex_fb.hex_9a.Def_WeilConjectures_CurveTrace_TraceCurveNativeHom
-- name    : WeilConjectures_CurveTrace_TraceCurveNativeHom
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T10:51:12.012978+00:00
-- url     : https://prove2.me/theorems/fb9ab7cc-439a-520b-996c-8dc01892ad17
-- title:
--   The functor $\operatorname{Hom}_\Lambda(Q,-)$ over a group algebra with values in $\mathbb Z/n$-modules, and its identifications with sections of a resolution and with a tensor model for a frame cover
-- statement:
--   First part. Let $n$ be a natural number, $H$ a group, $\Lambda=(\mathbb Z/n)[H]$ and $Q$ a $\Lambda$-module.
--
--   - `Trace.Curve.nativeLinearHom`: the functor $P\mapsto\operatorname{Hom}_\Lambda(Q,P)$ from $\Lambda$-modules to $\mathbb Z/n$-modules; `Trace.Curve.nativeLinearHom_additive`: it is additive (instance).
--   - `Trace.Curve.nativeLinearHomForgetIso`: the natural isomorphism between `nativeLinearHom` followed by the forgetful functor to abelian groups and the functor `moduleLinearHom Q`; its components are identities.
--   - `Trace.Curve.nativeTensorHomComplexIso`: for a complex $K$ (indexed by $\mathbb Z$) of $\Lambda$-modules whose terms are all finite projective, the isomorphism of complexes of $\mathbb Z/n$-modules between `TensorHom.tensorFunctor` for $Q$ applied termwise to $K$ and `nativeLinearHom` applied termwise to $K$, lifting `TensorHom.complexIso`.
--
--   Second part. Let $\kappa$ be a field with algebraic closure $\bar\kappa$, $c\colon X\to\operatorname{Spec}\kappa$ a morphism of schemes, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, $G$ the group of additive automorphisms of $M$, $n$ a natural number, $\Lambda=(\mathbb Z/n)[G]$ and $Q$ a $\Lambda$-module. Let $\mathcal F$ be the pullback to $X_{\bar\kappa}$ of the extension by zero to $X$ of the regular sheaf of the cover with coefficients $\mathbb Z/n$, with its action of $G$, and `frameSections c U R n Q` the complex of $\mathbb Z/n$-modules of global sections of the resolution of the sheaf of equivariant homomorphisms from $Q$ to $\mathcal F$. Suppose $Q$ finite.
--
--   - `Trace.Curve.frameSectionsHomIso`: an isomorphism of complexes of $\mathbb Z/n$-modules between `frameSections c U R n Q` and `nativeLinearHom` for $Q$ applied termwise to the Godement complex of $\Lambda$-modules of $\mathcal F$ (`descendedGroupComplex`).
--
--   Suppose moreover that $\kappa$ is finite, $c$ is proper, smooth of relative dimension $1$ and geometrically integral, and $n\ne0$ is nonzero in $\kappa$; let $P^\bullet$ be `descendedPerfectComplex c U R n hn`.
--
--   - `Trace.Curve.frameHomPerfectEquiv`: the homotopy equivalence obtained by applying `nativeLinearHom` for $Q$ to the homotopy equivalence `descendedPerfectEquiv` between $P^\bullet$ and the descended regular complex.
--   - `Trace.Curve.frameTensorHomIso`: the isomorphism of complexes of $\mathbb Z/n$-modules between `descendedTensorModel c U R n hn Q` and `nativeLinearHom` for $Q$ applied termwise to $P^\bullet$; it is `nativeTensorHomComplexIso`.
--
--   **Formalization Note.** Schemes are in universe $0$, $\kappa$, $H$, $M$ in `Type`; $Q$ is in universe $0$ and the modules $P$ in universe $1$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite κ]` is not a hypothesis of `frameSectionsHomIso`; `[SmoothOfRelativeDimension 1 c]` is not a hypothesis of `frameSectionsHomIso`; `[IsProper c]` is not a hypothesis of `frameSectionsHomIso`; `[GeometricallyIntegral c]` is not a hypothesis of `frameSectionsHomIso`; `[NeZero n]` is not a hypothesis of `frameSectionsHomIso`; `[Finite Q]` is not a hypothesis of `frameHomPerfectEquiv`, `frameTensorHomIso`; `(hn : (n : κ) ≠ 0)` is not a hypothesis of `frameSectionsHomIso`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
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
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.NegOnePow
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
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Localization.Equivalence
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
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
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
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
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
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
import Mathlib.RingTheory.TensorProduct.Finite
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
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
import Definitions.hex_30.hex_6a.Def_WeilConjectures_CurveTrace_PerfectCanonicalDual
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_04.hex_73.Def_WeilConjectures_CurveTrace_PerfectDescendedHom
import Definitions.hex_5b.hex_32.Def_WeilConjectures_CurveTrace_PerfectDescendedTensor
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_0a.hex_2c.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModules
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
import Definitions.hex_4d.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
import Definitions.hex_6a.hex_58.Def_WeilConjectures_CurveTrace_PerfectGlobalModuleHomComparison
import Definitions.hex_55.hex_1f.Def_WeilConjectures_CurveTrace_PerfectModuleHomFunctor
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_92.hex_48.Def_WeilConjectures_CurveTrace_PerfectTensorHomNaturality
import Definitions.hex_8b.hex_ea.Def_WeilConjectures_CurveTrace_PerfectZModComplexIsoLift
import Definitions.hex_27.hex_38.Def_WeilConjectures_CurveTrace_TraceCurveNativeSections
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffTower

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace.Curve

open CoefficientComplex CoefficientComplex.Coefficients

set_option maxHeartbeats 400000

set_option Elab.async false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) (H : Type) [Group H] (Q : ModuleCat.{0} (MonoidAlgebra (ZMod n) H))

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower
  WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower


def _root_.WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHom : ModuleCat.{1} (MonoidAlgebra (ZMod n) H) ⥤ ModuleCat.{1} (ZMod n) where
  obj P := ModuleCat.of (ZMod n) (Q →ₗ[MonoidAlgebra (ZMod n) H] P)
  map φ := ModuleCat.ofHom (WeilConjectures.CurveTrace.TensorHom.postcomposeTarget (ZMod n) H Q φ)
  map_id P := by ext u q; rfl
  map_comp φ ψ := by ext u q; rfl

instance _root_.WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHom_additive : (WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHom n H Q).Additive where
  map_add := by intros; ext u q; rfl


def _root_.WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHomForgetIso :
    WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHom n H Q ⋙ forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} ≅ WeilConjectures.CurveTrace.moduleLinearHom Q :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)


def _root_.WeilConjectures.CurveTrace.Trace.Curve.nativeTensorHomComplexIso
    (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) H)) ℤ)
    [∀ i, Module.Finite (MonoidAlgebra (ZMod n) H) (K.X i)]
    [∀ i, Module.Projective (MonoidAlgebra (ZMod n) H) (K.X i)] :
    ((WeilConjectures.CurveTrace.TensorHom.tensorFunctor (ZMod n) H Q).mapHomologicalComplex (.up ℤ)).obj K ≅
      ((WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHom n H Q).mapHomologicalComplex (.up ℤ)).obj K :=
  WeilConjectures.CurveTrace.zmodComplexIsoLift n (WeilConjectures.CurveTrace.TensorHom.complexIso (ZMod n) H Q K ≪≫
    ((Functor.mapHomologicalComplexCompIso (WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHomForgetIso n H Q) (.up ℤ)).app K).symm)

section Frame

variable {κ : Type} [Field κ] [Finite κ]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of κ))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : κ) ≠ 0)
  (Q : ModuleCat.{0} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)) [Finite Q]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


def _root_.WeilConjectures.CurveTrace.Trace.Curve.frameSectionsHomIso : WeilConjectures.CurveTrace.Trace.Curve.frameSections c U R n Q ≅
    ((WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHom n (WeilConjectures.CurveTrace.FrameCover.Group M) Q).mapHomologicalComplex (.up ℤ)).obj
      (WeilConjectures.CurveTrace.descendedGroupComplex c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
        (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n)) :=
  WeilConjectures.CurveTrace.zmodComplexIsoLift n (
    WeilConjectures.CurveTrace.FiniteHom.Native.sectionsForgetIso (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q)
      (WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n) n
      (WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
        (WeilConjectures.CurveTrace.FrameShriek.killed U R n)) ≪≫
    WeilConjectures.CurveTrace.FiniteHom.globalModuleHomIso (WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n) n
      (WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
        (WeilConjectures.CurveTrace.FrameShriek.killed U R n)) Q ≪≫
    ((Functor.mapHomologicalComplexCompIso
      (WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHomForgetIso n (WeilConjectures.CurveTrace.FrameCover.Group M) Q) (.up ℤ)).app
      (WeilConjectures.CurveTrace.descendedGroupComplex c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
        (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n))).symm)


def _root_.WeilConjectures.CurveTrace.Trace.Curve.frameHomPerfectEquiv :=
  (WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHom n (WeilConjectures.CurveTrace.FrameCover.Group M) Q).mapHomotopyEquiv
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectEquiv c U R n hn)


def _root_.WeilConjectures.CurveTrace.Trace.Curve.frameTensorHomIso : WeilConjectures.CurveTrace.FrameShriek.descendedTensorModel c U R n hn Q ≅
    ((WeilConjectures.CurveTrace.Trace.Curve.nativeLinearHom n (WeilConjectures.CurveTrace.FrameCover.Group M) Q).mapHomologicalComplex (.up ℤ)).obj
      (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) := by
  letI (i : ℤ) : Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) :=
    WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_finite c U R n hn i
  letI (i : ℤ) : Module.Finite (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) := Module.Finite.of_finite
  letI (i : ℤ) : Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) :=
    WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_projective c U R n hn i
  exact WeilConjectures.CurveTrace.Trace.Curve.nativeTensorHomComplexIso n (WeilConjectures.CurveTrace.FrameCover.Group M) Q
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn)

end Frame

end WeilConjectures.CurveTrace.Trace.Curve

end


