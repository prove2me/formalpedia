-- Prove2me | Definitions.hex_98.hex_a7.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupScalarIso
-- name    : WeilConjectures_CurveTrace_PerfectGeometricGroupScalarIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T11:33:59.592759+00:00
-- url     : https://prove2.me/theorems/98a7146e-736a-5145-ba1b-55cbe0a6d320
-- title:
--   Frame cover over a finite field, $m\mid n$: the extension of scalars to $(\mathbb Z/m)[G]$ of the level-$n$ Godement group complex of the geometric regular sheaf is isomorphic to the level-$m$ complex
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a morphism of schemes, $U$ an open of $X$ with inclusion $\iota$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, with total space $P$, and $G$ the group of additive automorphisms of $M$. For a natural number $n$, `descendedRegularComplexNat c U R n` is the $\mathbb N$-indexed Godement complex of $(\mathbb Z/n)[G]$-modules of the geometric regular sheaf at level $n$, and `descendedRegularComplex c U R n` its extension to degrees in $\mathbb Z$. Let $m$ divide $n$; extension of scalars is `GroupScalarChange.extendScalars` along the reduction $\mathbb Z/n\to\mathbb Z/m$, applied termwise.
--
--   - `FrameShriek.geometricGroupScalarNatIso`: the isomorphism of complexes of $(\mathbb Z/m)[G]$-modules between the extension of scalars of `descendedRegularComplexNat` at level $n$ and `descendedRegularComplexNat` at level $m$, lifting `geometricGroupScalarUnderlyingIso` by `zmodGroupComplexIsoLift`.
--   - `FrameShriek.geometricGroupScalarNatIso_forget`: the morphism of complexes of abelian groups underlying its direct map is the direct map of `geometricGroupScalarUnderlyingIso`.
--   - `FrameShriek.geometricGroupScalarIso`: the corresponding isomorphism between the extension of scalars of `descendedRegularComplex` at level $n$ and `descendedRegularComplex` at level $m$.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`. No hypothesis on $c$ is made.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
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
import Mathlib.CategoryTheory.Adjunction.Basic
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
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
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
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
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
import Mathlib.RingTheory.Ideal.Quotient.Operations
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
import Mathlib.RingTheory.QuotSMulTop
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
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
import Definitions.hex_4d.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
import Definitions.hex_49.hex_5a.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupScalarAction
import Definitions.hex_a4.hex_42.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupScalarUnderlying
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_a0.hex_48.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplex
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_49.hex_90.Def_WeilConjectures_CurveTrace_PerfectZModGroupComplexLift
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  {m n : ℕ} (h : m ∣ n)

def _root_.WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarNatIso :
    ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) (WeilConjectures.CurveTrace.FrameCover.Group M)
      (ZMod.castHom h (ZMod m))).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNat c U R n) ≅ WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNat c U R m :=
  WeilConjectures.CurveTrace.zmodGroupComplexIsoLift m (WeilConjectures.CurveTrace.FrameCover.Group M)
    (WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarUnderlyingIso c U R h) (WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarUnderlyingIso_deck c U R h)

set_option maxHeartbeats 800000 in
theorem _root_.WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarNatIso_forget :
    ((forget₂ (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarNatIso c U R h).hom =
        (WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarUnderlyingIso c U R h).hom := by
  ext i x
  rfl

def _root_.WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarIso :
    WeilConjectures.CurveTrace.GroupScalarChange.complex (ZMod n) (ZMod m) (WeilConjectures.CurveTrace.FrameCover.Group M)
        (ZMod.castHom h (ZMod m)) (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplex c U R n) ≅
      WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplex c U R m :=
  WeilConjectures.CurveTrace.mapExtendIso (WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) (WeilConjectures.CurveTrace.FrameCover.Group M)
      (ZMod.castHom h (ZMod m))) (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNat c U R n) ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor
      (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m))).mapIso (WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarNatIso c U R h)

end WeilConjectures.CurveTrace.FrameShriek

end


