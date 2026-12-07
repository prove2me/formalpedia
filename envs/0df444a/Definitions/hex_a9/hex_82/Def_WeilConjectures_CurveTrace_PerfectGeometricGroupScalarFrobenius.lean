-- Prove2me | Definitions.hex_a9.hex_82.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupScalarFrobenius
-- name    : WeilConjectures_CurveTrace_PerfectGeometricGroupScalarFrobenius
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T13:18:37.444957+00:00
-- url     : https://prove2.me/theorems/a9827318-d14f-592c-ac99-d7e4033dfefc
-- title:
--   Frame cover over a finite field: Frobenius on the Godement group complexes of the geometric regular sheaf commutes with the identification with Godement sections and with those between levels
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a morphism of schemes, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, and $G$ the group of additive automorphisms of $M$. Suppose $k$ has characteristic $p$. For a natural number $n$, `descendedRegularComplexNat c U R n` is the $\mathbb N$-indexed Godement complex of $(\mathbb Z/n)[G]$-modules of the geometric regular sheaf at level $n$.
--
--   - `FrameShriek.geometricNatGroupFrobenius`: the Frobenius endomorphism `natDescendedGroupFrobenius` of `descendedRegularComplexNat c U R n` (an abbreviation).
--   - `FrameShriek.descendedRegularComplexNatForgetIso_frobenius`: the morphism of complexes of abelian groups underlying `geometricNatGroupFrobenius` followed by `descendedRegularComplexNatForgetIso` equals `descendedRegularComplexNatForgetIso` followed by `geometricLevelFrobenius p c U R n`.
--   - `FrameShriek.geometricGroupScalarUnderlyingIso_frobenius`: for $m\mid n$, the morphism underlying the extension of scalars to $(\mathbb Z/m)[G]$ of `geometricNatGroupFrobenius` at level $n$, followed by `geometricGroupScalarUnderlyingIso`, equals `geometricGroupScalarUnderlyingIso` followed by the morphism underlying `geometricNatGroupFrobenius` at level $m$.
--   - `FrameShriek.geometricGroupScalarNatIso_frobenius`: the extension of scalars of `geometricNatGroupFrobenius` at level $n$ followed by `geometricGroupScalarNatIso` equals `geometricGroupScalarNatIso` followed by `geometricNatGroupFrobenius` at level $m$.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`. No hypothesis on $c$ is made.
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
import Mathlib.CategoryTheory.Category.Basic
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
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_a4.hex_67.Def_WeilConjectures_CurveTrace_PerfectEpiEndTransport
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
import Definitions.hex_98.hex_a7.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupScalarIso
import Definitions.hex_a4.hex_42.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupScalarUnderlying
import Definitions.hex_d1.hex_1d.Def_WeilConjectures_CurveTrace_PerfectGeometricLevelQuotients
import Definitions.hex_e9.hex_ef.Def_WeilConjectures_CurveTrace_PerfectGeometricLevelReductionFrobenius
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_a0.hex_48.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplex
import Definitions.hex_0a.hex_95.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplexCokernel
import Definitions.hex_f3.hex_7a.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplexNaturality
import Definitions.hex_d6.hex_5b.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitEpi
import Definitions.hex_af.hex_70.Def_WeilConjectures_CurveTrace_PerfectNatGroupFrobenius
import Definitions.hex_d9.hex_18.Def_WeilConjectures_CurveTrace_PerfectZModCoefficientQuotient
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)

abbrev _root_.WeilConjectures.CurveTrace.FrameShriek.geometricNatGroupFrobenius (n : ℕ) : End (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNat c U R n) :=
  WeilConjectures.CurveTrace.natDescendedGroupFrobenius p c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n)

set_option maxHeartbeats 800000 in
theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNatForgetIso_frobenius (n : ℕ) :
    ((forget₂ (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.FrameShriek.geometricNatGroupFrobenius p c U R n) ≫
        (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNatForgetIso c U R n).hom =
      (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNatForgetIso c U R n).hom ≫ WeilConjectures.CurveTrace.FrameShriek.geometricLevelFrobenius p c U R n :=
  WeilConjectures.CurveTrace.natDescendedGroupFrobenius_forget_square p c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n)

variable {m n : ℕ} (h : m ∣ n)

set_option maxHeartbeats 800000 in
theorem _root_.WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarUnderlyingIso_frobenius :
    ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) (WeilConjectures.CurveTrace.FrameCover.Group M)
      (ZMod.castHom h (ZMod m)) ⋙ forget₂ (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.FrameShriek.geometricNatGroupFrobenius p c U R n) ≫
      (WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarUnderlyingIso c U R h).hom =
    (WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarUnderlyingIso c U R h).hom ≫
      ((forget₂ (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.FrameShriek.geometricNatGroupFrobenius p c U R m) := by
  apply WeilConjectures.CurveTrace.epi_end_transport
    (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit h (WeilConjectures.CurveTrace.FrameCover.Group M) (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNat c U R n))
    ((WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNatForgetIso c U R n).hom ≫
      (WeilConjectures.CurveTrace.FrameShriek.descendedSectionsCoefficientFunctor c U R).map (WeilConjectures.CurveTrace.zmodCoefficientReduction h) ≫
        (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNatForgetIso c U R m).inv)
    (WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarUnderlyingIso c U R h).hom
    (((forget₂ (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.FrameShriek.geometricNatGroupFrobenius p c U R n))
    _ _
  · exact WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit_naturality h (WeilConjectures.CurveTrace.FrameCover.Group M) _
  · exact WeilConjectures.CurveTrace.iso_span_end_square
      (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNatForgetIso c U R n) (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNatForgetIso c U R m)
      _ _ _ _ _ (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNatForgetIso_frobenius p c U R n)
      (WeilConjectures.CurveTrace.FrameShriek.descendedRegularComplexNatForgetIso_frobenius p c U R m) (WeilConjectures.CurveTrace.FrameShriek.geometricLevelReduction_frobenius p c U R h)
  · exact WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarUnderlyingIso_unit c U R h

set_option maxHeartbeats 800000 in
theorem _root_.WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarNatIso_frobenius :
    ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) (WeilConjectures.CurveTrace.FrameCover.Group M)
      (ZMod.castHom h (ZMod m))).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (WeilConjectures.CurveTrace.FrameShriek.geometricNatGroupFrobenius p c U R n) ≫ (WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarNatIso c U R h).hom =
      (WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarNatIso c U R h).hom ≫ WeilConjectures.CurveTrace.FrameShriek.geometricNatGroupFrobenius p c U R m := by
  apply ((forget₂ (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m)) Ab.{1}).mapHomologicalComplex
    (ComplexShape.up ℕ)).map_injective
  simp only [Functor.map_comp, WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarNatIso_forget]
  exact WeilConjectures.CurveTrace.FrameShriek.geometricGroupScalarUnderlyingIso_frobenius p c U R h

end WeilConjectures.CurveTrace.FrameShriek

end


