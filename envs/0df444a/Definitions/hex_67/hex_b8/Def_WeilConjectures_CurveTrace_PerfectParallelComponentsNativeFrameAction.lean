-- Prove2me | Definitions.hex_67.hex_b8.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsNativeFrameAction
-- name    : WeilConjectures_CurveTrace_PerfectParallelComponentsNativeFrameAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T10:34:18.878189+00:00
-- url     : https://prove2.me/theorems/67b8ddf1-061c-5fe7-a502-6fa406368b42
-- title:
--   Derived global sections of the geometric regular sheaf of a frame cover and its perfect complex: Frobenius, its powers and deck transformations correspond to their actions on the perfect complex
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a proper morphism of schemes, smooth of relative dimension $1$ and geometrically integral, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, $G$ the group of additive automorphisms of $M$, and $n\ne0$ a natural number nonzero in $k$, with $\Lambda=(\mathbb Z/n)[G]$. Let $P^\bullet$ be the complex of $\Lambda$-modules `descendedPerfectComplex c U R n hn`. Let $\mathcal F$ be the pullback to $X_{\bar k}$ of the sheaf `FrameShriek.coefficients U R n` (the extension by zero to $X$ of the regular sheaf of the cover with coefficients $\mathbb Z/n$), with its action of $G$, and `descendedPerfectDerivedIso c U R n hn` the isomorphism, in the derived category of abelian groups, between $R\Gamma(X_{\bar k},\mathcal F)$ and the class of the complex of abelian groups underlying $P^\bullet$.
--
--   - `ParallelComponents.forgetFrameComplex`: the functor sending a complex of $\Lambda$-modules to its underlying complex of abelian groups (an abbreviation).
--   - `ParallelComponents.nativeFramePerfectFrobenius_square`: if $k$ has characteristic $p$, the Frobenius endomorphism `nativeDescendedDerivedFrobenius` of $R\Gamma(X_{\bar k},\mathcal F)$ followed by `descendedPerfectDerivedIso` equals `descendedPerfectDerivedIso` followed by the class of the morphism underlying `descendedPerfectFrobenius`.
--   - `ParallelComponents.nativeFramePerfectFrobenius_conj_pow`: for every $r$, the conjugate by `descendedPerfectDerivedIso` of the $r$-th power of `nativeDescendedDerivedFrobenius` is the class of the morphism underlying the $r$-th power of `descendedPerfectFrobenius`.
--   - `ParallelComponents.perfectFrameDeck`: for $g\in G$, multiplication by $g$ on the complex of abelian groups underlying $P^\bullet$ (an abbreviation).
--   - `ParallelComponents.nativeFramePerfectDeck_square`: $R\Gamma$ of the action of $g$ on $\mathcal F$ followed by `descendedPerfectDerivedIso` equals `descendedPerfectDerivedIso` followed by the class of `perfectFrameDeck`.
--   - `ParallelComponents.nativeFrameDeck`: the endomorphism $R\Gamma$ of the action of $g$ on $\mathcal F$ (an abbreviation).
--   - `ParallelComponents.nativeFramePerfectMixed_conj`: for $g\in G$ and every $r$, the conjugate by `descendedPerfectDerivedIso` of `nativeFrameDeck` of $g$ followed by the $r$-th power of `nativeDescendedDerivedFrobenius` is the class of `perfectFrameDeck` of $g$ followed by the class of the $r$-th power of `descendedPerfectFrobenius`.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`. The compiled abbreviations `forgetFrameComplex` and `nativeFrameDeck` do not carry the hypotheses on $c$ and on $n$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `nativeFrameDeck`; `[SmoothOfRelativeDimension 1 c]` is not a hypothesis of `nativeFrameDeck`; `[IsProper c]` is not a hypothesis of `nativeFrameDeck`; `[GeometricallyIntegral c]` is not a hypothesis of `nativeFrameDeck`; `[Finite M]` is not a hypothesis of `forgetFrameComplex`, `nativeFrameDeck`; `[NeZero n]` is not a hypothesis of `forgetFrameComplex`, `nativeFrameDeck`; `[CharP k p]` is not a hypothesis of `perfectFrameDeck`, `nativeFramePerfectDeck_square`, `nativeFrameDeck`; `(hn : (n : k) ≠ 0)` is not a hypothesis of `forgetFrameComplex`, `nativeFrameDeck`.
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
import Mathlib.Algebra.Homology.DerivedCategory.Plus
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
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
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
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_2b.hex_97.Def_WeilConjectures_CurveTrace_PerfectDerivedEndTransport
import Definitions.hex_24.hex_a2.Def_WeilConjectures_CurveTrace_PerfectDerivedStrictSquare
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
import Definitions.hex_4d.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
import Definitions.hex_88.hex_3d.Def_WeilConjectures_CurveTrace_PerfectGroupScalarActionFactors
import Definitions.hex_32.hex_a9.Def_WeilConjectures_CurveTrace_PerfectLiftComplexGroupAction
import Definitions.hex_e3.hex_d3.Def_WeilConjectures_CurveTrace_PerfectMappedEndConjugation
import Definitions.hex_b2.hex_49.Def_WeilConjectures_CurveTrace_PerfectNativeGeometricFrobenius
import Definitions.hex_75.hex_86.Def_WeilConjectures_CurveTrace_PerfectNativeGroupFrobenius
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_e8.hex_07.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsDeckExtension
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.ParallelComponents

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
  (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

abbrev _root_.WeilConjectures.CurveTrace.ParallelComponents.forgetFrameComplex :=
  (forget₂ (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)) Ab.{1}).mapHomologicalComplex
    (ComplexShape.up ℤ)


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.nativeFramePerfectFrobenius_square :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.nativeDescendedDerivedFrobenius p c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n)) ≫
      (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectDerivedIso c U R n hn).hom =
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectDerivedIso c U R n hn).hom ≫
      DerivedCategory.Q.map ((WeilConjectures.CurveTrace.ParallelComponents.forgetFrameComplex U R n).map
        (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p)) := by
  let V := forget₂ (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)) Ab.{1}
  let e := V.mapHomotopyEquiv (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectEquiv c U R n hn)
  let : QuasiIso e.hom := e.quasiIso_hom
  have h := WeilConjectures.CurveTrace.comparison_inverse_tail
    (WeilConjectures.CurveTrace.nativeDescendedGroupComparison c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
      (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n)).hom
    (WeilConjectures.CurveTrace.nativeDescendedGroupComparison c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
      (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n)).hom
    (DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.nativeDescendedDerivedFrobenius p c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n)))
    (DerivedCategory.Q.map ((WeilConjectures.CurveTrace.ParallelComponents.forgetFrameComplex U R n).map (WeilConjectures.CurveTrace.descendedGroupFrobenius p c
      (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n))))
    (asIso (DerivedCategory.Q.map e.hom)) (asIso (DerivedCategory.Q.map e.hom))
    (DerivedCategory.Q.map ((WeilConjectures.CurveTrace.ParallelComponents.forgetFrameComplex U R n).map
      (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p)))
    (WeilConjectures.CurveTrace.nativeDescendedDerivedFrobenius_group_square p c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
      (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n))
    (WeilConjectures.CurveTrace.derived_map_transportEnd_square V (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectEquiv c U R n hn)
      (WeilConjectures.CurveTrace.descendedGroupFrobenius p c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
        (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n)))
  simpa only [WeilConjectures.CurveTrace.FrameShriek.descendedPerfectDerivedIso, WeilConjectures.CurveTrace.nativeDescendedGroupComparison,
    Iso.trans_hom, Iso.symm_hom, Category.assoc] using h


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.nativeFramePerfectFrobenius_conj_pow (r : ℕ) :
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectDerivedIso c U R n hn).conj
      (DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.nativeDescendedDerivedFrobenius p c
        (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) ^ r)) =
    DerivedCategory.Q.map ((WeilConjectures.CurveTrace.ParallelComponents.forgetFrameComplex U R n).map
      (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p ^ r)) :=
  WeilConjectures.CurveTrace.mapped_end_conj_pow DerivedCategory.Plus.ι (WeilConjectures.CurveTrace.ParallelComponents.forgetFrameComplex U R n ⋙ DerivedCategory.Q)
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectDerivedIso c U R n hn)
    (WeilConjectures.CurveTrace.nativeDescendedDerivedFrobenius p c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n))
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p)
    (WeilConjectures.CurveTrace.ParallelComponents.nativeFramePerfectFrobenius_square c U R n hn p) r


abbrev _root_.WeilConjectures.CurveTrace.ParallelComponents.perfectFrameDeck (g : WeilConjectures.CurveTrace.FrameCover.Group M) :=
  WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M)
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) g


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.nativeFramePerfectDeck_square (g : WeilConjectures.CurveTrace.FrameCover.Group M) :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map
      (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap (WeilConjectures.Etale.geom c)
        (WeilConjectures.CurveTrace.descendedCoefficientAction c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n)
          (WeilConjectures.CurveTrace.FrameShriek.action U R n) g)))) ≫
      (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectDerivedIso c U R n hn).hom =
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectDerivedIso c U R n hn).hom ≫
      DerivedCategory.Q.map (WeilConjectures.CurveTrace.ParallelComponents.perfectFrameDeck c U R n hn g) := by
  let V := forget₂ (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)) Ab.{1}
  let e := V.mapHomotopyEquiv (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectEquiv c U R n hn)
  let : QuasiIso e.hom := e.quasiIso_hom
  have hd := WeilConjectures.CurveTrace.ParallelComponents.normalizedDeck_native_square (WeilConjectures.Etale.geom c)
    (WeilConjectures.CurveTrace.descendedCoefficient c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n)) n
    (WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n (WeilConjectures.CurveTrace.FrameShriek.killed U R n))
    (WeilConjectures.CurveTrace.descendedCoefficientAction c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n)) g
  have he := congrArg DerivedCategory.Q.map
    ((NatTrans.mapHomologicalComplex
      (WeilConjectures.CurveTrace.GroupScalarChange.underlyingGroupAction (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) g)
      (ComplexShape.up ℤ)).naturality (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectEquiv c U R n hn).hom).symm
  simp only [Functor.map_comp] at he
  have h := WeilConjectures.CurveTrace.comparison_inverse_tail
    (WeilConjectures.CurveTrace.nativeDescendedGroupComparison c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
      (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n)).hom
    (WeilConjectures.CurveTrace.nativeDescendedGroupComparison c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
      (WeilConjectures.CurveTrace.FrameShriek.killed U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n)).hom
    _ _ (asIso (DerivedCategory.Q.map e.hom)) (asIso (DerivedCategory.Q.map e.hom))
    (DerivedCategory.Q.map (WeilConjectures.CurveTrace.ParallelComponents.perfectFrameDeck c U R n hn g)) hd he
  simpa only [WeilConjectures.CurveTrace.FrameShriek.descendedPerfectDerivedIso, WeilConjectures.CurveTrace.nativeDescendedGroupComparison,
    Iso.trans_hom, Iso.symm_hom, Category.assoc] using h


abbrev _root_.WeilConjectures.CurveTrace.ParallelComponents.nativeFrameDeck (g : WeilConjectures.CurveTrace.FrameCover.Group M) :=
  WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map
    (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap (WeilConjectures.Etale.geom c)
      (WeilConjectures.CurveTrace.descendedCoefficientAction c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n)
        (WeilConjectures.CurveTrace.FrameShriek.action U R n) g)))


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.nativeFramePerfectMixed_conj (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) :
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectDerivedIso c U R n hn).conj
      (DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.ParallelComponents.nativeFrameDeck c U R n g ≫
        WeilConjectures.CurveTrace.nativeDescendedDerivedFrobenius p c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) ^ r)) =
    DerivedCategory.Q.map (WeilConjectures.CurveTrace.ParallelComponents.perfectFrameDeck c U R n hn g) ≫
      DerivedCategory.Q.map ((WeilConjectures.CurveTrace.ParallelComponents.forgetFrameComplex U R n).map
        (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p ^ r)) := by
  rw [Functor.map_comp, Iso.conj_comp, WeilConjectures.CurveTrace.ParallelComponents.nativeFramePerfectFrobenius_conj_pow]
  rw [WeilConjectures.CurveTrace.mapped_end_conj DerivedCategory.Plus.ι DerivedCategory.Q
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectDerivedIso c U R n hn)
    (WeilConjectures.CurveTrace.ParallelComponents.nativeFrameDeck c U R n g) (WeilConjectures.CurveTrace.ParallelComponents.perfectFrameDeck c U R n hn g)
    (WeilConjectures.CurveTrace.ParallelComponents.nativeFramePerfectDeck_square c U R n hn g)]

end WeilConjectures.CurveTrace.ParallelComponents

end


