-- Prove2me | Definitions.hex_04.hex_73.Def_WeilConjectures_CurveTrace_PerfectDescendedHom
-- name    : WeilConjectures_CurveTrace_PerfectDescendedHom
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:28.201129+00:00
-- url     : https://prove2.me/theorems/047398d6-f129-57cf-b039-ff27559c3094
-- title:
--   Derived global sections of the sheaf of equivariant homomorphisms into the geometric regular sheaf of a frame cover, as $\operatorname{Hom}$ from the module into the perfect complex
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ proper, smooth of relative dimension $1$ and geometrically integral, $U\subset X$ an open subscheme, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group and $R$ a finite frame cover of $L$ with values in $M$. Let $G=\operatorname{Aut}(M)$, $n\neq0$ an integer invertible in $k$ and $\Lambda=(\mathbb Z/n)[G]$. Write $j_!\mathcal R$ for the extension by zero to $X$ of the regular sheaf of the cover with coefficients $\mathbb Z/n$, with its $G$-action, and $\pi\colon X_{\bar k}\to X$ for the projection. Let $Q$ be a finite $\Lambda$-module.
--
--   - `FrameShriek.descendedRegularAction`: the sheaf $\pi^*j_!\mathcal R$ on $X_{\bar k}$ with its $G$-action (an abbreviation).
--   - `FrameShriek.descendedHomCoefficients`: the sheaf on $X_{\bar k}$ of additive $G$-equivariant maps from $Q$ to $\pi^*j_!\mathcal R$.
--   - `FrameShriek.pullbackHomCoefficientsIso`: the isomorphism between $\pi^*$ of the sheaf of equivariant maps $Q\to j_!\mathcal R$ and `descendedHomCoefficients`.
--   - `FrameShriek.descendedHomModel`: the complex of abelian groups $\operatorname{Hom}_\Lambda(Q,P^\bullet)$, where $P^\bullet$ is the complex of $\Lambda$-modules `descendedPerfectComplex c U R n hn`.
--   - `FrameShriek.descendedHomDerivedIso`: an isomorphism, in the derived category of abelian groups, between $R\Gamma(X_{\bar k},-)$ of `descendedHomCoefficients` and `descendedHomModel`.
--
--   **Formalization Note.** Schemes, $k$, $M$, $Q$ are in universe $0$. The last isomorphism composes the comparison of derived global sections with $\operatorname{Hom}_\Lambda(Q,-)$ of the group complex of $\pi^*j_!\mathcal R$, and the homotopy equivalence between that complex and $P^\bullet$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `descendedRegularAction`, `descendedHomCoefficients`, `pullbackHomCoefficientsIso`; `[SmoothOfRelativeDimension 1 c]` is not a hypothesis of `descendedRegularAction`, `descendedHomCoefficients`, `pullbackHomCoefficientsIso`; `[IsProper c]` is not a hypothesis of `descendedRegularAction`, `descendedHomCoefficients`, `pullbackHomCoefficientsIso`; `[GeometricallyIntegral c]` is not a hypothesis of `descendedRegularAction`, `descendedHomCoefficients`, `pullbackHomCoefficientsIso`; `[Finite M]` is not a hypothesis of `descendedRegularAction`; `[NeZero n]` is not a hypothesis of `descendedRegularAction`, `descendedHomCoefficients`, `pullbackHomCoefficientsIso`; `[Finite Q]` is not a hypothesis of `descendedHomModel`; `(hn : (n : k) ≠ 0)` is not a hypothesis of `descendedRegularAction`, `descendedHomCoefficients`, `pullbackHomCoefficientsIso`.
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
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_65.hex_eb.Def_WeilConjectures_CurveTrace_PerfectCompactCoefficientHom
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_9a.hex_51.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameConditionsHeavy1
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_0a.hex_2c.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModules
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
import Definitions.hex_4d.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
import Definitions.hex_6a.hex_58.Def_WeilConjectures_CurveTrace_PerfectGlobalModuleHomComparison
import Definitions.hex_be.hex_5f.Def_WeilConjectures_CurveTrace_PerfectGroupAlgebraInjective
import Definitions.hex_55.hex_1f.Def_WeilConjectures_CurveTrace_PerfectModuleHomFunctor
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.fibre_additive

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
  (Q : ModuleCat.{0} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)) [Finite Q]

abbrev _root_.WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf (WeilConjectures.Etale.geom c)) (WeilConjectures.CurveTrace.FrameCover.Group M) :=
  ⟨WeilConjectures.CurveTrace.descendedCoefficient c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n),
    WeilConjectures.CurveTrace.descendedCoefficientAction c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) (WeilConjectures.CurveTrace.FrameShriek.action U R n)⟩

def _root_.WeilConjectures.CurveTrace.FrameShriek.descendedHomCoefficients : FiniteFields.Etale.SmallEtaleAbelianSheaf (WeilConjectures.Etale.geom c) :=
  (WeilConjectures.CurveTrace.FiniteHom.functor (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q)).obj
    (WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n)

def _root_.WeilConjectures.CurveTrace.FrameShriek.pullbackHomCoefficientsIso :
    (FiniteFields.Etale.smallEtalePullback (pullback.fst c (WeilConjectures.Etale.toBase k))).obj (WeilConjectures.CurveTrace.FrameShriek.homCoefficients U R n Q) ≅
      WeilConjectures.CurveTrace.FrameShriek.descendedHomCoefficients c U R n Q :=
  WeilConjectures.CurveTrace.FiniteHom.comparisonIso (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q)
    (FiniteFields.Etale.smallEtalePullback (pullback.fst c (WeilConjectures.Etale.toBase k))) (WeilConjectures.CurveTrace.FrameShriek.coefficientAction U R n)

def _root_.WeilConjectures.CurveTrace.FrameShriek.descendedHomModel : CochainComplex Ab.{1} ℤ :=
  ((WeilConjectures.CurveTrace.moduleLinearHom Q).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

def _root_.WeilConjectures.CurveTrace.FrameShriek.descendedHomDerivedIso :
    DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus
        (WeilConjectures.CurveTrace.FrameShriek.descendedHomCoefficients c U R n Q)))) ≅
      DerivedCategory.Q.obj (WeilConjectures.CurveTrace.FrameShriek.descendedHomModel c U R n hn Q) := by
  let : Finite (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) :=
    WeilConjectures.CurveTrace.GroupAlgebra.finiteAlgebra (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M)
  let e := (WeilConjectures.CurveTrace.moduleLinearHom Q).mapHomotopyEquiv (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectEquiv c U R n hn)
  let : QuasiIso e.hom := e.quasiIso_hom
  exact WeilConjectures.CurveTrace.FiniteHom.globalHomDerivedIso (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q)
      (WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n) n
      (WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n (WeilConjectures.CurveTrace.FrameShriek.killed U R n))
      (fun x => WeilConjectures.CurveTrace.FrameShriek.injective_pullback_fibre U R n (pullback.fst c (WeilConjectures.Etale.toBase k)) (WeilConjectures.Etale.geomPt (WeilConjectures.Etale.geom c) x)) ≪≫
    DerivedCategory.Q.mapIso (WeilConjectures.CurveTrace.FiniteHom.globalModuleHomIso (WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n) n
      (WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n (WeilConjectures.CurveTrace.FrameShriek.killed U R n)) Q) ≪≫
    (asIso (DerivedCategory.Q.map e.hom)).symm

end WeilConjectures.CurveTrace.FrameShriek

end


