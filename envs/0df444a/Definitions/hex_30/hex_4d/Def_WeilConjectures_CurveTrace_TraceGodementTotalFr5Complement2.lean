-- Prove2me | Definitions.hex_30.hex_4d.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr5Complement2
-- name    : WeilConjectures_CurveTrace_TraceGodementTotalFr5Complement2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:34:34.251811+00:00
-- url     : https://prove2.me/theorems/304d4e3e-8bbc-52bc-9fe3-78ceb283158e
-- title:
--   A natural endomorphism of the functor of total Godement sections of the extension by zero to $X_{\bar\kappa}$ of a complex of sheaves on an open, built from the Frobenius maps on coefficients
-- statement:
--   Let $\kappa$ be a finite field of characteristic $p$, $c\colon X\to\operatorname{Spec}\kappa$ a morphism, $j\colon U\to X$ an open immersion and $n$ a natural number. Let $X_{\bar\kappa}$ be the base change of $X$ to an algebraic closure and $\tau$ the automorphism `Etale.tauSigma p c` of $X_{\bar\kappa}$. For a scheme $Y$, `CoefficientComplex.Category Y n` is the category of complexes of abelian sheaves on the small étale site of $Y$ killed by $n$ and `totalFunctor Y n` sends such a complex to the total complex of $\mathbb Z/n$-modules of global sections of its Godement resolutions. The functor `Trace.totalModel n c j` sends a complex $P$ of sheaves of $\mathbb Z/n$-modules on $U$ to `totalFunctor` of the complex on $X_{\bar\kappa}$ obtained by pulling $P$ back to the geometric open and extending by zero (`shriekPullComplex`, then `toStrictComplex`).
--
--   - `Trace.shriekPullBetaAbAll_naturality`: the maps `shriekPullBetaAbAll n p c j P`, from the pullback by $\tau^{-1}$ of the complex of abelian sheaves attached to $P$ to that complex, are natural in $P$.
--   - `Trace.totalFrNatGen`: let $A\colon\mathcal X\to\mathcal Y$ and $B\colon\mathcal Y\to$ `Category Y n` be functors, $\sigma$ an isomorphism $Y\to Y$, and $\beta_P\colon\sigma^*B(A(P))\to B(A(P))$ a family of morphisms of complexes of abelian sheaves, natural in $P$. This is the natural endomorphism of the composite of $A$, $B$ and `totalFunctor Y n` whose component at $P$ is `totalFrLam n σ (B(A(P))) β_P`.
--   - `Trace.totalFrSecPlusIsoGen`: for such $A$, $B$, an object $P$ and an integer $a$ below which the terms of $B(A(P))$ vanish, the isomorphism `totalFrSecPlusIso` between the complex of global sections of the total Godement resolution of $B(A(P))$ and the value at $P$ of that composite.
--   - `Trace.totalFrNat`: the natural endomorphism of `totalModel n c j` given by `totalFrNatGen` for $\sigma=\tau^{-1}$ and $\beta=$ `shriekPullBetaAbAll`.
--
--   **Formalization Note.** Schemes are in universe $0$, $\kappa$ in `Type`; the categories $\mathcal X$, $\mathcal Y$ are universe polymorphic. The suffix `Complement2` records that this bundle is one part of a file cut into several bundles. The file states no property of `totalFrNat` beyond its definition.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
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
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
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
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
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
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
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
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor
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
import Mathlib.Data.Int.Interval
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
import Mathlib.LinearAlgebra.TensorProduct.Associator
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
import Mathlib.Tactic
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
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_6f.hex_e5.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeTotalAcyclic
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase
import Definitions.hex_27.hex_01.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr2
import Definitions.hex_c9.hex_d0.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr4
import Definitions.hex_8c.hex_16.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr5
import Definitions.hex_3a.hex_e2.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr5Complement
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

section TotalFrPlus

variable {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

end TotalFrPlus

section TotalFrModel


lemma _root_.WeilConjectures.CurveTrace.Trace.shriekPullBetaAbAll_naturality {P P' : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ} (g : P ⟶ P') :
    ((FiniteFields.Etale.smallEtalePullback (inv (WeilConjectures.Etale.tauSigma p c))).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.toStrictComplex (WeilConjectures.Etale.geom c) n).map ((WeilConjectures.CurveTrace.Trace.shriekPullComplex n c j).map g)).hom ≫
      WeilConjectures.CurveTrace.Trace.shriekPullBetaAbAll n p c j P' =
    WeilConjectures.CurveTrace.Trace.shriekPullBetaAbAll n p c j P ≫
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.toStrictComplex (WeilConjectures.Etale.geom c) n).map ((WeilConjectures.CurveTrace.Trace.shriekPullComplex n c j).map g)).hom := by
  rw [WeilConjectures.CurveTrace.Trace.totalFr_toStrictComplex_map_hom, WeilConjectures.CurveTrace.Trace.shriekPullBetaAbAll_def, WeilConjectures.CurveTrace.Trace.shriekPullBetaAbAll_def]
  rw [← Category.assoc, WeilConjectures.CurveTrace.Trace.shriekPull_pullForgetHC_inv_naturality, Category.assoc, ← Functor.map_comp,
    WeilConjectures.CurveTrace.Trace.shriekPullBeta_complex_naturality, Functor.map_comp] <;>
    simp only [Category.assoc]


def _root_.WeilConjectures.CurveTrace.Trace.totalFrNatGen {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]
    (A : 𝒳 ⥤ 𝒴) (B : 𝒴 ⥤ WeilConjectures.CurveTrace.CoefficientComplex.Category Y n)
    (β : ∀ P, ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (B.obj (A.obj P)).obj ⟶ (B.obj (A.obj P)).obj)
    (hβ : ∀ {P P'} (g : P ⟶ P'), ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (B.map (A.map g)).hom ≫ β P' = β P ≫ (B.map (A.map g)).hom) :
    A ⋙ B ⋙ WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor Y n ⟶ A ⋙ B ⋙ WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor Y n where
  app P := WeilConjectures.CurveTrace.Trace.totalFrLam n σ (B.obj (A.obj P)) (β P)
  naturality P P' g := WeilConjectures.CurveTrace.Trace.totalFrLam_naturality n σ (B.map (A.map g)) _ _ (hβ g)


def _root_.WeilConjectures.CurveTrace.Trace.totalFrSecPlusIsoGen {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {Y : Scheme.{0}}
    (A : 𝒳 ⥤ 𝒴) (B : 𝒴 ⥤ WeilConjectures.CurveTrace.CoefficientComplex.Category Y n) (P : 𝒳) (a : ℤ)
    [(B.obj (A.obj P)).obj.IsStrictlyGE a] :
    ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).mapCochainComplexPlus.obj (WeilConjectures.CurveTrace.CoefficientComplex.nativeSheafTotalPlus Y n (B.obj (A.obj P)) a)).obj ≅
      (A ⋙ B ⋙ WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor Y n).obj P :=
  WeilConjectures.CurveTrace.Trace.totalFrSecPlusIso n (B.obj (A.obj P)) a


def _root_.WeilConjectures.CurveTrace.Trace.totalFrNat : WeilConjectures.CurveTrace.Trace.totalModel n c j ⟶ WeilConjectures.CurveTrace.Trace.totalModel n c j :=
  WeilConjectures.CurveTrace.Trace.totalFrNatGen n (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.Trace.shriekPullComplex n c j) (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.toStrictComplex (WeilConjectures.Etale.geom c) n)
    (WeilConjectures.CurveTrace.Trace.shriekPullBetaAbAll n p c j) (fun g ↦ WeilConjectures.CurveTrace.Trace.shriekPullBetaAbAll_naturality n p c j g)

end TotalFrModel

end WeilConjectures.CurveTrace.Trace

end


