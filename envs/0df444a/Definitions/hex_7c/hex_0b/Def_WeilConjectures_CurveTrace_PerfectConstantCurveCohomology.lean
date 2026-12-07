-- Prove2me | Definitions.hex_7c.hex_0b.Def_WeilConjectures_CurveTrace_PerfectConstantCurveCohomology
-- name    : WeilConjectures_CurveTrace_PerfectConstantCurveCohomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:09:21.870173+00:00
-- url     : https://prove2.me/theorems/7c0b161c-3f67-5b69-8689-4c01a4b48b56
-- title:
--   Cohomology with coefficients $\mathbb Z/\ell^{\nu+1}$ of a smooth proper curve over $\bar{\mathbb F}_q$ is finite free, and so is the cohomology of any complex of modules computing it
-- statement:
--   Let $k$ be a finite field of characteristic $p$, $c\colon X\to\operatorname{Spec}k$ proper, smooth of relative dimension $1$ and geometrically integral, $X_{\bar k}$ its base change to an algebraic closure, $\ell\neq p$ a prime, $\nu\ge0$ and $\Lambda=\mathbb Z/\ell^{\nu+1}$.
--
--   - `constantCurveHfin_free`, `constantCurveHfin_finite`: for every $q\ge0$, $H^q(X_{\bar k,\mathrm{et}},\Lambda)$ is a free and finite $\Lambda$-module.
--
--   Let $P$ be a complex of $\Lambda$-modules indexed by $\mathbb Z$ and $i$ an isomorphism, in the derived category of abelian groups, between $R\Gamma(X_{\bar k},\underline\Lambda)$ and the abelian complex underlying $P$.
--
--   - `constantCurveModelNativeHomologyIso`: the induced isomorphism between the abelian group underlying $H^q(P)$ and the $q$-th cohomology of $R\Gamma(X_{\bar k},\underline\Lambda)$.
--   - `constantCurveModelCohomologyEquiv`: for $q\ge0$, the resulting $\Lambda$-linear isomorphism $H^q(P)\cong H^q(X_{\bar k,\mathrm{et}},\Lambda)$.
--   - `constantCurveModel_zero_outside`: $H^q(P)=0$ for $q<0$ and for $q>2$.
--   - `constantCurveModel_homology_free`, `constantCurveModel_homology_finite`: every $H^q(P)$ is a free and finite $\Lambda$-module.
--
--   **Formalization Note.** Schemes and $k$ are in universe $0$. The published file carries a local heartbeat limit (`maxHeartbeats 600000`) in front of `constantCurveModelCohomologyEquiv`, absent from the project's source; it changes nothing in the statement. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `constantCurveModelNativeHomologyIso`, `constantCurveModelCohomologyEquiv`; `[CharP k p]` is not a hypothesis of `constantCurveModelNativeHomologyIso`, `constantCurveModelCohomologyEquiv`; `[SmoothOfRelativeDimension 1 c]` is not a hypothesis of `constantCurveModelNativeHomologyIso`, `constantCurveModelCohomologyEquiv`; `[IsProper c]` is not a hypothesis of `constantCurveModelNativeHomologyIso`, `constantCurveModelCohomologyEquiv`; `[GeometricallyIntegral c]` is not a hypothesis of `constantCurveModelNativeHomologyIso`, `constantCurveModelCohomologyEquiv`.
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
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Trace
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_e2.hex_52.Def_WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
import Definitions.hex_8e.hex_40.Def_WeilConjectures_CurveTrace_TwistFiniteSystemTrace
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_bb.hex_2b.Def_WeilConjectures_Etale_CurvePic0Facts
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_95.hex_52.Def_WeilConjectures_Etale_GeomCurveSystemsHeavy
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (ν : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

include hℓp in
theorem _root_.WeilConjectures.CurveTrace.constantCurveHfin_free (q : ℕ) :
    Module.Free (ZMod (ℓ ^ (ν + 1))) (WeilConjectures.Etale.Hfin ℓ (WeilConjectures.Etale.geom c) ν q) := by
  let D := WeilConjectures.Etale.geomCohSystems p c ℓ hℓp
  by_cases h0 : q = 0
  · subst q
    exact Module.Free.of_equiv (WeilConjectures.CurveTrace.Twist.systemLevelLinearEquiv D.S0 ν).symm
  by_cases h1 : q = 1
  · subst q
    exact Module.Free.of_equiv (WeilConjectures.CurveTrace.Twist.systemLevelLinearEquiv D.S1 ν).symm
  by_cases h2 : q = 2
  · subst q
    exact Module.Free.of_equiv (WeilConjectures.CurveTrace.Twist.systemLevelLinearEquiv D.S2 ν).symm
  have := D.vanish q (by omega) ν
  infer_instance

include hℓp in
theorem _root_.WeilConjectures.CurveTrace.constantCurveHfin_finite (q : ℕ) :
    Module.Finite (ZMod (ℓ ^ (ν + 1))) (WeilConjectures.Etale.Hfin ℓ (WeilConjectures.Etale.geom c) ν q) := by
  let D := WeilConjectures.Etale.geomCohSystems p c ℓ hℓp
  by_cases h0 : q = 0
  · subst q
    exact Module.Finite.equiv (WeilConjectures.CurveTrace.Twist.systemLevelLinearEquiv D.S0 ν).symm
  by_cases h1 : q = 1
  · subst q
    exact Module.Finite.equiv (WeilConjectures.CurveTrace.Twist.systemLevelLinearEquiv D.S1 ν).symm
  by_cases h2 : q = 2
  · subst q
    exact Module.Finite.equiv (WeilConjectures.CurveTrace.Twist.systemLevelLinearEquiv D.S2 ν).symm
  have := D.vanish q (by omega) ν
  infer_instance

variable (P : CochainComplex (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) ℤ)
  (i : DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus
        (WeilConjectures.Etale.const (WeilConjectures.Etale.geom c) (WeilConjectures.Etale.Lam ℓ ν))))) ≅
    DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P))


def _root_.WeilConjectures.CurveTrace.constantCurveModelNativeHomologyIso (q : ℤ) :
    (forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).obj (P.homology q) ≅
      (DerivedCategory.Plus.homologyFunctor Ab.{1} q).obj
        (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
          (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus
            (WeilConjectures.Etale.const (WeilConjectures.Etale.geom c) (WeilConjectures.Etale.Lam ℓ ν))))) :=
  ((P.sc q).mapHomologyIso (forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1})).symm ≪≫
    ((DerivedCategory.homologyFunctor Ab.{1} q).mapIso i ≪≫
      (DerivedCategory.homologyFunctorFactors Ab.{1} q).app _).symm

set_option maxHeartbeats 600000 in

def _root_.WeilConjectures.CurveTrace.constantCurveModelCohomologyEquiv (q : ℕ) :
    P.homology (q : ℤ) ≃ₗ[ZMod (ℓ ^ (ν + 1))] WeilConjectures.Etale.Hfin ℓ (WeilConjectures.Etale.geom c) ν q := by
  let e : P.homology (q : ℤ) ≃+ WeilConjectures.Etale.Hfin ℓ (WeilConjectures.Etale.geom c) ν q :=
    (WeilConjectures.CurveTrace.constantCurveModelNativeHomologyIso c ℓ ν P i (q : ℤ)).addCommGroupIsoToAddEquiv.trans
      (WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedCohomologyEquiv (WeilConjectures.Etale.const (WeilConjectures.Etale.geom c) (WeilConjectures.Etale.Lam ℓ ν)) q)
  exact { toAddEquiv := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }

include c i hℓp in
theorem _root_.WeilConjectures.CurveTrace.constantCurveModel_zero_outside (q : ℤ) (hq : q < 0 ∨ 2 < q) :
    Subsingleton (P.homology q) := by
  rcases hq with hq | hq
  · let A := WeilConjectures.Etale.const (WeilConjectures.Etale.geom c) (WeilConjectures.Etale.Lam ℓ ν)
    let j := (WeilConjectures.CurveTrace.constantCurveModelNativeHomologyIso c ℓ ν P i q) ≪≫
      (DerivedCategory.homologyFunctor Ab.{1} q).mapIso (WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedIso A) ≪≫
        (DerivedCategory.homologyFunctorFactors Ab.{1} q).app (WeilConjectures.CurveTrace.CompactSupportModel.globalComplex A)
    have hz := (WeilConjectures.CurveTrace.CompactSupportModel.globalComplex A).isZero_of_isGE 0 q hq
    exact ⟨fun a b => j.addCommGroupIsoToAddEquiv.injective
      ((AddCommGrpCat.subsingleton_of_isZero hz).elim _ _)⟩
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
    have := (WeilConjectures.Etale.geomCohSystems p c ℓ hℓp).vanish q (by omega) ν
    exact ⟨fun a b => (WeilConjectures.CurveTrace.constantCurveModelCohomologyEquiv c ℓ ν P i q).injective
      (Subsingleton.elim _ _)⟩

include c i hℓp in
theorem _root_.WeilConjectures.CurveTrace.constantCurveModel_homology_free (q : ℤ) :
    Module.Free (ZMod (ℓ ^ (ν + 1))) (P.homology q) := by
  by_cases hq : q < 0
  · have := WeilConjectures.CurveTrace.constantCurveModel_zero_outside p c ℓ hℓp ν P i q (Or.inl hq)
    infer_instance
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
    have := WeilConjectures.CurveTrace.constantCurveHfin_free p c ℓ hℓp ν q
    exact Module.Free.of_equiv (WeilConjectures.CurveTrace.constantCurveModelCohomologyEquiv c ℓ ν P i q).symm

include c i hℓp in
theorem _root_.WeilConjectures.CurveTrace.constantCurveModel_homology_finite (q : ℤ) :
    Module.Finite (ZMod (ℓ ^ (ν + 1))) (P.homology q) := by
  by_cases hq : q < 0
  · have := WeilConjectures.CurveTrace.constantCurveModel_zero_outside p c ℓ hℓp ν P i q (Or.inl hq)
    infer_instance
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
    have := WeilConjectures.CurveTrace.constantCurveHfin_finite p c ℓ hℓp ν q
    exact Module.Finite.equiv (WeilConjectures.CurveTrace.constantCurveModelCohomologyEquiv c ℓ ν P i q).symm

end WeilConjectures.CurveTrace

end


