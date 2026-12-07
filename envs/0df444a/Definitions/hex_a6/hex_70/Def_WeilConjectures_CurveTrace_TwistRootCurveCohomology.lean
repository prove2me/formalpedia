-- Prove2me | Definitions.hex_a6.hex_70.Def_WeilConjectures_CurveTrace_TwistRootCurveCohomology
-- name    : WeilConjectures_CurveTrace_TwistRootCurveCohomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:57:24.036595+00:00
-- url     : https://prove2.me/theorems/a670185a-3f37-5ffb-9b9a-93f2e84b8215
-- title:
--   Cohomology of a complex of $\mathbb Z/\ell^m$-modules derived-isomorphic to $R\Gamma$ of the constant sheaf, as étale cohomology; cohomology systems of smooth proper curves over $\bar{\mathbb F}_q$
-- statement:
--   First part. Let $Y$ be a scheme, $\ell$ a prime, $\nu$ a natural number, $\Lambda=\mathbb Z/\ell^{\nu+1}$ with constant sheaf $\underline\Lambda_Y$ on the small étale site, $P$ a complex (indexed by $\mathbb Z$) of $\Lambda$-modules, and $i$ an isomorphism, in the derived category of abelian groups, between the derived global sections of $\underline\Lambda_Y$ and the class of the complex of abelian groups underlying $P$.
--
--   - `Twist.rootModelNativeHomologyIso`: for an integer $q$, the isomorphism between the abelian group underlying $H^q(P)$ and the degree-$q$ cohomology of the derived global sections of $\underline\Lambda_Y$, induced by $i$.
--   - `Twist.rootModelCohomologyEquiv`: for a natural number $q$, the $\Lambda$-linear isomorphism between $H^q(P)$ and the étale cohomology group `Etale.Hfin ℓ Y ν q`, that is $H^q(Y_{\text{ét}},\Lambda)$, obtained from the previous isomorphism and `globalDerivedCohomologyEquiv`.
--
--   Second part. Let $k$ be a finite field of characteristic $p$, $C$ an integral scheme, $d\colon C\to\operatorname{Spec}\bar k$ a proper morphism, smooth of relative dimension $1$, and $\ell\ne p$ a prime.
--
--   - `Twist.rootCurveSystems`: the structure `Etale.CurveCohSystems ℓ C` (free systems of ranks $1$, $2g$, $1$ for the cohomology of $C$ with coefficients $\mathbb Z/\ell^{\nu+1}$ in degrees $0$, $1$, $2$, with vanishing in degrees at least $3$) given by `Etale.curveCohSystems` for $d$.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`, modules in universe $1$; $\bar k$ is Mathlib's `AlgebraicClosure k`. The file also declares an endomorphism $\varphi$ of $P$, an isomorphism $f\colon Y\to Y$ and a compatibility hypothesis between them as variables; no declaration of this bundle uses them.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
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
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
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
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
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
import Mathlib.CategoryTheory.Shift.ShiftedHom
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
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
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
import Definitions.hex_e2.hex_52.Def_WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_bb.hex_2b.Def_WeilConjectures_Etale_CurvePic0Facts
import Definitions.hex_ba.hex_38.Def_WeilConjectures_Etale_CurvePic0FactsHeavy
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section General

variable (Y : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable (P : CochainComplex (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) ℤ)
  (i : DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam ℓ ν))))) ≅
    DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P))


def _root_.WeilConjectures.CurveTrace.Twist.rootModelNativeHomologyIso (q : ℤ) :
    (forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).obj (P.homology q) ≅
      (DerivedCategory.Plus.homologyFunctor Ab.{1} q).obj
        (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
          (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam ℓ ν))))) :=
  ((P.sc q).mapHomologyIso (forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1})).symm ≪≫
    ((DerivedCategory.homologyFunctor Ab.{1} q).mapIso i ≪≫
      (DerivedCategory.homologyFunctorFactors Ab.{1} q).app _).symm

set_option maxHeartbeats 500000 in

def _root_.WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv (q : ℕ) :
    P.homology (q : ℤ) ≃ₗ[ZMod (ℓ ^ (ν + 1))] WeilConjectures.Etale.Hfin ℓ Y ν q := by
  let e : P.homology (q : ℤ) ≃+ WeilConjectures.Etale.Hfin ℓ Y ν q :=
    (WeilConjectures.CurveTrace.Twist.rootModelNativeHomologyIso Y ℓ ν P i (q : ℤ)).addCommGroupIsoToAddEquiv.trans
      (WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedCohomologyEquiv (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam ℓ ν)) q)
  exact { toAddEquiv := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }

variable (φ : End P) (f : Y ⟶ Y) [IsIso f]
  (hf : DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f
      (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam ℓ ν)) (WeilConjectures.Etale.constIso f (WeilConjectures.Etale.Lam ℓ ν)).hom) ≫ i.hom = i.hom ≫
    DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ))

end General

section Curve

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {C : Scheme.{0}} [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d] (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (ν : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb


def _root_.WeilConjectures.CurveTrace.Twist.rootCurveSystems : WeilConjectures.Etale.CurveCohSystems ℓ C :=
  have : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  WeilConjectures.Etale.curveCohSystems d p (WeilConjectures.Etale.algebraicClosure_pow_eq_self p) ℓ (WeilConjectures.Etale.natCast_ne_zero_algebraicClosure p hℓp)

end Curve

end WeilConjectures.CurveTrace.Twist

end


