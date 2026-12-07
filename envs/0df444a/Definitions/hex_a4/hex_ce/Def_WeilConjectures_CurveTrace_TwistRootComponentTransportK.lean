-- Prove2me | Definitions.hex_a4.hex_ce.Def_WeilConjectures_CurveTrace_TwistRootComponentTransportK
-- name    : WeilConjectures_CurveTrace_TwistRootComponentTransportK
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:48:59.043993+00:00
-- url     : https://prove2.me/theorems/a4ce7cfd-a9c6-5eab-bd18-61ebbc793c4c
-- title:
--   Compatibility of maps $j_!(\pi\iota)_*\underline A\to f_*G$ with self-maps of cartesian squares, from a canonical map on $\pi_*\underline A$; the case of $G$ restricting to a constant sheaf
-- statement:
--   Sheaves are abelian sheaves on small étale sites; $\underline A$ is a constant sheaf with value an abelian group $A$; $j_!$ is extension by zero and $a^{\mathrm r}$ restriction along an étale morphism; `can f A` is the canonical map $\underline A\to f_*\underline A$; `bcTheta` and `bcMap` are base change maps of cartesian squares, `shriekCartesianIso` and `restrCartesianPushforwardIso` the isomorphisms exchanging extension by zero with pullback and restriction with pushforward; `GaloisPush.IsCanonical` is the property of a map $\sigma^*\pi_*\underline A_T\to\pi_*\underline A_T$ defined in another bundle.
--
--   Let $\pi\colon T\to O$ and $\iota\colon Y\to T$ be morphisms of schemes.
--
--   - `GaloisPush.compOut`: the morphism $\pi_*\underline A_T\to(\pi\circ\iota)_*\underline A_Y$ given by $\pi_*$ of `can ι A` and the isomorphism for the pushforward along a composite.
--   - `GaloisPush.compOut_canonical`: let $F$, $\sigma$, $\beta'$ be self-maps of $T$, $O$, $Y$ with cartesian squares $H_F$ (formed by $F$, $\pi$, $\pi$, $\sigma$) and $H_\iota$ (formed by $\beta'$, $\iota$, $\iota$, $F$), and $\psi$ a map with the property `IsCanonical A H_F`. Then the unit of the adjunction for $\sigma$ followed by $\sigma_*(\psi$ then `compOut`$)$ equals `compOut`, followed by $(\pi\circ\iota)_*$ of the canonical map along $\beta'$ and by `bcTheta` of the vertically pasted square at $\underline A_Y$.
--   - `GaloisPush.component_transport`: let moreover $j\colon O\to X$ and $a\colon Y\to C$ be étale, $f\colon C\to X$ a morphism such that $\pi\circ\iota$, $a$, $j$, $f$ form a cartesian square, and $u$, $\beta$ self-maps of $X$, $C$ with cartesian squares $H_j$ (formed by $\sigma$, $j$, $j$, $u$), $H_f$ (formed by $\beta$, $f$, $f$, $u$) and $H_a$ (formed by $\beta'$, $a$, $a$, $\beta$). Let $G$ be a sheaf on $C$, $\varphi\colon\underline A_Y\to a^{\mathrm r}G$ and $v\colon\beta^*G\to G$ morphisms such that $\varphi$ followed by $a^{\mathrm r}$ of the adjunct $G\to\beta_*G$ of $v$ and by `restrCartesianPushforwardIso` of $H_a$ equals the canonical map of $\underline A_Y$ along $\beta'$ followed by $\beta'_*\varphi$. Let $E_1\colon j_!(\pi\circ\iota)_*\underline A_Y\to f_*G$ be a morphism whose adjunct under the adjunction between $j_!$ and restriction is $(\pi\circ\iota)_*\varphi$ followed by the inverse of `restrCartesianPushforwardIso` of the first square. Then `shriekCartesianIso` of $H_j$ followed by $j_!\psi$, $j_!$ of `compOut` and $E_1$ equals $u^*$ of ($j_!$ of `compOut` followed by $E_1$), followed by `bcMap` of $H_f$ at $G$ and by $f_*v$.
--   - `GaloisPush.supportPhi`: for $a\colon Y\to C$ étale and a morphism $f_G\colon G\to\underline A_C$ whose restriction along $a$ is an isomorphism, the morphism $\underline A_Y\to a^{\mathrm r}G$ composed of the isomorphism $\underline A_Y\cong a^{\mathrm r}\underline A_C$ and of the inverse of $a^{\mathrm r}f_G$.
--   - `GaloisPush.support_hv`: with a cartesian square $H_a$ as above, if $v\colon\beta^*G\to G$ satisfies $f_G\circ v=(\beta^*\underline A_C\cong\underline A_C)\circ\beta^*f_G$, then $\varphi=$ `supportPhi` and $v$ satisfy the compatibility required in `component_transport`.
--
--   **Formalization Note.** Schemes are in universe $0$, $A$ in universe $1$. The hypothesis $H_\iota$ is included explicitly in `component_transport`. A local notation `adj` is declared. The suffix `K` and the name of the bundle are those of the file it was cut from. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(h : IsPullback (ι ≫ π) a j f)` is not a hypothesis of `compOut`, `compOut_canonical`, `supportPhi`, `support_hv`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_eb.hex_44.Def_WeilConjectures_CurveTrace_ConstantBaseChange
import Definitions.hex_7c.hex_09.Def_WeilConjectures_CurveTrace_ConstantBaseChangeComplement
import Definitions.hex_2f.hex_eb.Def_WeilConjectures_CurveTrace_SemilinearShriekTransport
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_0b.hex_fb.Def_WeilConjectures_CurveTrace_TwistRootMixedClosedForm
import Definitions.hex_c5.hex_84.Def_WeilConjectures_CurveTrace_TwistRootPushCoherence
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.GaloisPush

open WeilConjectures.CurveTrace.ConstantBaseChange WeilConjectures.CurveTrace.ParallelComponents.Pasting

set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction

variable {X O T Y C : Scheme.{0}} {j : O ⟶ X} [Etale j] {π : T ⟶ O} {ι : Y ⟶ T} {a : Y ⟶ C} [Etale a]
  {f : C ⟶ X} (h : IsPullback (ι ≫ π) a j f) {u : X ⟶ X} {σ : O ⟶ O} {F : T ⟶ T} {β : C ⟶ C}
  {β' : Y ⟶ Y} (Hj : IsPullback σ j j u) (HF : IsPullback F π π σ) (Hι : IsPullback β' ι ι F)
  (Hf : IsPullback β f f u) (Ha : IsPullback β' a a β) (A : Ab.{1})


def _root_.WeilConjectures.CurveTrace.GaloisPush.compOut : (FiniteFields.Etale.smallEtalePushforward π).obj (WeilConjectures.Etale.const T A) ⟶ (FiniteFields.Etale.smallEtalePushforward (ι ≫ π)).obj (WeilConjectures.Etale.const Y A) :=
  (FiniteFields.Etale.smallEtalePushforward π).map (WeilConjectures.CurveTrace.ConstantBaseChange.can ι A) ≫ (FiniteFields.Etale.smallEtalePushforwardComp ι π).hom.app (WeilConjectures.Etale.const Y A)


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.compOut_canonical {ψ} (hψ : WeilConjectures.CurveTrace.GaloisPush.IsCanonical A HF ψ) :
    (adj σ).unit.app _ ≫ (FiniteFields.Etale.smallEtalePushforward σ).map (ψ ≫ WeilConjectures.CurveTrace.GaloisPush.compOut (ι := ι) (π := π) A) =
      WeilConjectures.CurveTrace.GaloisPush.compOut A ≫ (FiniteFields.Etale.smallEtalePushforward (ι ≫ π)).map ((adj β').unit.app (WeilConjectures.Etale.const Y A) ≫
        (FiniteFields.Etale.smallEtalePushforward β').map (WeilConjectures.Etale.constIso β' A).hom) ≫ (WeilConjectures.Etale.bcTheta (Hι.paste_vert HF)).app (WeilConjectures.Etale.const Y A) := by
  have V := WeilConjectures.CurveTrace.GaloisPush.bcTheta_paste_vert Hι HF (WeilConjectures.Etale.const Y A)
  have nC := (FiniteFields.Etale.smallEtalePushforwardComp ι π).hom.naturality (WeilConjectures.CurveTrace.ConstantBaseChange.can β' A)
  have nθ := (WeilConjectures.Etale.bcTheta HF).naturality (WeilConjectures.CurveTrace.ConstantBaseChange.can ι A)
  have ct := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward π).map z) (WeilConjectures.CurveTrace.GaloisPush.can_theta Hι A)
  have hc : (adj β').unit.app (WeilConjectures.Etale.const Y A) ≫ (FiniteFields.Etale.smallEtalePushforward β').map (WeilConjectures.Etale.constIso β' A).hom = WeilConjectures.CurveTrace.ConstantBaseChange.can β' A := rfl
  rw [WeilConjectures.CurveTrace.GaloisPush.IsCanonical] at hψ
  rw [hc]
  simp only [Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc] at nC nθ ct V hψ
  simp only [WeilConjectures.CurveTrace.GaloisPush.compOut, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← reassoc_of% nC, V, reassoc_of% hψ, ← reassoc_of% nθ, reassoc_of% ct]

include Hι in

theorem _root_.WeilConjectures.CurveTrace.GaloisPush.component_transport {ψ} (hψ : WeilConjectures.CurveTrace.GaloisPush.IsCanonical A HF ψ) {G : FiniteFields.Etale.SmallEtaleAbelianSheaf C}
    (φ : WeilConjectures.Etale.const Y A ⟶ (WeilConjectures.Etale.restr a).obj G) (v : (FiniteFields.Etale.smallEtalePullback β).obj G ⟶ G)
    (hv : φ ≫ (WeilConjectures.Etale.restr a).map ((adj β).unit.app G ≫ (FiniteFields.Etale.smallEtalePushforward β).map v) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso a β β' a Ha).hom.app G =
      (adj β').unit.app (WeilConjectures.Etale.const Y A) ≫ (FiniteFields.Etale.smallEtalePushforward β').map ((WeilConjectures.Etale.constIso β' A).hom ≫ φ))
    (E₁ : (WeilConjectures.Etale.shriek j).obj ((FiniteFields.Etale.smallEtalePushforward (ι ≫ π)).obj (WeilConjectures.Etale.const Y A)) ⟶ (FiniteFields.Etale.smallEtalePushforward f).obj G)
    (hE : (WeilConjectures.Etale.shriekAdj j).unit.app _ ≫ (WeilConjectures.Etale.restr j).map E₁ =
      (FiniteFields.Etale.smallEtalePushforward (ι ≫ π)).map φ ≫ (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j f (ι ≫ π) a h).inv.app G) :
    (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j u σ j Hj).hom.app _ ≫ (WeilConjectures.Etale.shriek j).map ψ ≫ (WeilConjectures.Etale.shriek j).map (WeilConjectures.CurveTrace.GaloisPush.compOut A) ≫ E₁ =
      (FiniteFields.Etale.smallEtalePullback u).map ((WeilConjectures.Etale.shriek j).map (WeilConjectures.CurveTrace.GaloisPush.compOut A) ≫ E₁) ≫ (WeilConjectures.Etale.bcMap Hf).app G ≫
        (FiniteFields.Etale.smallEtalePushforward f).map v := by
  have nU := (WeilConjectures.Etale.shriekAdj j).unit.naturality (WeilConjectures.CurveTrace.GaloisPush.compOut (ι := ι) (π := π) A)
  simp only [Functor.id_map, Functor.comp_map] at nU
  have hx : (WeilConjectures.Etale.shriekAdj j).unit.app _ ≫ (WeilConjectures.Etale.restr j).map ((WeilConjectures.Etale.shriek j).map (WeilConjectures.CurveTrace.GaloisPush.compOut A) ≫ E₁) =
      WeilConjectures.CurveTrace.GaloisPush.compOut A ≫ (FiniteFields.Etale.smallEtalePushforward (ι ≫ π)).map φ ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j f (ι ≫ π) a h).inv.app G := by
    rw [CategoryTheory.Functor.map_comp, ← reassoc_of% nU, hE]
  have T := WeilConjectures.CurveTrace.ParallelComponents.Pasting.semilinear_transport h Hj Hf (Hι.paste_vert HF) Ha ((WeilConjectures.Etale.shriek j).map (WeilConjectures.CurveTrace.GaloisPush.compOut A) ≫ E₁) (WeilConjectures.CurveTrace.GaloisPush.compOut A) φ
    hx ψ (WeilConjectures.Etale.constIso β' A).hom (WeilConjectures.CurveTrace.GaloisPush.compOut_canonical HF Hι A hψ) v hv
  rw [← T]

section Support

variable {C Y : Scheme.{0}} {a : Y ⟶ C} [Etale a] {β : C ⟶ C} {β' : Y ⟶ Y} (Ha : IsPullback β' a a β)
  (A : Ab.{1}) {G : FiniteFields.Etale.SmallEtaleAbelianSheaf C} (fG : G ⟶ WeilConjectures.Etale.const C A) [IsIso ((WeilConjectures.Etale.restr a).map fG)]


def _root_.WeilConjectures.CurveTrace.GaloisPush.supportPhi : WeilConjectures.Etale.const Y A ⟶ (WeilConjectures.Etale.restr a).obj G :=
  (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := a) A).hom ≫ inv ((WeilConjectures.Etale.restr a).map fG)


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.support_hv (v : (FiniteFields.Etale.smallEtalePullback β).obj G ⟶ G)
    (hv : v ≫ fG = (FiniteFields.Etale.smallEtalePullback β).map fG ≫ (WeilConjectures.Etale.constIso β A).hom) :
    WeilConjectures.CurveTrace.GaloisPush.supportPhi A fG ≫ (WeilConjectures.Etale.restr a).map ((adj β).unit.app G ≫ (FiniteFields.Etale.smallEtalePushforward β).map v) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso a β β' a Ha).hom.app G =
      (adj β').unit.app (WeilConjectures.Etale.const Y A) ≫ (FiniteFields.Etale.smallEtalePushforward β').map ((WeilConjectures.Etale.constIso β' A).hom ≫ WeilConjectures.CurveTrace.GaloisPush.supportPhi A fG) := by
  rw [← cancel_mono ((FiniteFields.Etale.smallEtalePushforward β').map ((WeilConjectures.Etale.restr a).map fG))]
  have nR := (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso a β β' a Ha).hom.naturality fG
  have nU := (adj β).unit.naturality fG
  have rc := WeilConjectures.CurveTrace.ConstantBaseChange.restr_can_cart Ha A
  have hvF := congrArg (fun z => (WeilConjectures.Etale.restr a).map ((FiniteFields.Etale.smallEtalePushforward β).map z)) hv
  simp only [Functor.comp_map, Functor.id_map, CategoryTheory.Functor.map_comp, Category.assoc] at nR nU hvF rc
  simp only [WeilConjectures.CurveTrace.GaloisPush.supportPhi, WeilConjectures.CurveTrace.ConstantBaseChange.can, CategoryTheory.Functor.map_comp, Category.assoc, IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id] at rc ⊢
  rw [← nR, ← CategoryTheory.Functor.map_comp_assoc (WeilConjectures.Etale.restr a) ((FiniteFields.Etale.smallEtalePushforward β).map v), ← CategoryTheory.Functor.map_comp, hv]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc (WeilConjectures.Etale.restr a) ((adj β).unit.app G), ← nU,
    CategoryTheory.Functor.map_comp_assoc, IsIso.inv_hom_id_assoc, rc,
    ← CategoryTheory.Functor.map_comp (FiniteFields.Etale.smallEtalePushforward β') (inv ((WeilConjectures.Etale.restr a).map fG)), IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end Support

end WeilConjectures.CurveTrace.GaloisPush

end


