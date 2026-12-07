-- Prove2me | Definitions.hex_0b.hex_fb.Def_WeilConjectures_CurveTrace_TwistRootMixedClosedForm
-- name    : WeilConjectures_CurveTrace_TwistRootMixedClosedForm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:31:49.590973+00:00
-- url     : https://prove2.me/theorems/0bfb7e3e-69d3-5c3b-8b54-e5b954fad9af
-- title:
--   A property singling out a map on the pushforward of a constant sheaf attached to a cartesian square, its stability under pasting of squares, and two pasting formulas for extension by zero
-- statement:
--   Sheaves are abelian sheaves on small étale sites; $\underline A$ is a constant sheaf with value an abelian group $A$.
--
--   First part. Let $\pi\colon T\to O$ be a morphism of schemes. For a cartesian square $H$ formed by $F\colon T\to T$, $\pi$, $\pi$ and $\sigma\colon O\to O$, `Etale.bcTheta H` and `Etale.bcMap H` are the base change maps of $H$, `ConstantBaseChange.can F A` is the canonical map $\underline A_T\to F_*\underline A_T$, and `GaloisPush.lamSq` is the endomorphism of $\pi_*\underline A_T$ attached to a square with $\sigma=\mathrm{id}_O$.
--
--   - `GaloisPush.IsCanonical`: the property of a morphism $\psi\colon\sigma^*\pi_*\underline A_T\to\pi_*\underline A_T$ that the unit of the adjunction for $\sigma$ followed by $\sigma_*\psi$ equals $\pi_*$ of `can F A` followed by the component of `bcTheta H` at $\underline A_T$.
--   - `GaloisPush.isCanonical_deck`: for a cartesian square with $\sigma=\mathrm{id}_O$, the isomorphism $(\mathrm{id}_O)^*\cong\mathrm{Id}$ followed by `lamSq` has this property.
--   - `GaloisPush.isCanonical_bcMap`: the component of `bcMap H` at $\underline A_T$ followed by $\pi_*$ of the isomorphism $F^*\underline A_T\cong\underline A_T$ has this property.
--   - `GaloisPush.isCanonical_paste`: if $\psi_1$, $\psi_2$ have this property for squares $H_1$, $H_2$ over $\sigma_1$, $\sigma_2$, then the isomorphism for the pullback along the composite, followed by $\sigma_1^*\psi_2$ and $\psi_1$, has it for the horizontally pasted square.
--
--   Second part. Let $j\colon O\to X$ be an étale morphism, $j_!$ extension by zero and `shriekCartesianIso` the isomorphism exchanging $j_!$ and pullback for a cartesian square with both vertical sides equal to $j$.
--
--   - `GaloisPush.closed_id`: for the cartesian square with horizontal sides $\mathrm{id}_O$ and $\mathrm{id}_X$ and a morphism $\varphi\colon Q\to Q'$ of sheaves on $O$, the isomorphism $(\mathrm{id}_X)^*j_!Q\cong j_!Q$ followed by $j_!\varphi$ equals `shriekCartesianIso` at $Q$ followed by $j_!$ of the composite of $(\mathrm{id}_O)^*Q\cong Q$ with $\varphi$.
--   - `GaloisPush.closed_paste`: for cartesian squares $H_1$, $H_2$ with horizontal sides $(\sigma_1,u_1)$ and $(\sigma_2,u_2)$ and morphisms $\psi_i\colon\sigma_i^*Q\to Q$, the composite of the maps $u_i^*j_!Q\to j_!Q$ built from `shriekCartesianIso` and $j_!\psi_i$, taken along the isomorphism for the pullback along the composite of $u_1$ and $u_2$, equals the map built in the same way from the pasted square and from the composite of $\sigma_1^*\psi_2$ and $\psi_1$.
--
--   **Formalization Note.** Schemes are in universe $0$, $A$ in universe $1$. A local notation `adj` is declared. The name of the bundle is broader than its content: no closed formula for a trace appears here.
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
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_eb.hex_44.Def_WeilConjectures_CurveTrace_ConstantBaseChange
import Definitions.hex_e8.hex_bb.Def_WeilConjectures_CurveTrace_ShriekCartesianIdentity
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_aa.hex_58.Def_WeilConjectures_CurveTrace_TwistRootDeckCube
import Definitions.hex_ea.hex_a9.Def_WeilConjectures_Etale_BaseChangePasteComplement
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_e8.hex_d0.Thm_WeilConjectures_CurveTrace_ParallelComponents_Pasting_shriekCart_paste
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.GaloisPush

open WeilConjectures.CurveTrace.ConstantBaseChange WeilConjectures.CurveTrace.ParallelComponents.Pasting

set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction

section Canonical

variable {T O : Scheme.{0}} {π : T ⟶ O} (A : Ab.{1})


def _root_.WeilConjectures.CurveTrace.GaloisPush.IsCanonical {F : T ⟶ T} {σ : O ⟶ O} (H : IsPullback F π π σ)
    (ψ : (FiniteFields.Etale.smallEtalePullback σ).obj ((FiniteFields.Etale.smallEtalePushforward π).obj (WeilConjectures.Etale.const T A)) ⟶
      (FiniteFields.Etale.smallEtalePushforward π).obj (WeilConjectures.Etale.const T A)) : Prop :=
  (adj σ).unit.app _ ≫ (FiniteFields.Etale.smallEtalePushforward σ).map ψ =
    (FiniteFields.Etale.smallEtalePushforward π).map (WeilConjectures.CurveTrace.ConstantBaseChange.can F A) ≫ (WeilConjectures.Etale.bcTheta H).app (WeilConjectures.Etale.const T A)


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.isCanonical_deck {d : T ⟶ T} (hT : IsPullback d π π (𝟙 O)) :
    WeilConjectures.CurveTrace.GaloisPush.IsCanonical A hT ((FiniteFields.Etale.smallEtalePullbackId O).hom.app _ ≫ WeilConjectures.CurveTrace.GaloisPush.lamSq hT A) := by
  have u := WeilConjectures.CurveTrace.ParallelComponents.Pasting.unit_pullId ((FiniteFields.Etale.smallEtalePushforward π).obj (WeilConjectures.Etale.const T A))
  have n := (FiniteFields.Etale.smallEtalePushforwardId O).inv.naturality (WeilConjectures.CurveTrace.GaloisPush.lamSq hT A)
  simp only [Functor.id_map] at n
  rw [WeilConjectures.CurveTrace.GaloisPush.IsCanonical, CategoryTheory.Functor.map_comp, reassoc_of% u, ← n, WeilConjectures.CurveTrace.GaloisPush.lamSq]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.isCanonical_bcMap {F : T ⟶ T} {σ : O ⟶ O} (H : IsPullback F π π σ) :
    WeilConjectures.CurveTrace.GaloisPush.IsCanonical A H ((WeilConjectures.Etale.bcMap H).app (WeilConjectures.Etale.const T A) ≫ (FiniteFields.Etale.smallEtalePushforward π).map (WeilConjectures.Etale.constIso F A).hom) := by
  have t := WeilConjectures.Etale.bcMap_transpose H (WeilConjectures.Etale.const T A)
  have nθ := (WeilConjectures.Etale.bcTheta H).naturality (WeilConjectures.Etale.constIso F A).hom
  simp only [Functor.comp_map] at nθ
  rw [WeilConjectures.CurveTrace.GaloisPush.IsCanonical, CategoryTheory.Functor.map_comp, ← reassoc_of% t, ← nθ, WeilConjectures.CurveTrace.ConstantBaseChange.can,
    CategoryTheory.Functor.map_comp, Category.assoc]


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.isCanonical_paste {F₁ F₂ : T ⟶ T} {σ₁ σ₂ : O ⟶ O} (H₁ : IsPullback F₁ π π σ₁)
    (H₂ : IsPullback F₂ π π σ₂) {ψ₁ ψ₂} (h₁ : WeilConjectures.CurveTrace.GaloisPush.IsCanonical A H₁ ψ₁) (h₂ : WeilConjectures.CurveTrace.GaloisPush.IsCanonical A H₂ ψ₂) :
    WeilConjectures.CurveTrace.GaloisPush.IsCanonical A (H₁.paste_horiz H₂) ((FiniteFields.Etale.smallEtalePullbackComp σ₁ σ₂).hom.app _ ≫
      (FiniteFields.Etale.smallEtalePullback σ₁).map ψ₂ ≫ ψ₁) := by
  have u := WeilConjectures.Etale.unit_pullbackComp σ₁ σ₂ ((FiniteFields.Etale.smallEtalePushforward π).obj (WeilConjectures.Etale.const T A))
  have nC := (FiniteFields.Etale.smallEtalePushforwardComp σ₁ σ₂).hom.naturality ((FiniteFields.Etale.smallEtalePullback σ₁).map ψ₂ ≫ ψ₁)
  have nU := (adj σ₁).unit.naturality ψ₂
  have P := WeilConjectures.Etale.bcTheta_paste H₂ H₁ (WeilConjectures.Etale.const T A)
  have c := WeilConjectures.CurveTrace.ConstantBaseChange.can_comp F₁ F₂ A
  have nθ := (WeilConjectures.Etale.bcTheta H₂).naturality (WeilConjectures.CurveTrace.ConstantBaseChange.can F₁ A)
  have h₁' := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward σ₂).map z) h₁
  have h₂' := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward σ₂).map z) nU
  simp only [Functor.comp_map, Functor.id_map, CategoryTheory.Functor.map_comp, Category.assoc] at u nC nθ h₁' h₂' c ⊢
  rw [WeilConjectures.CurveTrace.GaloisPush.IsCanonical] at h₂ ⊢
  simp only [CategoryTheory.Functor.map_comp]
  rw [← reassoc_of% u, ← nC, ← reassoc_of% h₂', reassoc_of% h₁', reassoc_of% h₂, ← reassoc_of% nθ, P, ← c]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc (FiniteFields.Etale.smallEtalePushforward π)
    ((FiniteFields.Etale.smallEtalePushforwardComp F₁ F₂).hom.app _), Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

end Canonical

section Closed

variable {O X : Scheme.{0}} {j : O ⟶ X} [Etale j]


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.closed_id (H : IsPullback (𝟙 O) j j (𝟙 X)) {Q Q' : FiniteFields.Etale.SmallEtaleAbelianSheaf O} (φ : Q ⟶ Q') :
    (FiniteFields.Etale.smallEtalePullbackId X).hom.app ((WeilConjectures.Etale.shriek j).obj Q) ≫ (WeilConjectures.Etale.shriek j).map φ =
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j (𝟙 X) (𝟙 O) j H).hom.app Q ≫
        (WeilConjectures.Etale.shriek j).map ((FiniteFields.Etale.smallEtalePullbackId O).hom.app Q ≫ φ) := by
  rw [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCart_id j H Q, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app_assoc]


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.closed_paste {u₁ u₂ : X ⟶ X} {σ₁ σ₂ : O ⟶ O} (H₁ : IsPullback σ₁ j j u₁) (H₂ : IsPullback σ₂ j j u₂)
    {Q : FiniteFields.Etale.SmallEtaleAbelianSheaf O} (ψ₁ : (FiniteFields.Etale.smallEtalePullback σ₁).obj Q ⟶ Q)
    (ψ₂ : (FiniteFields.Etale.smallEtalePullback σ₂).obj Q ⟶ Q) :
    (FiniteFields.Etale.smallEtalePullbackComp u₁ u₂).hom.app ((WeilConjectures.Etale.shriek j).obj Q) ≫
        (FiniteFields.Etale.smallEtalePullback u₁).map ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j u₂ σ₂ j H₂).hom.app Q ≫ (WeilConjectures.Etale.shriek j).map ψ₂) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j u₁ σ₁ j H₁).hom.app Q ≫ (WeilConjectures.Etale.shriek j).map ψ₁ =
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j (u₁ ≫ u₂) (σ₁ ≫ σ₂) j (H₁.paste_horiz H₂)).hom.app Q ≫
        (WeilConjectures.Etale.shriek j).map ((FiniteFields.Etale.smallEtalePullbackComp σ₁ σ₂).hom.app Q ≫ (FiniteFields.Etale.smallEtalePullback σ₁).map ψ₂ ≫ ψ₁) := by
  have n := (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j u₁ σ₁ j H₁).hom.naturality ψ₂
  simp only [Functor.comp_map] at n
  rw [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCart_paste H₂ H₁ Q]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% n, ← CategoryTheory.Functor.map_comp_assoc (WeilConjectures.Etale.shriek j)
    ((FiniteFields.Etale.smallEtalePullbackComp σ₁ σ₂).inv.app Q), Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

end Closed

end WeilConjectures.CurveTrace.GaloisPush

end


