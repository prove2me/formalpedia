-- Prove2me | Definitions.hex_c5.hex_84.Def_WeilConjectures_CurveTrace_TwistRootPushCoherence
-- name    : WeilConjectures_CurveTrace_TwistRootPushCoherence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:09:00.868701+00:00
-- url     : https://prove2.me/theorems/c5849a44-1f91-51bd-b1fc-41fd8a9b24f9
-- title:
--   Canonical maps of constant sheaves and the pushforward comparison maps of cartesian squares, under vertical pasting
-- statement:
--   Sheaves are abelian sheaves on small étale sites; `can f A` is the canonical map $\underline A\to f_*\underline A$ of constant sheaves, and for a cartesian square `bcTheta` is the natural map between the two composites of pushforwards around the square.
--
--   - `GaloisPush.can_theta`: for a cartesian square with $f\colon Y\to X$, $g\colon X'\to X$, $f'\colon Y'\to X'$, $g'\colon Y'\to Y$ and an abelian group $A$, the canonical maps along $f$ then $g'$, followed by `bcTheta`, equal the canonical maps along $g$ then $f'$.
--   - `GaloisPush.bcTauLeft_paste_vert`: for two cartesian squares pasted vertically, with $\iota\colon Y\to T$, $\pi\colon T\to O$ and self-maps $\beta'$, $F$, $\sigma$ of $Y$, $T$, $O$, an identity between morphisms of iterated fibre products expressing the comparison `bcTauLeft` of the pasted square through those of the two squares.
--   - `GaloisPush.bcTheta_paste_vert`: the map `bcTheta` of the pasted square, at a sheaf $K$ on $Y$, is the composite of $\pi_*$ of `bcTheta` of the upper square and `bcTheta` of the lower square, up to the isomorphisms $(\iota\,;\pi)_*\cong\pi_*\iota_*$.
--
--   **Formalization Note.** Schemes are in universe $0$, $A$ in universe $1$. A local notation abbreviates the pullback–pushforward adjunction.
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
import Definitions.hex_b8.hex_79.Def_WeilConjectures_Etale_BaseChangePaste
import Definitions.hex_ea.hex_a9.Def_WeilConjectures_Etale_BaseChangePasteComplement
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_ef.hex_79.Thm_WeilConjectures_CurveTrace_ConstantBaseChange_bcMap_const
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.GaloisPush

open WeilConjectures.CurveTrace.ConstantBaseChange

set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.can_theta {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
    (h : IsPullback g' f' f g) (A : Ab.{1}) :
    WeilConjectures.CurveTrace.ConstantBaseChange.can f A ≫ (FiniteFields.Etale.smallEtalePushforward f).map (WeilConjectures.CurveTrace.ConstantBaseChange.can g' A) ≫ (WeilConjectures.Etale.bcTheta h).app (WeilConjectures.Etale.const Y' A) =
      WeilConjectures.CurveTrace.ConstantBaseChange.can g A ≫ (FiniteFields.Etale.smallEtalePushforward g).map (WeilConjectures.CurveTrace.ConstantBaseChange.can f' A) := by
  have t := WeilConjectures.Etale.bcMap_transpose h (WeilConjectures.Etale.const Y A)
  have nθ := (WeilConjectures.Etale.bcTheta h).naturality (WeilConjectures.Etale.constIso g' A).hom
  have nu := (adj g).unit.naturality (WeilConjectures.CurveTrace.ConstantBaseChange.can f A)
  have bc := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward g).map z) (WeilConjectures.CurveTrace.ConstantBaseChange.bcMap_const h A)
  simp only [WeilConjectures.CurveTrace.ConstantBaseChange.can, Functor.comp_map, Functor.id_map, Functor.id_obj, CategoryTheory.Functor.map_comp,
    Category.assoc] at t nθ nu bc ⊢
  rw [nθ, reassoc_of% t, reassoc_of% nu, bc]

set_option linter.unusedSimpArgs false in

theorem _root_.WeilConjectures.CurveTrace.GaloisPush.bcTauLeft_paste_vert {Y T O : Scheme.{0}} {ι : Y ⟶ T} {π : T ⟶ O} {β' : Y ⟶ Y} {F : T ⟶ T}
    {σ : O ⟶ O} (Hι : IsPullback β' ι ι F) (HF : IsPullback F π π σ) {V : Scheme.{0}} (v : V ⟶ O) :
    WeilConjectures.Etale.bcTauLeft (Hι.paste_vert HF) v ≫ pullback.lift (pullback.fst (pullback.snd v (ι ≫ π)) β' ≫
        (pullback.congrHom rfl rfl).hom ≫ (pullbackLeftPullbackSndIso v π ι).inv) (pullback.snd _ β')
        (by simp [pullback.condition]) =
      (pullback.congrHom rfl rfl).hom ≫ (pullbackLeftPullbackSndIso (pullback.snd v σ) π ι).inv ≫
        pullback.lift (pullback.fst (pullback.snd (pullback.snd v σ) π) ι ≫ WeilConjectures.Etale.bcTauLeft HF v) (pullback.snd _ ι)
          (by rw [Category.assoc, WeilConjectures.Etale.bcTauLeft_snd, pullback.condition]) ≫
        WeilConjectures.Etale.bcTauLeft Hι (pullback.snd v π) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [WeilConjectures.Etale.bcTauLeft, Category.assoc, Category.id_comp, pullback.congrHom_hom,
        pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
        pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        pullbackLeftPullbackSndIso_inv_fst, pullbackLeftPullbackSndIso_inv_snd_snd_assoc,
        pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.map, limit.lift_π, limit.lift_π_assoc,
        PullbackCone.mk_π_app, Hι.w]
      · simp only [WeilConjectures.Etale.bcTauLeft, Category.assoc, Category.id_comp, pullback.congrHom_hom,
        pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
        pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        pullbackLeftPullbackSndIso_inv_fst, pullbackLeftPullbackSndIso_inv_snd_snd_assoc,
        pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.map, limit.lift_π, limit.lift_π_assoc,
        PullbackCone.mk_π_app, Hι.w]
    · simp only [WeilConjectures.Etale.bcTauLeft, Category.assoc, Category.id_comp, pullback.congrHom_hom,
        pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
        pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        pullbackLeftPullbackSndIso_inv_fst, pullbackLeftPullbackSndIso_inv_snd_snd_assoc,
        pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.map, limit.lift_π, limit.lift_π_assoc,
        PullbackCone.mk_π_app, Hι.w]
  · simp only [WeilConjectures.Etale.bcTauLeft, Category.assoc, Category.id_comp, pullback.congrHom_hom,
        pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
        pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        pullbackLeftPullbackSndIso_inv_fst, pullbackLeftPullbackSndIso_inv_snd_snd_assoc,
        pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.map, limit.lift_π, limit.lift_π_assoc,
        PullbackCone.mk_π_app, Hι.w]


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.bcTheta_paste_vert {Y T O : Scheme.{0}} {ι : Y ⟶ T} {π : T ⟶ O} {β' : Y ⟶ Y} {F : T ⟶ T}
    {σ : O ⟶ O} (Hι : IsPullback β' ι ι F) (HF : IsPullback F π π σ) (K : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    (FiniteFields.Etale.smallEtalePushforwardComp ι π).hom.app ((FiniteFields.Etale.smallEtalePushforward β').obj K) ≫
        (WeilConjectures.Etale.bcTheta (Hι.paste_vert HF)).app K =
      (FiniteFields.Etale.smallEtalePushforward π).map ((WeilConjectures.Etale.bcTheta Hι).app K) ≫ (WeilConjectures.Etale.bcTheta HF).app ((FiniteFields.Etale.smallEtalePushforward ι).obj K) ≫
        (FiniteFields.Etale.smallEtalePushforward σ).map ((FiniteFields.Etale.smallEtalePushforwardComp ι π).hom.app K) := by
  ext ⟨V⟩ : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, WeilConjectures.Etale.push_map_app, WeilConjectures.Etale.pushComp_hom_app]
  erw [WeilConjectures.Etale.bcTheta_app, WeilConjectures.Etale.bcTheta_app, WeilConjectures.Etale.bcTheta_app]
  change K.obj.map _ ≫ K.obj.map _ = K.obj.map _ ≫ K.obj.map _ ≫ K.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp, Functor.op_map]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  simp only [WeilConjectures.Etale.bcTau, FiniteFields.Etale.smallEtaleBaseChange]
  dsimp only [id, Quiver.Hom.unop_op]
  simp only [MorphismProperty.Over.pullback_map_left, MorphismProperty.Over.pullbackComp_hom_app_left]
  change WeilConjectures.Etale.bcTauLeft (Hι.paste_vert HF) V.hom ≫ _ = _ ≫ _ ≫ WeilConjectures.Etale.bcTauLeft Hι _
  exact WeilConjectures.CurveTrace.GaloisPush.bcTauLeft_paste_vert Hι HF V.hom

end WeilConjectures.CurveTrace.GaloisPush

end


