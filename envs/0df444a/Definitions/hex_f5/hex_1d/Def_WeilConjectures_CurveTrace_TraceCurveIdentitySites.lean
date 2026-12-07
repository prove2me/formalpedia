-- Prove2me | Definitions.hex_f5.hex_1d.Def_WeilConjectures_CurveTrace_TraceCurveIdentitySites
-- name    : WeilConjectures_CurveTrace_TraceCurveIdentitySites
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:49.77865+00:00
-- url     : https://prove2.me/theorems/f51d6fc4-d791-5db8-a649-003cf7e79821
-- title:
--   Restriction along the identity is isomorphic to the identity functor, coherently with base change along an automorphism and with composition
-- statement:
--   Let $Y$ be a scheme. Sheaves are abelian sheaves on the small étale site; for an étale morphism $j$, $j^{\mathrm r}$ is restriction along $j$.
--
--   - `etaleIdIso`: the isomorphism between the functor "compose with $\mathrm{id}_Y$" on étale $Y$-schemes and the identity functor.
--   - `restrIdSiteIso`: the induced isomorphism between $(\mathrm{id}_Y)^{\mathrm r}$ and the identity functor on sheaves.
--   - `site_identity_unit`: for an automorphism $\sigma$ of $Y$ and the cartesian square $(\sigma,\mathrm{id},\mathrm{id},\sigma)$, a compatibility between `etaleIdIso` and the isomorphism of functors on sites attached to the square.
--   - `Curve.restrCartesianPushforwardIso_identity_unit`: for the same square, the isomorphism $(\mathrm{id})^{\mathrm r}\sigma_*\cong\sigma_*(\mathrm{id})^{\mathrm r}$ is compatible with `restrIdSiteIso` on both sides.
--   - `Curve.exists_restr_identity_coherent`: there exists an isomorphism $r$ between $(\mathrm{id}_Y)^{\mathrm r}$ and the identity functor that satisfies this compatibility and such that, for every open immersion $j\colon U\to Y$, the isomorphism $(j\,;\mathrm{id}_Y)^{\mathrm r}\cong j^{\mathrm r}(\mathrm{id}_Y)^{\mathrm r}$ followed by $r$ is the transport along $j\,;\mathrm{id}_Y=j$.
--
--   The declarations are in the namespace `Trace`.
--
--   **Formalization Note.** Schemes are in universe $0$; the hypothesis that $\sigma$ is an isomorphism is an instance argument.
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
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_df.hex_bf.Def_WeilConjectures_CurveTrace_TraceCurveCompositionSites
import Definitions.hex_a6.hex_a4.Def_WeilConjectures_CurveTrace_TracePullbackCohComplement
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

open WeilConjectures.CurveTrace.ParallelComponents.Pasting

open WeilConjectures.CurveTrace.PullbackCoh

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

 def etaleIdIso (Y : Scheme.{0}) : WeilConjectures.Etale.etaleMap (𝟙 Y) ≅ 𝟭 (FiniteFields.Etale.SmallEtaleSite Y) := by
  refine NatIso.ofComponents (fun W => MorphismProperty.Over.isoMk (Iso.refl _) (by simp)) ?_
  intro W V a
  apply MorphismProperty.Over.Hom.ext
  change a.left ≫ 𝟙 _ = 𝟙 _ ≫ a.left
  rw [Category.comp_id, Category.id_comp]

 def restrIdSiteIso (Y : Scheme.{0}) : WeilConjectures.Etale.restr (𝟙 Y) ≅ 𝟭 (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :=
  Functor.sheafPushforwardContinuousId' (etaleIdIso Y) Ab.{1} (FiniteFields.Etale.smallEtaleSiteTopology Y)

 theorem site_identity_unit (Y : Scheme.{0}) (σ : Y ⟶ Y) [IsIso σ]
    (H : IsPullback σ (𝟙 Y) (𝟙 Y) σ) (W : Y.Etale) :
    (FiniteFields.Etale.smallEtaleBaseChange σ).map ((etaleIdIso Y).inv.app W) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso (𝟙 Y) σ σ (𝟙 Y) H).inv.app W =
      (etaleIdIso Y).inv.app ((FiniteFields.Etale.smallEtaleBaseChange σ).obj W) := by
  apply WeilConjectures.CurveTrace.PullbackCoh.hom_ext_into (𝟙 Y) σ W
  change (pullback.lift (pullback.fst W.hom σ ≫ 𝟙 _) (pullback.snd W.hom σ) _) ≫
      ((IsPullback.of_hasPullback W.hom σ).paste_vert H).isoPullback.inv ≫
        pullback.fst W.hom σ = 𝟙 _ ≫ pullback.fst W.hom σ
  erw [IsPullback.isoPullback_inv_fst, pullback.lift_fst]
  simp only [Category.comp_id, Category.id_comp]


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.restrCartesianPushforwardIso_identity_unit (Y : Scheme.{0}) (σ : Y ⟶ Y)
    [IsIso σ] (H : IsPullback σ (𝟙 Y) (𝟙 Y) σ) :
    (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso (𝟙 Y) σ σ (𝟙 Y) H).inv ≫
        Functor.whiskerLeft (FiniteFields.Etale.smallEtalePushforward σ) (restrIdSiteIso Y).hom =
      Functor.whiskerRight (restrIdSiteIso Y).hom (FiniteFields.Etale.smallEtalePushforward σ) := by
  apply NatTrans.ext
  funext G
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun W => ?_)
  obtain ⟨W⟩ := W
  have key := congrArg (fun m => G.obj.map (Quiver.Hom.op m))
    (site_identity_unit Y σ H W)
  simp only [op_comp, Functor.map_comp, Category.assoc] at key
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.comp_obj, Functor.comp_map, WeilConjectures.Etale.sheafHom_comp_app, WeilConjectures.Etale.smallEtalePushforward_map_app,
    WeilConjectures.CurveTrace.PullbackCoh.restrCartesianPushforwardIso_inv_app_app, WeilConjectures.Etale.smallEtalePushforward_obj_map,
    restrIdSiteIso, Functor.sheafPushforwardContinuousId'_hom_app_hom_app,
    op_comp, Functor.map_comp, Category.assoc]
  exact key


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.exists_restr_identity_coherent (Y : Scheme.{0}) (σ : Y ⟶ Y)
    [IsIso σ] (H : IsPullback σ (𝟙 Y) (𝟙 Y) σ) :
    ∃ r : WeilConjectures.Etale.restr (𝟙 Y) ≅ 𝟭 (FiniteFields.Etale.SmallEtaleAbelianSheaf Y),
      ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso (𝟙 Y) σ σ (𝟙 Y) H).inv ≫
          Functor.whiskerLeft (FiniteFields.Etale.smallEtalePushforward σ) r.hom =
        Functor.whiskerRight r.hom (FiniteFields.Etale.smallEtalePushforward σ)) ∧
      (∀ {U : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j],
        (WeilConjectures.Etale.restrCompIso j (𝟙 Y)).hom ≫ Functor.whiskerRight r.hom (WeilConjectures.Etale.restr j) =
          (eqToHom (by simp only [Category.comp_id]) : WeilConjectures.Etale.restr (j ≫ 𝟙 Y) ⟶ WeilConjectures.Etale.restr j)) := by
  refine ⟨restrIdSiteIso Y, WeilConjectures.CurveTrace.Trace.Curve.restrCartesianPushforwardIso_identity_unit Y σ H, ?_⟩
  intro U j hj
  exact WeilConjectures.CurveTrace.Trace.Curve.restrCompIso_identity_right j (etaleIdIso Y) (fun W => rfl)

end WeilConjectures.CurveTrace.Trace.Curve

end


