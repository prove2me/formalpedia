-- Prove2me | Definitions.hex_4c.hex_58.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullbackForget
-- name    : WeilConjectures_CurveTrace_PerfectGodementGroupPullbackForget
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:20:24.36284+00:00
-- url     : https://prove2.me/theorems/4c58bf26-8b53-5fa7-8ba7-e6acb79c0f10
-- title:
--   The pullback map on group-ring complexes of Godement sections has the pullback map of sections as underlying map of abelian groups
-- statement:
--   Let $f\colon X\to Y$ be an isomorphism of schemes and $F$ an abelian sheaf on the small étale site of $Y$, with normalized Godement resolution $G^\bullet(F)$; $\Gamma$ is global sections. Assume $F$ is killed by $n$ and carries an action $\rho$ of a monoid $G$. Then $\Gamma(Y,G^\bullet(F))$ is a complex of modules over $\Lambda=(\mathbb Z/n)[G]$, in an $\mathbb N$-indexed and a $\mathbb Z$-indexed version, with underlying complexes of abelian groups the Godement sections.
--
--   - `Godement.groupNatForgetIso`: the identification of the abelian complex underlying the $\mathbb N$-indexed complex of $\Lambda$-modules with $\Gamma(Y,G^\bullet(F))$ (an abbreviation).
--   - `Godement.groupNatPullback_forget_square`: under these identifications for $F$ and $f^*F$, the map underlying the pullback of $\mathbb N$-indexed complexes of $\Lambda$-modules is the pullback map of sections `natSectionsPullback f F`.
--   - `Godement.groupPullback_forget_square`: the same statement for the $\mathbb Z$-indexed complexes and `strictSectionsPullback f F`.
--
--   **Formalization Note.** Schemes and $G$ are in universe $0$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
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
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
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
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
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
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_57.hex_99.Def_WeilConjectures_CurveTrace_LiftActionComplex
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_51.hex_10.Def_WeilConjectures_CurveTrace_PerfectExtendTransport
import Definitions.hex_5a.hex_62.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullback
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_1c.hex_65.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackComplex
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_da.hex_40.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullbackExtension
import Definitions.hex_00.hex_fd.Def_WeilConjectures_CurveTrace_PerfectLiftActionComplexQuasiIso
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

abbrev _root_.WeilConjectures.CurveTrace.Godement.groupNatForgetIso (Y : Scheme.{0}) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) (n : ℕ)
    (hF : n • 𝟙 F = 0) {G : Type} [Monoid G] (ρ : G →* End F) :=
  WeilConjectures.CurveTrace.TorsionActions.forgetLiftComplexIso n ((WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor Y).obj F)
    (WeilConjectures.CurveTrace.Godement.Normalized.natTermKilled Y F n hF) (WeilConjectures.CurveTrace.Godement.Normalized.natAction Y F ρ)

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) (n : ℕ) (hF : n • 𝟙 F = 0)
  {G : Type} [Monoid G] (ρ : G →* End F)

theorem _root_.WeilConjectures.CurveTrace.Godement.groupNatPullback_forget_square :
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.Godement.groupNatPullback f F n hF ρ) ≫
        (WeilConjectures.CurveTrace.Godement.groupNatForgetIso X ((FiniteFields.Etale.smallEtalePullback f).obj F) n
          (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n F hF)
          (WeilConjectures.CurveTrace.TorsionActions.mappedAction (FiniteFields.Etale.smallEtalePullback f) F ρ)).hom =
      (WeilConjectures.CurveTrace.Godement.groupNatForgetIso Y F n hF ρ).hom ≫ WeilConjectures.CurveTrace.Godement.natSectionsPullback f F :=
  WeilConjectures.CurveTrace.TorsionActions.forgetLiftComplexMap n (WeilConjectures.CurveTrace.Godement.Normalized.natTermKilled Y F n hF)
    (WeilConjectures.CurveTrace.Godement.Normalized.natTermKilled X ((FiniteFields.Etale.smallEtalePullback f).obj F) n
      (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n F hF))
    (WeilConjectures.CurveTrace.Godement.Normalized.natAction Y F ρ)
    (WeilConjectures.CurveTrace.Godement.Normalized.natAction X ((FiniteFields.Etale.smallEtalePullback f).obj F)
      (WeilConjectures.CurveTrace.TorsionActions.mappedAction (FiniteFields.Etale.smallEtalePullback f) F ρ))
    (WeilConjectures.CurveTrace.Godement.natSectionsPullback f F) (fun g => (WeilConjectures.CurveTrace.Godement.natSectionsPullback_naturality f (ρ g)).symm)

theorem _root_.WeilConjectures.CurveTrace.Godement.groupPullback_forget_square :
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.Godement.groupPullback f F n hF ρ) ≫
        (WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso X ((FiniteFields.Etale.smallEtalePullback f).obj F) n
          (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n F hF)
          (WeilConjectures.CurveTrace.TorsionActions.mappedAction (FiniteFields.Etale.smallEtalePullback f) F ρ)).hom =
      (WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso Y F n hF ρ).hom ≫ (WeilConjectures.CurveTrace.Godement.strictSectionsPullback f F).hom := by
  exact WeilConjectures.CurveTrace.mapExtendIso_transport_square
    (forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1})
    (WeilConjectures.CurveTrace.Godement.groupNatForgetIso Y F n hF ρ)
    (WeilConjectures.CurveTrace.Godement.groupNatForgetIso X ((FiniteFields.Etale.smallEtalePullback f).obj F) n
      (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n F hF)
      (WeilConjectures.CurveTrace.TorsionActions.mappedAction (FiniteFields.Etale.smallEtalePullback f) F ρ))
    (WeilConjectures.CurveTrace.Godement.groupNatPullback f F n hF ρ) (WeilConjectures.CurveTrace.Godement.natSectionsPullback f F)
    (WeilConjectures.CurveTrace.Godement.groupNatPullback_forget_square f F n hF ρ)
    (WeilConjectures.CurveTrace.mapExtendIso WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (WeilConjectures.CurveTrace.Godement.Normalized.complex Y F))
    (WeilConjectures.CurveTrace.mapExtendIso WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor
      (WeilConjectures.CurveTrace.Godement.Normalized.complex X ((FiniteFields.Etale.smallEtalePullback f).obj F)))
    (WeilConjectures.CurveTrace.Godement.strictSectionsPullback f F).hom (WeilConjectures.CurveTrace.Godement.strictSectionsPullback_extend_square f F)

end WeilConjectures.CurveTrace.Godement

end


