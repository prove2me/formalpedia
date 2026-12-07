-- Prove2me | Definitions.hex_da.hex_10.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientForget
-- name    : WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientForget
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:26:30.955732+00:00
-- url     : https://prove2.me/theorems/da103a49-c172-5d7d-ab23-9fb7d9710c12
-- title:
--   The map of group-ring complexes of Godement sections induced by an equivariant map has the induced map of sections as underlying map
-- statement:
--   Let $X$ be a scheme, $F$, $H$ abelian sheaves on its small étale site killed by $n$, with actions $\rho$, $\sigma$ of a monoid $G$, and $a\colon F\to H$ an equivariant morphism. The Godement sections of $F$ and $H$ form complexes of modules over $(\mathbb Z/n)[G]$, in an $\mathbb N$-indexed and a $\mathbb Z$-indexed version.
--
--   - `Godement.Normalized.groupNatCoefficientMap_forget_square`: under the identifications of underlying abelian complexes with Godement sections, the map underlying the morphism of $\mathbb N$-indexed complexes of modules induced by $a$ is the map of Godement sections induced by $a$.
--   - `Godement.Normalized.groupCoefficientMap_forget_square`: the same statement for the $\mathbb Z$-indexed complexes.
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality
import Definitions.hex_57.hex_99.Def_WeilConjectures_CurveTrace_LiftActionComplex
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_51.hex_10.Def_WeilConjectures_CurveTrace_PerfectExtendTransport
import Definitions.hex_4c.hex_58.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullbackForget
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_00.hex_fd.Def_WeilConjectures_CurveTrace_PerfectLiftActionComplexQuasiIso
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_f4.hex_67.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {F H : FiniteFields.Etale.SmallEtaleAbelianSheaf X} (n : ℕ)
  (hF : n • 𝟙 F = 0) (hH : n • 𝟙 H = 0)
  {G : Type} [Monoid G] (ρ : G →* End F) (σ : G →* End H)
  (a : F ⟶ H) (ha : ∀ g, a ≫ σ g = ρ g ≫ a)

theorem _root_.WeilConjectures.CurveTrace.Godement.Normalized.groupNatCoefficientMap_forget_square :
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.Godement.Normalized.groupNatCoefficientMap n hF hH ρ σ a ha) ≫
        (WeilConjectures.CurveTrace.Godement.groupNatForgetIso X H n hH σ).hom =
      (WeilConjectures.CurveTrace.Godement.groupNatForgetIso X F n hF ρ).hom ≫ (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).map a := by
  exact WeilConjectures.CurveTrace.TorsionActions.forgetLiftComplexMap n (WeilConjectures.CurveTrace.Godement.Normalized.natTermKilled X F n hF)
    (WeilConjectures.CurveTrace.Godement.Normalized.natTermKilled X H n hH) (WeilConjectures.CurveTrace.Godement.Normalized.natAction X F ρ) (WeilConjectures.CurveTrace.Godement.Normalized.natAction X H σ)
    ((WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).map a) (fun g => by
      change (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).map a ≫ (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).map (σ g) =
        (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).map (ρ g) ≫ (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).map a
      rw [← Functor.map_comp, ← Functor.map_comp, ha g])

set_option maxHeartbeats 600000 in
theorem _root_.WeilConjectures.CurveTrace.Godement.Normalized.groupCoefficientMap_forget_square :
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.Godement.Normalized.groupCoefficientMap n hF hH ρ σ a ha) ≫
        (WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso X H n hH σ).hom =
      (WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso X F n hF ρ).hom ≫
        (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
          (WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap X a)).hom := by
  exact WeilConjectures.CurveTrace.mapExtendIso_transport_square
    (forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1})
    (WeilConjectures.CurveTrace.Godement.groupNatForgetIso X F n hF ρ) (WeilConjectures.CurveTrace.Godement.groupNatForgetIso X H n hH σ)
    (WeilConjectures.CurveTrace.Godement.Normalized.groupNatCoefficientMap n hF hH ρ σ a ha) ((WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).map a)
    (WeilConjectures.CurveTrace.Godement.Normalized.groupNatCoefficientMap_forget_square n hF hH ρ σ a ha)
    (WeilConjectures.CurveTrace.mapExtendIso WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (WeilConjectures.CurveTrace.Godement.Normalized.complex X F))
    (WeilConjectures.CurveTrace.mapExtendIso WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (WeilConjectures.CurveTrace.Godement.Normalized.complex X H))
    (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap X a)).hom
    (WeilConjectures.CurveTrace.mapExtendIso_naturality WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor ((WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor X).map a))

end WeilConjectures.CurveTrace.Godement.Normalized

end


