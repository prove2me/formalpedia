-- Prove2me | Definitions.hex_15.hex_76.Def_WeilConjectures_CurveTrace_PerfectGodementGroupExact
-- name    : WeilConjectures_CurveTrace_PerfectGodementGroupExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:49:27.663865+00:00
-- url     : https://prove2.me/theorems/15769413-54a7-501b-9d04-c61d6555da32
-- title:
--   A short exact sequence of sheaves killed by $n$ with compatible monoid actions gives a short exact sequence of Godement complexes of modules over the group algebra
-- statement:
--   Let $X$ be a scheme, $S$ a short complex $S_1\to S_2\to S_3$ of abelian sheaves on its small étale site, each killed by $n$, $G$ a monoid acting on $S_i$ through $\rho_i$, and suppose the two morphisms of $S$ commute with the actions. For a sheaf $F$ killed by $n$ with $G$-action, `groupComplexNat` is the complex, indexed by $\mathbb N$, of $(\mathbb Z/n)[G]$-modules of global sections of the normalized Godement resolution of $F$, and `groupComplex` its extension to degrees in $\mathbb Z$; `groupNatCoefficientMap` is the morphism between such complexes induced by an equivariant morphism of sheaves.
--
--   - `Godement.Normalized.groupNatShortComplex`: the short complex of $\mathbb N$-indexed complexes of $(\mathbb Z/n)[G]$-modules formed by the maps induced by the two morphisms of $S$.
--   - `Godement.Normalized.groupNatShortComplexForgetIso`: the isomorphism between its underlying short complex of complexes of abelian groups and the image of $S$ under the functor of global sections of normalized Godement resolutions, with components `groupNatForgetIso`.
--   - `Godement.Normalized.groupNatShortComplex_shortExact`: if $S$ is short exact, `groupNatShortComplex` is short exact.
--   - `Godement.Normalized.groupShortComplex`: the image of `groupNatShortComplex` under extension to degrees in $\mathbb Z$.
--   - `Godement.Normalized.groupShortComplex_shortExact`: if $S$ is short exact, `groupShortComplex` is short exact.
--
--   **Formalization Note.** $X$ is in universe $0$, $G$ in `Type`, modules in universe $1$; $G$ is only a monoid.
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
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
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
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Definitions.hex_57.hex_99.Def_WeilConjectures_CurveTrace_LiftActionComplex
import Definitions.hex_28.hex_f2.Def_WeilConjectures_CurveTrace_PerfectExtendShortExact
import Definitions.hex_4c.hex_58.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullbackForget
import Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
import Definitions.hex_0d.hex_14.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsExact
import Definitions.hex_da.hex_10.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientForget
import Definitions.hex_f4.hex_67.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (S : ShortComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf X)) (n : ℕ)
  (h₁ : n • 𝟙 S.X₁ = 0) (h₂ : n • 𝟙 S.X₂ = 0) (h₃ : n • 𝟙 S.X₃ = 0)
  {G : Type} [Monoid G] (ρ₁ : G →* End S.X₁) (ρ₂ : G →* End S.X₂) (ρ₃ : G →* End S.X₃)
  (hf : ∀ g, S.f ≫ ρ₂ g = ρ₁ g ≫ S.f) (hg : ∀ g, S.g ≫ ρ₃ g = ρ₂ g ≫ S.g)


def _root_.WeilConjectures.CurveTrace.Godement.Normalized.groupNatShortComplex : ShortComplex (CochainComplex
    (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℕ) :=
  ShortComplex.mk (WeilConjectures.CurveTrace.Godement.Normalized.groupNatCoefficientMap n h₁ h₂ ρ₁ ρ₂ S.f hf)
    (WeilConjectures.CurveTrace.Godement.Normalized.groupNatCoefficientMap n h₂ h₃ ρ₂ ρ₃ S.g hg) (by
      let V := (forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℕ)
      apply V.map_injective
      apply (cancel_mono (WeilConjectures.CurveTrace.Godement.groupNatForgetIso X S.X₃ n h₃ ρ₃).hom).1
      simp only [Functor.map_comp, Functor.map_zero, zero_comp]
      rw [Category.assoc, WeilConjectures.CurveTrace.Godement.Normalized.groupNatCoefficientMap_forget_square,
        ← Category.assoc, WeilConjectures.CurveTrace.Godement.Normalized.groupNatCoefficientMap_forget_square,
        Category.assoc, ← Functor.map_comp, S.zero, Functor.map_zero, comp_zero])


def _root_.WeilConjectures.CurveTrace.Godement.Normalized.groupNatShortComplexForgetIso :
    (WeilConjectures.CurveTrace.Godement.Normalized.groupNatShortComplex S n h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg).map
      ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℕ)) ≅ S.map (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X) :=
  ShortComplex.isoMk (WeilConjectures.CurveTrace.Godement.groupNatForgetIso X S.X₁ n h₁ ρ₁)
    (WeilConjectures.CurveTrace.Godement.groupNatForgetIso X S.X₂ n h₂ ρ₂) (WeilConjectures.CurveTrace.Godement.groupNatForgetIso X S.X₃ n h₃ ρ₃)
    (WeilConjectures.CurveTrace.Godement.Normalized.groupNatCoefficientMap_forget_square n h₁ h₂ ρ₁ ρ₂ S.f hf).symm
    (WeilConjectures.CurveTrace.Godement.Normalized.groupNatCoefficientMap_forget_square n h₂ h₃ ρ₂ ρ₃ S.g hg).symm

theorem _root_.WeilConjectures.CurveTrace.Godement.Normalized.groupNatShortComplex_shortExact (hS : S.ShortExact) :
    (WeilConjectures.CurveTrace.Godement.Normalized.groupNatShortComplex S n h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg).ShortExact := by
  let V := (forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex
    (ComplexShape.up ℕ)
  apply ShortExact.reflects_shortExact_of_faithful V
  exact ShortComplex.shortExact_of_iso
    (WeilConjectures.CurveTrace.Godement.Normalized.groupNatShortComplexForgetIso S n h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg).symm
    (WeilConjectures.CurveTrace.Godement.normalizedNatSections_shortExact X S hS)


def _root_.WeilConjectures.CurveTrace.Godement.Normalized.groupShortComplex : ShortComplex (CochainComplex
    (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ) :=
  (WeilConjectures.CurveTrace.Godement.Normalized.groupNatShortComplex S n h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg).map
    (ComplexShape.embeddingUpNat.extendFunctor _)

theorem _root_.WeilConjectures.CurveTrace.Godement.Normalized.groupShortComplex_shortExact (hS : S.ShortExact) :
    (WeilConjectures.CurveTrace.Godement.Normalized.groupShortComplex S n h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg).ShortExact :=
  WeilConjectures.CurveTrace.extendNat_shortExact _ (WeilConjectures.CurveTrace.Godement.Normalized.groupNatShortComplex_shortExact S n h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg hS)

end WeilConjectures.CurveTrace.Godement.Normalized

end


