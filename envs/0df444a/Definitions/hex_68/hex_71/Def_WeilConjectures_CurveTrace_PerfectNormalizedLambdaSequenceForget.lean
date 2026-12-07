-- Prove2me | Definitions.hex_68.hex_71.Def_WeilConjectures_CurveTrace_PerfectNormalizedLambdaSequenceForget
-- name    : WeilConjectures_CurveTrace_PerfectNormalizedLambdaSequenceForget
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:59:40.518058+00:00
-- url     : https://prove2.me/theorems/68713324-4c2d-595d-8616-aaf4625461c8
-- title:
--   Short complexes of Godement complexes of $\mathbb Z/n$-modules, for a short complex of sheaves killed by $n$ and for an excision complex: their underlying abelian short complexes are Godement sections
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. `natSectionsFunctor X` sends an abelian sheaf on the small étale site of $X$ to the $\mathbb N$-indexed complex of abelian groups of global sections of its normalized Godement resolution; `groupShortComplex` of a short complex of sheaves killed by $n$ with actions of a monoid is the short complex of their Godement complexes of modules over the group algebra; `scalarFunctor n` restricts scalars from the group algebra of the trivial group to $\mathbb Z/n$.
--
--   - `Godement.Normalized.groupShortComplexScalarForgetIso`: let $S$ be a short complex of sheaves killed by $n$, with actions of the trivial group commuting with its morphisms. This is the isomorphism between the short complex of complexes of abelian groups underlying the image of `groupShortComplex` of $S$ under `scalarFunctor`, and the image of $S$ under `natSectionsFunctor` followed by extension to degrees in $\mathbb Z$; it is `groupShortComplexForgetIso`.
--   - `Godement.excisionLambdaShortComplexForgetIso`: for a closed immersion $i\colon Z\to X$ and a sheaf $F$ on $X$ killed by $n$, the same isomorphism for the excision complex of $F$ along $i$: between the short complex underlying `excisionLambdaShortComplex i F n hF` and the image of `Etale.excisionComplex i F` under `natSectionsFunctor` followed by extension to degrees in $\mathbb Z$.
--
--   **Formalization Note.** Schemes are in universe $0$, modules in universe $1$; the trivial group is `PUnit`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(h₁ : n • 𝟙 S.X₁ = 0)` is not a hypothesis of `excisionLambdaShortComplexForgetIso`; `(h₂ : n • 𝟙 S.X₂ = 0)` is not a hypothesis of `excisionLambdaShortComplexForgetIso`; `(h₃ : n • 𝟙 S.X₃ = 0)` is not a hypothesis of `excisionLambdaShortComplexForgetIso`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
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
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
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
import Mathlib.LinearAlgebra.Finsupp.Defs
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
import Mathlib.RingTheory.Finiteness.Projective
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
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_fe.hex_7e.Def_WeilConjectures_CurveTrace_PerfectGodementExcision
import Definitions.hex_15.hex_76.Def_WeilConjectures_CurveTrace_PerfectGodementGroupExact
import Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_ab.hex_5d.Def_WeilConjectures_CurveTrace_PerfectNormalizedShortComplexForget
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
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
  (ρ₁ : PUnit →* End S.X₁) (ρ₂ : PUnit →* End S.X₂) (ρ₃ : PUnit →* End S.X₃)
  (hf : ∀ g, S.f ≫ ρ₂ g = ρ₁ g ≫ S.f) (hg : ∀ g, S.g ≫ ρ₃ g = ρ₂ g ≫ S.g)

set_option maxHeartbeats 600000 in
def _root_.WeilConjectures.CurveTrace.Godement.Normalized.groupShortComplexScalarForgetIso :
    ((WeilConjectures.CurveTrace.Godement.Normalized.groupShortComplex S n h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg).map
      ((WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor.{0} n).mapHomologicalComplex (ComplexShape.up ℤ))).map
      ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)) ≅
    (S.map (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X)).map (ComplexShape.embeddingUpNat.extendFunctor Ab.{1}) := by
  change (WeilConjectures.CurveTrace.Godement.Normalized.groupShortComplex S n h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg).map
    ((forget₂ (ModuleCat.{1} (WeilConjectures.CurveTrace.TrivialGroupScalars.A.{0} n)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)) ≅ _
  exact WeilConjectures.CurveTrace.Godement.Normalized.groupShortComplexForgetIso S n h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ hf hg

end WeilConjectures.CurveTrace.Godement.Normalized

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (n : ℕ) (hF : n • 𝟙 F = 0)

set_option maxHeartbeats 600000 in
def _root_.WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplexForgetIso :
    (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i F n hF).map
      ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)) ≅
      ((WeilConjectures.Etale.excisionComplex i F).map (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X)).map
        (ComplexShape.embeddingUpNat.extendFunctor Ab.{1}) :=
  WeilConjectures.CurveTrace.Godement.Normalized.groupShortComplexScalarForgetIso (WeilConjectures.Etale.excisionComplex i F) n
    (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul i hF) hF
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback i ⋙ FiniteFields.Etale.smallEtalePushforward i) n F hF)
    (1 : PUnit →* End _) (1 : PUnit →* End _) (1 : PUnit →* End _)
    (fun _ => by simp) (fun _ => by simp)

end WeilConjectures.CurveTrace.Godement

end


