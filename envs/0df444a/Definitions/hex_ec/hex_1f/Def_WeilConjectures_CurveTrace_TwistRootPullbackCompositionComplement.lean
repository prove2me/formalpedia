-- Prove2me | Definitions.hex_ec.hex_1f.Def_WeilConjectures_CurveTrace_TwistRootPullbackCompositionComplement
-- name    : WeilConjectures_CurveTrace_TwistRootPullbackCompositionComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:58:16.407561+00:00
-- url     : https://prove2.me/theorems/ec1f6e58-dcbb-5d60-a32a-b4d01b64e97e
-- title:
--   Pullback of global sections is compatible with composition; maps of acyclic resolutions agreeing on the augmentation induce the same map on sections
-- statement:
--   Let $g\colon W\to X$ and $f\colon X\to Y$ be isomorphisms of schemes. Sheaves are abelian sheaves on small étale sites and $\Gamma$ is global sections.
--
--   - `Godement.sectionsPullback_comp_app`: for a sheaf $F$ on $Y$, pullback of sections along $f$ followed by pullback of sections along $g$ equals pullback of sections along $g\,;f$ followed by the map induced by the canonical isomorphism $(g\,;f)^*F\cong g^*f^*F$. This statement holds for arbitrary morphisms $f$ and $g$, which need not be isomorphisms.
--   - `Godement.sections_map_eq_of_augmentation`: let $G$ be a sheaf on $W$, $s\colon G[0]\to A$ a quasi-isomorphism of bounded-below complexes, and $L$ a bounded-below complex whose terms are Ext-acyclic for the constant sheaf $\mathbb Z$. If two morphisms $\psi_1,\psi_2\colon A\to L$ satisfy $s\,;\psi_1=s\,;\psi_2$, then $\Gamma(\psi_1)$ and $\Gamma(\psi_2)$ have the same image in the derived category of abelian groups.
--
--   **Formalization Note.** Schemes are in universe $0$. In the second statement $L$ is zero below some degree $n$ (an instance argument). In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsIso f]` is not a hypothesis of `sectionsPullback_comp_app`; `[IsIso g]` is not a hypothesis of `sectionsPullback_comp_app`.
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
import Mathlib.Algebra.Homology.DerivedCategory.Plus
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
import Mathlib.CategoryTheory.Category.Basic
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
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {W X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (g : W ⟶ X) [IsIso g]

omit [IsIso f] [IsIso g] in

theorem _root_.WeilConjectures.CurveTrace.Godement.sectionsPullback_comp_app (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    (WeilConjectures.CurveTrace.Godement.sectionsPullback f).app F ≫ (WeilConjectures.CurveTrace.Godement.sectionsPullback g).app ((FiniteFields.Etale.smallEtalePullback f).obj F) =
      (WeilConjectures.CurveTrace.Godement.sectionsPullback (g ≫ f)).app F ≫
        (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := W)).map ((FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F) := by
  ext x
  change (WeilConjectures.Etale.constIso g (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫ (FiniteFields.Etale.smallEtalePullback g).map
      ((WeilConjectures.Etale.constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫ (FiniteFields.Etale.smallEtalePullback f).map x) =
    ((WeilConjectures.Etale.constIso (g ≫ f) (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫ (FiniteFields.Etale.smallEtalePullback (g ≫ f)).map x) ≫
      (FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F
  have hn : (FiniteFields.Etale.smallEtalePullback (g ≫ f)).map (x : WeilConjectures.Etale.const Y (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ F) ≫
      (FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F =
      (FiniteFields.Etale.smallEtalePullbackComp g f).hom.app (WeilConjectures.Etale.const Y (AddCommGrpCat.of (ULift.{1} ℤ))) ≫
        (FiniteFields.Etale.smallEtalePullback g).map ((FiniteFields.Etale.smallEtalePullback f).map x) :=
    (FiniteFields.Etale.smallEtalePullbackComp g f).hom.naturality _
  rw [Category.assoc, hn, ← Category.assoc, WeilConjectures.Etale.constIso_comp_inv f g, Category.assoc,
    ← CategoryTheory.Functor.map_comp]


theorem _root_.WeilConjectures.CurveTrace.Godement.sections_map_eq_of_augmentation {G : FiniteFields.Etale.SmallEtaleAbelianSheaf W}
    {A L : CochainComplex.Plus (FiniteFields.Etale.SmallEtaleAbelianSheaf W)}
    (n : ℤ) [L.obj.IsStrictlyGE n] (hL : ∀ q, CategoryTheory.Abelian.IsExtAcyclic (WeilConjectures.CurveTrace.Godement.integralSheaf W) (L.obj.X q))
    (s : WeilConjectures.CurveTrace.DerivedResolution.singlePlus G ⟶ A) [QuasiIso s.hom]
    (ψ₁ ψ₂ : A ⟶ L) (h : s ≫ ψ₁ = s ≫ ψ₂) :
    DerivedCategory.Q.map (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := W)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map ψ₁.hom) =
      DerivedCategory.Q.map (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := W)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map ψ₂.hom) := by
  let S := WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := W)
  let q := HomotopyCategory.Plus.quotient (FiniteFields.Etale.SmallEtaleAbelianSheaf W)
  let qA := HomotopyCategory.Plus.quotient Ab.{1}
  have hs : HomotopyCategory.Plus.quasiIso _ (q.map s) :=
    HomotopyCategory.Plus.quotient_map_mem_quasiIso s
  have : IsIso (DerivedCategory.Plus.Qh.map (q.map s)) :=
    Localization.inverts _ (HomotopyCategory.Plus.quasiIso _) _ hs
  have hQ : DerivedCategory.Plus.Qh.map (q.map ψ₁) = DerivedCategory.Plus.Qh.map (q.map ψ₂) := by
    apply (cancel_epi (DerivedCategory.Plus.Qh.map (q.map s))).1
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]
  have : IsIso (S.rightDerivedFunctorPlusUnit.app (q.obj L)) :=
    CategoryTheory.Abelian.isIso_rightDerivedFunctorPlusUnit_preadditiveCoyoneda (WeilConjectures.CurveTrace.Godement.integralSheaf W) L n hL
  have hu : ∀ ψ : A ⟶ L, DerivedCategory.Plus.Qh.map (S.mapHomotopyCategoryPlus.map (q.map ψ)) =
      S.rightDerivedFunctorPlusUnit.app (q.obj A) ≫
        S.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map (q.map ψ)) ≫
          inv (S.rightDerivedFunctorPlusUnit.app (q.obj L)) := fun ψ => by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact S.rightDerivedFunctorPlusUnit.naturality (q.map ψ)
  have hP : DerivedCategory.Plus.Qh.map (qA.map (S.mapCochainComplexPlus.map ψ₁)) =
      DerivedCategory.Plus.Qh.map (qA.map (S.mapCochainComplexPlus.map ψ₂)) := by
    have e := fun ψ : A ⟶ L => WeilConjectures.CurveTrace.functorHomotopyPlusIso_map S ψ
    simp only [WeilConjectures.CurveTrace.functorHomotopyPlusIso_hom, Category.comp_id, Category.id_comp] at e
    rw [← e ψ₁, ← e ψ₂, hu ψ₁, hu ψ₂, hQ]
  have hι := congrArg (fun z => DerivedCategory.Plus.ι.map z) hP
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient Ab.{1} (ComplexShape.up ℤ)).map
      ((S.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ₁.hom)) =
    DerivedCategory.Qh.map ((HomotopyCategory.quotient Ab.{1} (ComplexShape.up ℤ)).map
      ((S.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ₂.hom)) at hι
  apply (cancel_epi ((DerivedCategory.quotientCompQhIso Ab.{1}).hom.app _)).1
  rw [← DerivedCategory.quotientCompQhIso_hom_naturality,
    ← DerivedCategory.quotientCompQhIso_hom_naturality, hι]

section Strict

end Strict

end WeilConjectures.CurveTrace.Godement

end


