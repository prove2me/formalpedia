-- Prove2me | Definitions.hex_ec.hex_89.Def_WeilConjectures_HigherDirectImage_CurveR0
-- name    : WeilConjectures_HigherDirectImage_CurveR0
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:46:05.572201+00:00
-- url     : https://prove2.me/theorems/ec89bd0a-d380-5430-9793-ad63a5793e39
-- title:
--   Pushforward of a constant sheaf along a geometrically connected morphism
-- statement:
--   Let $f:X\to V$ be geometrically connected and universally open. Then $f_*A_X\simeq A_V$ for every abelian group $A$ (`pushforwardConstIso`), hence $R^0f_*A_X\simeq A_V$ (`higherDirectImageZeroConstIso`): locally constant functions on $X\times_VU$ are those of $U$ (`bijective_comap_of_geometricallyConnected`).
-- source:
--   Standard consequence of the connectedness of geometric fibres; formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_ea.hex_90.Def_FiniteFields_Etale_ConstructibleStalks
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_f8.hex_8f.Def_FiniteFields_Etale_Points
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward of a constant sheaf along a geometrically connected morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem bijective_comap_of_geometricallyConnected {Y U : Scheme.{u}} (g : Y ⟶ U)
    [GeometricallyConnected g] [UniversallyOpen g] (A : Type*) :
    Function.Bijective (LocallyConstant.comap (Z := A) g.base.hom) := by
  have hsurj : Function.Surjective g := g.surjective
  refine ⟨fun h₁ h₂ h ↦ ?_, fun k ↦ ?_⟩
  · ext u
    obtain ⟨y, rfl⟩ := hsurj u
    exact DFunLike.congr_fun h y
  · have hq : Topology.IsQuotientMap g :=
      g.isOpenMap.isQuotientMap g.continuous hsurj

    have hfib : ∀ y y' : Y, g y = g y' → k y = k y' := by
      intro y y' h
      have hc := g.isConnected_preimage_singleton (g y)
      exact k.apply_eq_of_isPreconnected hc.isPreconnected rfl h.symm
    let h₀ : U → A := fun u ↦ k (hsurj u).choose
    have hfac : ∀ y, h₀ (g y) = k y := fun y ↦ hfib _ _ (hsurj (g y)).choose_spec
    have hloc : IsLocallyConstant h₀ := by
      intro s
      rw [← hq.isOpen_preimage]
      have : g.base ⁻¹' (h₀ ⁻¹' s) = k ⁻¹' s := by
        ext y
        simp only [Set.mem_preimage]
        change h₀ (g y) ∈ s ↔ k y ∈ s
        rw [hfac]
      rw [this]
      exact k.isLocallyConstant s
    refine ⟨⟨h₀, hloc⟩, ?_⟩
    ext y
    exact hfac y

variable {X V : Scheme.{u}} (f : X ⟶ V) (A : Ab.{u + 1})

abbrev fU (U : V.Etale) : ((smallEtaleBaseChange f).obj U).left ⟶ U.left :=
  pullback.fst U.hom f

def r0Map : LC (X := V) A ⟶ (smallEtalePushforward f).obj (LC (X := X) A) :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom
        (LocallyConstant.comapAddMonoidHom (fU f U.unop).base.hom)
     naturality := fun U U' a ↦ by
        ext h
        apply LocallyConstant.ext
        intro y
        have e : ((smallEtaleBaseChange f).map a.unop).left ≫ fU f U.unop =
            fU f U'.unop ≫ a.unop.left := pullback.lift_fst _ _ _
        let h' : LocallyConstant U.unop.left A := h
        first
          | exact congrArg (fun φ : _ ⟶ U.unop.left ↦ h' (φ y)) e
          | exact congrArg (fun φ : _ ⟶ U.unop.left ↦ h' (φ y)) e.symm }⟩

variable [GeometricallyConnected f] [UniversallyOpen f]

instance isIso_r0Map : IsIso (r0Map f A) := by
  have happ : ∀ U : V.Etaleᵒᵖ, IsIso
      (((sheafToPresheaf (Scheme.smallEtaleTopology V) Ab.{u + 1}).map (r0Map f A)).app U) := by
    intro U
    rw [ConcreteCategory.isIso_iff_bijective]
    have : GeometricallyConnected (pullback.fst U.unop.hom f) := inferInstance
    have : UniversallyOpen (pullback.fst U.unop.hom f) :=
      MorphismProperty.pullback_fst _ _ ‹UniversallyOpen f›
    exact bijective_comap_of_geometricallyConnected (pullback.fst U.unop.hom f) A
  have : IsIso ((sheafToPresheaf (Scheme.smallEtaleTopology V) Ab.{u + 1}).map (r0Map f A)) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (sheafToPresheaf (Scheme.smallEtaleTopology V) Ab.{u + 1})

def pushforwardConstIso : (smallEtalePushforward f).obj (const X A) ≅ const V A :=
  (smallEtalePushforward f).mapIso (constIsoLC (X := X) A) ≪≫
    (asIso (r0Map f A)).symm ≪≫ (constIsoLC (X := V) A).symm

def higherDirectImageZeroConstIso : (higherDirectImage f 0).obj (const X A) ≅ const V A :=
  (higherDirectImageZeroIso f).app _ ≪≫ pushforwardConstIso f A

theorem isFiniteLocallyConstant_higherDirectImage_zero [Finite (ToType A)] :
    IsFiniteLocallyConstant ((higherDirectImage f 0).obj (const X A)) :=
  (isFiniteLocallyConstant_iso (higherDirectImageZeroConstIso f A)).2
    (isFiniteLocallyConstant_constant V A)

end WeilConjectures.HigherDirectImage.Curve


