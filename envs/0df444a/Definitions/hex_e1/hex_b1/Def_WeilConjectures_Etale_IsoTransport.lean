-- Prove2me | Definitions.hex_e1.hex_b1.Def_WeilConjectures_Etale_IsoTransport
-- name    : WeilConjectures_Etale_IsoTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:05:07.889338+00:00
-- url     : https://prove2.me/theorems/e1b19358-e93c-567d-a161-d07dfb115162
-- title:
--   Étale sheaves transported along an isomorphism of schemes
-- statement:
--   For an isomorphism of schemes $\theta:Y'\to Y$, base change along $\theta^{-1}$ is an equivalence of small étale sites (`bcInv`), and $(\theta^{-1})_*$ (`pushInv`) is an additive equivalence of categories of abelian sheaves, with explicit sections $((\theta^{-1})_*F)(V)=F(V\times_{Y'}Y)$. It sends $\mathbb G_{m,Y}$ to $\mathbb G_{m,Y'}$ (`pushGmIso`) and is isomorphic to $\theta^*$.
-- source:
--   Formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale sheaves transported along an isomorphism of schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (θ : Y' ⟶ Y) [IsIso θ]

abbrev bcInv : SmallEtaleSite Y' ⥤ SmallEtaleSite Y := smallEtaleBaseChange (inv θ)

abbrev pushInv : SmallEtaleAbelianSheaf Y ⥤ SmallEtaleAbelianSheaf Y' :=
  smallEtalePushforward (inv θ)

lemma bcInv_map_fst {U V : Y'.Etale} (h : V ⟶ U) :
    ((bcInv θ).map h).left ≫ pullback.fst U.hom (inv θ) = pullback.fst V.hom (inv θ) ≫ h.left := by
  unfold bcInv smallEtaleBaseChange
  exact pullback.lift_fst _ _ _

def bcForgetIso : bcInv θ ⋙ etaleToScheme Y ≅ etaleToScheme Y' :=
  NatIso.ofComponents (fun V ↦ @asIso _ _ _ _ (pullback.fst V.hom (inv θ))
    (pullback_fst_iso_of_right_iso _ _)) (fun {V U} h ↦ by
    change ((bcInv θ).map h).left ≫ pullback.fst U.hom (inv θ) = _
    rw [bcInv_map_fst]
    rfl)

def pushGmIso : (pushInv θ).obj (Gm Y) ≅ Gm Y' :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerRight (NatIso.op (bcForgetIso θ)).symm
    (Scheme.Γ ⋙ unitsAb))

abbrev pushθ : SmallEtaleAbelianSheaf Y' ⥤ SmallEtaleAbelianSheaf Y := smallEtalePushforward θ

def pushforwardCongr {X Z : Scheme.{0}} {f g : X ⟶ Z} (h : f = g) :
    smallEtalePushforward f ≅ smallEtalePushforward g :=
  eqToIso (congrArg smallEtalePushforward h)

def pushInvComp : pushInv θ ⋙ pushθ θ ≅ 𝟭 _ :=
  smallEtalePushforwardComp (inv θ) θ ≪≫ pushforwardCongr (IsIso.inv_hom_id θ) ≪≫
    smallEtalePushforwardId Y

def pushCompInv : pushθ θ ⋙ pushInv θ ≅ 𝟭 _ :=
  smallEtalePushforwardComp θ (inv θ) ≪≫ pushforwardCongr (IsIso.hom_inv_id θ) ≪≫
    smallEtalePushforwardId Y'

def pushInvEquiv : SmallEtaleAbelianSheaf Y ≌ SmallEtaleAbelianSheaf Y' :=
  CategoryTheory.Equivalence.mk (pushInv θ) (pushθ θ) (pushInvComp θ).symm (pushCompInv θ)

def pullbackIsoPushforward : smallEtalePullback θ ≅ pushInv θ :=
  (smallEtalePullbackPushforwardAdjunction θ).leftAdjointUniq (pushInvEquiv θ).toAdjunction

instance pushInv_isEquivalence : (pushInv θ).IsEquivalence := (pushInvEquiv θ).isEquivalence_functor

instance pushInv_additive : (pushInv θ).Additive := Functor.additive_of_preserves_binary_products _

def constPushIso (A : Ab.{1}) : (pushInv θ).obj (const Y A) ≅ const Y' A :=
  ((pullbackIsoPushforward θ).app (const Y A)).symm ≪≫ constIso θ A

theorem pullbackH_eq_push (A : Ab.{1}) (i : ℕ) (e : SmallEtaleCohomology Y (const Y A) i) :
    pullbackH θ A i e = (Abelian.Ext.mk₀ (constPushIso θ (AddCommGrpCat.of (ULift ℤ))).inv).comp
      ((e.mapExactFunctor (pushInv θ)).comp (Abelian.Ext.mk₀ (constPushIso θ A).hom) (add_zero i))
      (zero_add i) := by
  simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← mapExactFunctor_natIso (smallEtalePullback θ) (pushInv θ) (pullbackIsoPushforward θ) e]
  simp only [constPushIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Abelian.Ext.comp_assoc_of_second_deg_zero,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc,
    Abelian.Ext.mk₀_comp_mk₀, Category.assoc, Iso.hom_inv_id_app_assoc]
  erw [Iso.hom_inv_id_app, Category.comp_id]

end WeilConjectures.Etale


