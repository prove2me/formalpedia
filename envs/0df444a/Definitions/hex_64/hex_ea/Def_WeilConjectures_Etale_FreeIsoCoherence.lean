-- Prove2me | Definitions.hex_64.hex_ea.Def_WeilConjectures_Etale_FreeIsoCoherence
-- name    : WeilConjectures_Etale_FreeIsoCoherence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T09:32:22.301826+00:00
-- url     : https://prove2.me/theorems/64eac8bd-12b5-47a7-bad4-bcb6d9732048
-- title:
--   Coherence of the image of free sheaves under left adjoints of direct images
-- statement:
--   Let $\Phi\colon C'\to C$ be a continuous functor of sites and $L\dashv\Phi_*$ an adjunction on abelian sheaves; recall $L\,\mathbb Z[W]\cong\mathbb Z[\Phi W]$.
--
--   - Under the adjunction, a morphism $L\,\mathbb Z[W]\cong\mathbb Z[\Phi W]\xrightarrow{\beta}Z$ corresponds to the morphism $\mathbb Z[W]\to\Phi_*Z$ attached to $\beta$; both correspond to the same section of $Z$ over $\Phi W$.
--   - The isomorphism does not depend on the choice of left adjoint: for two left adjoints $L$, $L'$ of $\Phi_*$, the two isomorphisms differ by the canonical isomorphism $L\cong L'$.
--   - For three sites and continuous functors with $\Phi\cong\Phi_2\Phi_1$ (in the appropriate order), the composite of left adjoints is identified with the left adjoint of the composite.
--   - A general identity: for adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ and $\alpha\colon L_2\to L_1$, transposing $\alpha_X$ followed by $f$ under the second adjunction equals transposing $f$ under the first, followed by the conjugate of $\alpha$.
-- source:
--   Formal properties of adjunctions; no published statement was used. Mathlib: `CategoryTheory.conjugateEquiv`, `Adjunction.leftAdjointUniq`. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_de.hex_b9.Def_WeilConjectures_Etale_ShriekExact
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Coherence of the image of free sheaves under left adjoints of direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

lemma homEquiv_conj {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁) {X : C} {Y : D} (f : L₁.obj X ⟶ Y) :
    adj₂.homEquiv _ _ (α.app X ≫ f) =
      adj₁.homEquiv _ _ f ≫ (conjugateEquiv adj₁ adj₂ α).app Y := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv adj₁ adj₂ α X, Category.assoc, Category.assoc]
  congr 1
  exact ((conjugateEquiv adj₁ adj₂ α).naturality f).symm

section Generic

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  {C' : Type (u + 1)} [Category.{u} C'] (J' : GrothendieckTopology C')
  [HasSheafify J Ab.{u + 1}] [HasSheafify J' Ab.{u + 1}] (Φ : C' ⥤ C) [Φ.IsContinuous J' J]

lemma homEquiv_leftAdjFreeIso_hom {L : Sheaf J' Ab.{u + 1} ⥤ Sheaf J Ab.{u + 1}}
    (adj : L ⊣ Φ.sheafPushforwardContinuous Ab.{u + 1} J' J) (W : C')
    {Z : Sheaf J Ab.{u + 1}} (β : freeSheaf J (Φ.obj W) ⟶ Z) :
    adj.homEquiv _ _ ((leftAdjFreeIso J J' Φ adj W).hom ≫ β) = homFreePush J J' Φ W Z β := by
  rw [leftAdjFreeIso_hom, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    ← homFreePush_comp, Category.id_comp]

lemma homEquiv_leftAdjFreeIso_hom' {L : Sheaf J' Ab.{u + 1} ⥤ Sheaf J Ab.{u + 1}}
    (adj : L ⊣ Φ.sheafPushforwardContinuous Ab.{u + 1} J' J) (W : C') :
    adj.homEquiv _ _ (leftAdjFreeIso J J' Φ adj W).hom = homFreePush J J' Φ W _ (𝟙 _) := by
  rw [leftAdjFreeIso_hom, Equiv.apply_symm_apply]

lemma homFreeSheafEquiv_homFreePush (W : C') {Z : Sheaf J Ab.{u + 1}}
    (β : freeSheaf J (Φ.obj W) ⟶ Z) :
    homFreeSheafEquiv J' W _ (homFreePush J J' Φ W Z β) = homFreeSheafEquiv J (Φ.obj W) Z β :=
  Equiv.apply_symm_apply _ _

theorem leftAdjFreeIso_uniq {L L' : Sheaf J' Ab.{u + 1} ⥤ Sheaf J Ab.{u + 1}}
    (adj : L ⊣ Φ.sheafPushforwardContinuous Ab.{u + 1} J' J)
    (adj' : L' ⊣ Φ.sheafPushforwardContinuous Ab.{u + 1} J' J) (W : C') :
    (leftAdjFreeIso J J' Φ adj' W).hom =
      (adj.leftAdjointUniq adj').inv.app _ ≫ (leftAdjFreeIso J J' Φ adj W).hom := by
  apply (adj'.homEquiv _ _).injective
  rw [homEquiv_leftAdjFreeIso_hom', homEquiv_conj adj adj', homEquiv_leftAdjFreeIso_hom']
  have : conjugateEquiv adj adj' (adj.leftAdjointUniq adj').inv = 𝟙 _ := by
    rw [Adjunction.leftAdjointUniq, Iso.symm_inv, conjugateIsoEquiv_symm_apply_hom,
      Equiv.apply_symm_apply]
    rfl
  rw [this, NatTrans.id_app, Category.comp_id]

end Generic

section Comp

variable {C₁ : Type (u + 1)} [Category.{u} C₁] (J₁ : GrothendieckTopology C₁)
  {C₂ : Type (u + 1)} [Category.{u} C₂] (J₂ : GrothendieckTopology C₂)
  {C₃ : Type (u + 1)} [Category.{u} C₃] (J₃ : GrothendieckTopology C₃)
  [HasSheafify J₁ Ab.{u + 1}] [HasSheafify J₂ Ab.{u + 1}] [HasSheafify J₃ Ab.{u + 1}]
  (Φ₁ : C₂ ⥤ C₁) (Φ₂ : C₃ ⥤ C₂) (Φ : C₃ ⥤ C₁)
  [Φ₁.IsContinuous J₂ J₁] [Φ₂.IsContinuous J₃ J₂] [Φ.IsContinuous J₃ J₁]
  (ε : Φ₂ ⋙ Φ₁ ≅ Φ)
  {L₁ : Sheaf J₂ Ab.{u + 1} ⥤ Sheaf J₁ Ab.{u + 1}}
  (adj₁ : L₁ ⊣ Φ₁.sheafPushforwardContinuous Ab.{u + 1} J₂ J₁)
  {L₂ : Sheaf J₃ Ab.{u + 1} ⥤ Sheaf J₂ Ab.{u + 1}}
  (adj₂ : L₂ ⊣ Φ₂.sheafPushforwardContinuous Ab.{u + 1} J₃ J₂)
  {L : Sheaf J₃ Ab.{u + 1} ⥤ Sheaf J₁ Ab.{u + 1}}
  (adj : L ⊣ Φ.sheafPushforwardContinuous Ab.{u + 1} J₃ J₁)

/-- The composite of the left adjoints of two direct image functors is the left adjoint of the direct image along the composite functor. -/
abbrev compIso : L₂ ⋙ L₁ ≅ L :=
  Adjunction.leftAdjointCompIso adj₂ adj₁ adj
    (Functor.sheafPushforwardContinuousComp' ε Ab.{u + 1} J₃ J₂ J₁)

end Comp

end WeilConjectures.Etale


