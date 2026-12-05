-- Prove2me | Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
-- name    : WeilConjectures_Etale_CohPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:10.784449+00:00
-- url     : https://prove2.me/theorems/8da6a4dd-c4d0-57bb-b494-abe63162cb5d
-- title:
--   Pullback of Ext classes out of free sheaves along a morphism of schemes
-- statement:
--   For a morphism of schemes $a:A\to B$ (universe $u$):
--   - `bcComp a b` is, for $A\xrightarrow{a}B\xrightarrow{b}C$, the canonical isomorphism between base change of étale objects along the composite $A\to C$ and the composite of base changes along $b$ then $a$.
--   - `pbExt a q G W` is the additive map
--   $$\operatorname{Ext}^q(\mathbb Z[W],G)\to\operatorname{Ext}^q(\mathbb Z[W\times_BA],a^{*}G),$$
--   for an abelian sheaf $G$ on $B_{ét}$ and an étale $B$-scheme $W$: apply the exact functor $a^{*}$ and identify $a^{*}\mathbb Z[W]$ with $\mathbb Z[W\times_BA]$. It is natural in $W$ (`pbExt_naturality`) and compatible with equalities $a=a'$ (`pbExt_congr`).
--   - `pstarIso a` identifies the pullback functor obtained as left adjoint of the pushforward along base change with the pullback functor `smallEtalePullback a` (uniqueness of adjoints).
--
--   In terms of cohomology, `pbExt` is the pullback map $H^q(W,G)\to H^q(W\times_BA,a^{*}G)$.
-- source:
--   Auxiliary constructions of this formalization (pullback in étale cohomology), no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5e.hex_a9.Def_WeilConjectures_Etale_ExtMapFunctor
import Definitions.hex_64.hex_ea.Def_WeilConjectures_Etale_FreeIsoCoherence
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_46.hex_85.Def_WeilConjectures_Etale_ProLimitCompare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of Ext classes out of free sheaves along a morphism of schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CohPb

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {A B C : Scheme.{u}}

/-- Base change of étale objects along a composite is the composite of the base changes. -/
def bcComp (a : A ⟶ B) (b : B ⟶ C) :
    smallEtaleBaseChange (a ≫ b) ≅ smallEtaleBaseChange b ⋙ smallEtaleBaseChange a := by
  change MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ (a ≫ b) ≅
    MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ b ⋙
      MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ a
  exact MorphismProperty.Over.pullbackComp a b

/-- Pullback along `a` of a class in `Ext^q(ℤ[W], G)`, landing in `Ext^q(ℤ[W ×_B A], a^* G)`. -/
def pbExt (a : A ⟶ B) (q : ℕ) (G : SmallEtaleAbelianSheaf B) (W : B.Etale) :
    Ext (freeSheaf (smallEtaleSiteTopology B) W) G q →+
      Ext (freeSheaf (smallEtaleSiteTopology A) ((smallEtaleBaseChange a).obj W))
        ((smallEtalePullback a).obj G) q where
  toFun x := (Ext.mk₀ (pullbackFreeIso a W).inv).comp (x.mapExactFunctor (smallEtalePullback a))
    (zero_add q)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero]
  map_add' x y := by rw [Ext.mapExactFunctor_add, Ext.comp_add]

lemma pbExt_apply (a : A ⟶ B) (q : ℕ) (G : SmallEtaleAbelianSheaf B) (W : B.Etale) x :
    pbExt a q G W x = (Ext.mk₀ (pullbackFreeIso a W).inv).comp
      (x.mapExactFunctor (smallEtalePullback a)) (zero_add q) := rfl

lemma pbExt_naturality (a : A ⟶ B) (q : ℕ) (G : SmallEtaleAbelianSheaf B) {W' W : B.Etale}
    (c : W' ⟶ W) x :
    pbExt a q G W' ((Ext.mk₀ ((freeSheafFunctor _).map c)).comp x (zero_add q)) =
      (Ext.mk₀ ((freeSheafFunctor _).map ((smallEtaleBaseChange a).map c))).comp
        (pbExt a q G W x) (zero_add q) := by
  rw [pbExt_apply, pbExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, leftAdjFreeIso_inv_naturality]

theorem pbExt_congr {a a' : A ⟶ B} (h : a = a') (q : ℕ) (G : SmallEtaleAbelianSheaf B)
    (W : B.Etale) x :
    pbExt a' q G W x =
      (Ext.mk₀ ((freeSheafFunctor _).map (eqToHom (by rw [h])))).comp
        ((pbExt a q G W x).comp (Ext.mk₀ (eqToHom (by rw [h]))) (add_zero q)) (zero_add q) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp,
    Ext.comp_mk₀_id]

/-- The pullback functor defined as left adjoint of pushforward along base change is isomorphic to `smallEtalePullback a`. -/
def pstarIso (a : A ⟶ B) : pstar a ≅ smallEtalePullback a :=
  (pAdj a).leftAdjointUniq (smallEtalePullbackPushforwardAdjunction a)

lemma pullbackFreeIso_inv_eq (a : A ⟶ B) (W : B.Etale) :
    (pullbackFreeIso a W).inv = (pFreeIso a W).inv ≫ (pstarIso a).hom.app _ := by
  have h := leftAdjFreeIso_uniq (smallEtaleSiteTopology A) (smallEtaleSiteTopology B)
    (smallEtaleBaseChange a) (pAdj a) (smallEtalePullbackPushforwardAdjunction a) W
  rw [← cancel_epi (pullbackFreeIso a W).hom, Iso.hom_inv_id]
  erw [h]
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact ((pstarIso a).inv_hom_id_app _).symm

end WeilConjectures.Etale.CohPb


