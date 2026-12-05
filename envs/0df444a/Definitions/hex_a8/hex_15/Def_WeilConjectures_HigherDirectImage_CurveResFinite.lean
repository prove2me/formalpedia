-- Prove2me | Definitions.hex_a8.hex_15.Def_WeilConjectures_HigherDirectImage_CurveResFinite
-- name    : WeilConjectures_HigherDirectImage_CurveResFinite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:37:24.73218+00:00
-- url     : https://prove2.me/theorems/a81502fe-b759-538c-b0d4-686fe11cd534
-- title:
--   Restriction maps and finite pushforwards
-- statement:
--   For $i:Z\to X$, the restriction $\mathrm{res}_i:H^q(X,F)\to H^q(Z,i^*F)$ is expressed through the pullback of $\operatorname{Ext}$; the file introduces `isTerminal_bc_bc` and `hfin f G q`: $H^q(X,f_*G)\to H^q(Y,G)$, $y\mapsto\mathrm{res}_f(y)\circ\varepsilon_G$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps and finite pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale WeilConjectures.Etale.CohPb WeilConjectures.Etale.GabberAffine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Scheme.{u}}

lemma res_eq_pbExt (i : Z ⟶ X) (F : SmallEtaleAbelianSheaf X) (q : ℕ)
    (x : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F q) :
    res i F q x = (Ext.mk₀ ((freeSheafFunctor _).map (tZ i))).comp
      (pbExt i q F (topEtale X) x) (zero_add q) := by
  rw [Gabber.res_apply, pbExt_apply, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  rfl

/-- The iterated base change of the final object is terminal. -/
def isTerminal_bc_bc (a : Z ⟶ Y) (b : Y ⟶ X) :
    IsTerminal ((smallEtaleBaseChange a).obj ((smallEtaleBaseChange b).obj (topEtale X))) :=
  (termIsTerminal Z).ofIso (asIso (tZ a) ≪≫ (smallEtaleBaseChange a).mapIso (asIso (tZ b)))

theorem res_congr {a a' : Z ⟶ X} (h : a = a') (F : SmallEtaleAbelianSheaf X) (q : ℕ)
    (x : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F q) :
    res a' F q x = (res a F q x).comp (Ext.mk₀ (eqToHom (by rw [h]))) (add_zero q) := by
  subst h
  rw [eqToHom_refl, Ext.comp_mk₀_id]

section Finite

variable (f : Y ⟶ X)

/-- The map `H^q(X, f_* G) → H^q(Y, G)` (restriction, then counit). -/
def hfin (G : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) ((smallEtalePushforward f).obj G) q →+
      Ext (freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) G q where
  toFun y := (res f _ q y).comp
    (Ext.mk₀ ((smallEtalePullbackPushforwardAdjunction f).counit.app G)) (add_zero q)
  map_zero' := by rw [map_zero, Ext.zero_comp]
  map_add' a b := by rw [map_add, Ext.add_comp]

lemma hfin_apply (G : SmallEtaleAbelianSheaf Y) (q : ℕ) y :
    hfin f G q y = (res f _ q y).comp
      (Ext.mk₀ ((smallEtalePullbackPushforwardAdjunction f).counit.app G)) (add_zero q) := rfl

end Finite

end WeilConjectures.HigherDirectImage.Res


