-- Prove2me | Definitions.hex_4c.hex_df.Def_WeilConjectures_Etale_CohPullbackHeavy
-- name    : WeilConjectures_Etale_CohPullbackHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:13:39.922835+00:00
-- url     : https://prove2.me/theorems/4cdf4a5d-73c6-5d89-aed3-696ac117369d
-- title:
--   The pullback of Ext classes computed with the adjoint pullback functor
-- statement:
--   For a morphism of schemes $a:A\to B$, an abelian sheaf $G$ on $B_{ét}$, an étale $B$-scheme $W$ and $q\ge 0$, the pullback map `pbExt a q G W` on $\operatorname{Ext}^q(\mathbb Z[W],G)$ equals the map obtained by applying the left adjoint pullback functor `pstar a`, identifying `pstar a` of a free sheaf with a free sheaf, and composing with the isomorphism `pstarIso a` at $G$ (`pbExt_eq_pstar`).
--
--   This is the heavy companion of the bundle on pullback of Ext classes: it holds this comparison, which that bundle leaves aside.
-- source:
--   Auxiliary result of this formalization (bookkeeping of canonical isomorphisms), no specific source.  Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_7a.hex_b3.Thm_WeilConjectures_ExtMap_mapExactFunctor_iso
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The pullback of Ext classes computed with the adjoint pullback functor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CohPb

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {A B C : Scheme.{u}}

theorem pbExt_eq_pstar (a : A ⟶ B) (q : ℕ) (G : SmallEtaleAbelianSheaf B) (W : B.Etale) x :
    pbExt a q G W x =
      ((Ext.mk₀ (pFreeIso a W).inv).comp (x.mapExactFunctor (pstar a))
        (zero_add q)).comp (Ext.mk₀ ((pstarIso a).hom.app G)) (add_zero q) := by
  rw [pbExt_apply, ExtMap.mapExactFunctor_iso (pstar a) (smallEtalePullback a) (pstarIso a) x,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, pullbackFreeIso_inv_eq, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id, Ext.comp_assoc_of_third_deg_zero]

end WeilConjectures.Etale.CohPb


