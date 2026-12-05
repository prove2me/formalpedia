-- Prove2me | Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveRadIntHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:38:47.886145+00:00
-- url     : https://prove2.me/theorems/ef21ca49-7c7f-503f-a054-1ca8a3d78221
-- title:
--   Cohomology is invariant under universal homeomorphisms
-- statement:
--   For $g$ integral, universally injective and surjective, $h_g:H^q(X,g_*G)\to H^q(Y,G)$ and $\mathrm{res}_g:H^q(X,F)\to H^q(Y,g^*F)$ are bijective.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), p. 65. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 45.4 (tag 03SI), topological invariance of étale cohomology, p. 67. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_f4.hex_0a.Def_WeilConjectures_HigherDirectImage_CurveRadInt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology is invariant under universal homeomorphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

theorem hfin_bijective_integral [IsIntegralHom g] (G : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    Function.Bijective (hfin g G q) := by
  have hτ : IsIso (tau g) := by
    rw [tau]
    infer_instance
  have e : ∀ y, hfin g G q y = (Ext.mk₀ (tau g)).comp
      (extAdj (smallEtalePullbackPushforwardAdjunction g) _ G q y) (zero_add q) := by
    intro y
    rw [hfin_apply, Gabber.res_apply, extAdj_apply, Ext.comp_assoc_of_third_deg_zero]
  have hb := extAdj_bijective (smallEtalePullbackPushforwardAdjunction g)
    (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) G q
  refine ⟨fun a b h ↦ hb.1 ?_, fun z ↦ ?_⟩
  · rw [e, e] at h
    have := congrArg (fun w ↦ (Ext.mk₀ (inv (tau g))).comp w (zero_add q)) h
    simpa only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id,
      Ext.mk₀_id_comp] using this
  · obtain ⟨y, hy⟩ := hb.2 ((Ext.mk₀ (inv (tau g))).comp z (zero_add q))
    refine ⟨y, ?_⟩
    rw [e, hy, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
      Ext.mk₀_id_comp]

theorem bijective_res_of_isIso_unit_integral [IsIntegralHom g] (F : SmallEtaleAbelianSheaf X)
    (q : ℕ) [IsIso ((smallEtalePullbackPushforwardAdjunction g).unit.app F)] :
    Function.Bijective (res g F q) := by
  have e : ⇑(res g F q) = ⇑(hfin g ((smallEtalePullback g).obj F) q) ∘
      (fun x ↦ x.comp (Ext.mk₀ ((smallEtalePullbackPushforwardAdjunction g).unit.app F))
        (add_zero q)) :=
    funext (res_eq_hfin_unit g F q)
  rw [e]
  exact (hfin_bijective_integral g _ q).comp (CohPb.ext_postcomp_bijective
    (X := freeSheaf (smallEtaleSiteTopology X) (topEtale X))
    (asIso ((smallEtalePullbackPushforwardAdjunction g).unit.app F)) q)

variable [IsIntegralHom g] [UniversallyInjective g] [Surjective g]

end WeilConjectures.HigherDirectImage.Res


