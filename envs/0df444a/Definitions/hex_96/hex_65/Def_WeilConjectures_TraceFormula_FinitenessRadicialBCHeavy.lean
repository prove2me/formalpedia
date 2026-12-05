-- Prove2me | Definitions.hex_96.hex_65.Def_WeilConjectures_TraceFormula_FinitenessRadicialBCHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessRadicialBCHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:56:26.714067+00:00
-- url     : https://prove2.me/theorems/96657145-a282-574c-99a1-3f6cae3c9aa7
-- title:
--   Base change along a universal homeomorphism of closed fibres
-- statement:
--   When the comparison map of closed fibres `phiY h s'` is integral, universally injective and surjective, the base change map `PhiBC h s' q G` is bijective (`bijective_PhiBC_univHomeo`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale
import Definitions.hex_f4.hex_0a.Def_WeilConjectures_HigherDirectImage_CurveRadInt
import Theorems.hex_01.hex_04.Thm_WeilConjectures_HigherDirectImage_Res_bijective_res_of_universalHomeo
import Theorems.hex_e3.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_PhiBC_eq_res

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change along a universal homeomorphism of closed fibres -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine
open ProLim CohPb

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Main

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

theorem bijective_PhiBC_univHomeo {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ X') [IsIntegralHom (phiY h s')] [UniversallyInjective (phiY h s')]
    [Surjective (phiY h s')] (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective (PhiBC h s' q G) := by
  have := isIso_thetaBC h s' G
  have e : ⇑(PhiBC h s' q G) =
      (fun z ↦ z.comp (Ext.mk₀ (asIso (thetaBC h s' G)).hom) (add_zero q)) ∘
        ⇑(GabberAffine.res (phiY h s') ((smallEtalePullback (psh (s' ≫ g) f)).obj G) q) ∘
          (fun w ↦ w.comp (Ext.mk₀ ((pstarIso (psh (s' ≫ g) f)).app G).hom) (add_zero q)) :=
    funext (WeilConjectures.TraceFormula.Finiteness.PhiBC_eq_res h s' q G)
  rw [e]
  exact (CohPb.ext_postcomp_bijective _ q).comp
    ((WeilConjectures.HigherDirectImage.Res.bijective_res_of_universalHomeo (phiY h s') _ q).comp
      (CohPb.ext_postcomp_bijective _ q))

variable [IsIntegralHom g] [UniversallyInjective g] [Surjective g]

end Main

end WeilConjectures.TraceFormula.Finiteness


