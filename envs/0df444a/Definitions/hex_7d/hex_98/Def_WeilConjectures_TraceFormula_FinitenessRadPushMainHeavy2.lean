-- Prove2me | Definitions.hex_7d.hex_98.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:09:09.567874+00:00
-- url     : https://prove2.me/theorems/7d98003d-29e2-5c65-bfc3-6f14750655a8
-- title:
--   Pushforward along a universal homeomorphism preserves local constancy
-- statement:
--   For $h$ finite, universally injective and surjective with étale-local lifting, $h_*$ preserves finite locally constant sheaves (`isFiniteLocallyConstant_pushforward_univHomeo`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_be.hex_d9.Thm_WeilConjectures_TraceFormula_Finiteness_isFiniteLocallyConstant_of_forall
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_0e.hex_52.Def_WeilConjectures_TraceFormula_FinitenessRadPushMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along a universal homeomorphism preserves local constancy -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Push

variable {V' V : Scheme.{u}} (h : V' ⟶ V)

theorem isFiniteLocallyConstant_pushforward_univHomeo [IsFinite h] [UniversallyInjective h]
    [Surjective h] (hL : EtaleLocalLiftHyp h) (G : SmallEtaleAbelianSheaf V')
    (hG : IsFiniteLocallyConstant G) :
    IsFiniteLocallyConstant ((smallEtalePushforward h).obj G) := by
  obtain ⟨P⟩ := hG
  refine WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_of_forall _ fun v ↦ ?_
  obtain ⟨v', rfl⟩ := h.surjective v
  obtain ⟨j, u', hu'⟩ := P.cover.exists_eq v'
  have hE : Etale (P.cover.f j) := P.cover.map_prop j
  obtain ⟨U, f, hf, φ, hφ, w, hw⟩ := hL (P.cover.f j) hE u'
  have : IsIntegralHom (pullback.fst f h) :=
    MorphismProperty.pullback_fst (P := @IsIntegralHom) _ _ inferInstance
  have : UniversallyInjective (pullback.fst f h) :=
    MorphismProperty.pullback_fst (P := @UniversallyInjective) _ _ inferInstance
  have : Surjective (pullback.fst f h) :=
    MorphismProperty.pullback_fst (P := @Surjective) _ _ inferInstance
  let M := P.coefficient j
  let e2 : (smallEtalePullback (pullback.snd f h)).obj G ≅ constSh (pullback f h) M :=
    eqToIso (congrArg (fun k ↦ (smallEtalePullback k).obj G) hφ.symm) ≪≫
      (smallEtalePullbackComp φ (P.cover.f j)).app G ≪≫
      (smallEtalePullback φ).mapIso (P.pullbackIso j) ≪≫
      (smallEtalePullbackConstantIso φ).app M
  refine ⟨U, f, hf, M, P.coefficient_finite j, ⟨pullback.fst f h w, ?_⟩,
    ⟨(bcIso (IsPullback.of_hasPullback f h).flip).app G ≪≫
      (smallEtalePushforward (pullback.fst f h)).mapIso e2 ≪≫
      (constIsoPushforwardConst (pullback.fst f h) M).symm⟩⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
    ← hφ, Scheme.Hom.comp_apply, hw, hu']

end Push

end WeilConjectures.TraceFormula.Finiteness


