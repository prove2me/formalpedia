-- Prove2me | Definitions.hex_15.hex_16.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:23:44.043202+00:00
-- url     : https://prove2.me/theorems/15163740-e8ad-5d01-aff7-541231eb5bf0
-- title:
--   Functors along an isomorphism of schemes
-- statement:
--   For an isomorphism $\varphi:Y\cong Y'$: $(\varphi^{-1})_*\cong\varphi^*$ (`pushforwardInvIsoPullback`) and $\varphi_!\cong(\varphi^{-1})^*$ (`shriekIsoPullbackInv`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_44.hex_fe.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Functors along an isomorphism of schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section IsoShriek

variable {Y Y' : Scheme.{u}} (φ : Y ≅ Y')

/-- Pushforward along `φ.inv` is pullback along `φ.hom`. -/
def pushforwardInvIsoPullback : smallEtalePushforward φ.inv ≅ smallEtalePullback φ.hom :=
  have h : IsPullback φ.hom (𝟙 Y) φ.inv (𝟙 Y) := IsPullback.of_vert_isIso ⟨by simp⟩
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (smallEtalePullbackId Y).symm ≪≫
    bcIso h ≪≫ Functor.isoWhiskerLeft _ (smallEtalePushforwardId Y) ≪≫ Functor.rightUnitor _

/-- Extension by zero along `φ.hom` is pullback along `φ.inv`. -/
def shriekIsoPullbackInv : shriek φ.hom ≅ smallEtalePullback φ.inv :=
  (shriekAdj φ.hom).leftAdjointUniq
    ((smallEtalePullbackPushforwardAdjunction φ.inv).ofNatIsoRight
      (pushforwardInvIsoPullback φ ≪≫ (restrIsoPullback φ.hom).symm))

end IsoShriek

end WeilConjectures.TraceFormula.Finiteness


