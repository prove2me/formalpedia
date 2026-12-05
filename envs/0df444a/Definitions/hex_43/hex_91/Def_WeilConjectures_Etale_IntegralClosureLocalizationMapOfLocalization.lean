-- Prove2me | Definitions.hex_43.hex_91.Def_WeilConjectures_Etale_IntegralClosureLocalizationMapOfLocalization
-- name    : WeilConjectures_Etale_IntegralClosureLocalizationMapOfLocalization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:31.457162+00:00
-- url     : https://prove2.me/theorems/43919609-b3c7-5a03-9cb5-512c3ca7adf1
-- title:
--   The map between integral closures induced by a localization map
-- statement:
--   Let $R\to Y$ be a ring map, $R\to R_M$ and $Y\to Y_M$ ring maps (typically $R_M=M^{-1}R$ and $Y_M=M^{-1}Y$ for a multiplicative subset $M\subseteq R$), with $R\to Y\to Y_M$ and $R\to R_M\to Y_M$ compatible scalar towers. `integralClosureLocalizationMap_ofLocalization` is the ring map from the integral closure of $R$ in $Y$ to the integral closure of $R_M$ in $Y_M$ sending $y$ to its image in $Y_M$, which is integral over $R$, hence over $R_M$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map between integral closures induced by a localization map -/

set_option autoImplicit false

namespace WeilConjectures.Etale

variable {R Y Rₘ Yₘ : Type} [CommRing R] [CommRing Y] [Algebra R Y] (M : Submonoid R)
  [CommRing Rₘ] [CommRing Yₘ] [Algebra R Rₘ] [IsLocalization M Rₘ] [Algebra Y Yₘ] [Algebra R Yₘ]
  [Algebra Rₘ Yₘ] [IsScalarTower R Y Yₘ] [IsScalarTower R Rₘ Yₘ]

/-- The ring map from the integral closure of `R` in `Y` to that of `Rₘ` in `Yₘ` induced by `Y → Yₘ`. -/
def integralClosureLocalizationMap_ofLocalization : integralClosure R Y →+* integralClosure Rₘ Yₘ :=
  ((algebraMap Y Yₘ).comp (integralClosure R Y).val.toRingHom).codRestrict
    (integralClosure Rₘ Yₘ).toSubring fun y ↦ by
      have h : IsIntegral R (algebraMap Y Yₘ y) := y.2.map (IsScalarTower.toAlgHom R Y Yₘ)
      exact h.tower_top

end WeilConjectures.Etale


