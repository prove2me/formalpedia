-- Prove2me | Definitions.hex_ad.hex_3e.Def_WeilConjectures_Etale_IsUnramifiedAtOfIntegralClosureLocalizationDefs
-- name    : WeilConjectures_Etale_IsUnramifiedAtOfIntegralClosureLocalizationDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:32.969156+00:00
-- url     : https://prove2.me/theorems/ad3ed1ca-937a-5167-8b68-495275c62fed
-- title:
--   The map between integral closures induced by a compatible square
-- statement:
--   For $R\to D$, $R\to O$, $D\to P$, $O\to P$ forming compatible scalar towers, `integralClosureLocalizationMap R D O P` is the ring map from the integral closure of $R$ in $D$ to the integral closure of $O$ in $P$ induced by $D\to P$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map between integral closures induced by a compatible square -/

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- The ring map from the integral closure of `R` in `D` to that of `O` in `P` induced by `D → P`. -/
noncomputable def integralClosureLocalizationMap (R D O P : Type*) [CommRing R] [CommRing D]
    [CommRing O] [CommRing P] [Algebra R D] [Algebra R O] [Algebra D P] [Algebra O P] [Algebra R P]
    [IsScalarTower R D P] [IsScalarTower R O P] :
    integralClosure R D →+* integralClosure O P :=
  ((algebraMap D P).comp (integralClosure R D).val.toRingHom).codRestrict
    (integralClosure O P) fun b => by
      have h : IsIntegral R (algebraMap D P b) := b.2.map (IsScalarTower.toAlgHom R D P)
      exact h.tower_top

end WeilConjectures.Etale


