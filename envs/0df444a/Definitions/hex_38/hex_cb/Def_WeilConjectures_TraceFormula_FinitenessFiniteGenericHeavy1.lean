-- Prove2me | Definitions.hex_38.hex_cb.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:57.716806+00:00
-- url     : https://prove2.me/theorems/38cbc755-0f55-5bd7-9ce9-3c18da3f22db
-- title:
--   Finite pushforward of constructible sheaves, any universe
-- statement:
--   Under `RadicialPushforwardHyp` and `GenericSepFactorHyp`, for $\pi:Y\to X$ finite with $X$ locally noetherian, $\pi_*$ preserves constructible torsion sheaves (`isConstructibleTorsion_pushforward_finite_univ`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_74.hex_6d.Thm_WeilConjectures_TraceFormula_Finiteness_genericPushforwardLcc
import Theorems.hex_d7.hex_cc.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite_of_generic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite pushforward of constructible sheaves, any universe -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem isConstructibleTorsion_pushforward_finite_univ (hrad : RadicialPushforwardHyp.{u})
    (hsep : GenericSepFactorHyp.{u}) {X Y : Scheme.{u}} [IsLocallyNoetherian X] (π : Y ⟶ X)
    [IsFinite π] {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion ((smallEtalePushforward π).obj G) :=
  WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite_of_generic (WeilConjectures.TraceFormula.Finiteness.genericPushforwardLcc hrad hsep) π hG

end WeilConjectures.TraceFormula.Finiteness


