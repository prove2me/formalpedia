-- Prove2me | Definitions.hex_16.hex_4d.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffinePointHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKRelativeAffinePointHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:30:57.950753+00:00
-- url     : https://prove2.me/theorems/164d0fe2-2aff-5486-aa10-982dda7188df
-- title:
--   The top level of a relative point model
-- statement:
--   `relativeAffineTopPoint`: the compatible system $R^0p_!\Lambda_\nu\cong\Lambda_\nu$ for a proper model of the identity.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The top level of a relative point model -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

/-- The top level system for a proper model of the identity. -/
def relativeAffineTopPoint (ℓ : ℕ) [Fact ℓ.Prime] {S P : Scheme.{0}}
    (j : S ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (h : j ≫ p = 𝟙 _) :
    CurveTr.Dsh ℓ S ⋙ RfShriek.higher j p 0 ≅ CurveTr.Dsh ℓ S := by
  have : IsClosedImmersion (j ≫ p) := h.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 S))
  letI : IsClosedImmersion j := IsClosedImmersion.of_comp j p
  let u : RfShriek.higher j p 0 ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft _ (higherDirectImageZeroIso p) ≪≫
    Functor.isoWhiskerRight (ShriekFin.clopenIso j) _ ≪≫
    smallEtalePushforwardComp j p ≪≫
    eqToIso (congrArg (fun f ↦ smallEtalePushforward f) h) ≪≫ smallEtalePushforwardId _
  exact Functor.isoWhiskerLeft _ u ≪≫ Functor.rightUnitor _

end WeilConjectures.PoincareDuality.TraceFK


