-- Prove2me | Definitions.hex_d6.hex_a2.Def_WeilConjectures_Etale_RfShriekStalk
-- name    : WeilConjectures_Etale_RfShriekStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:44:57.205062+00:00
-- url     : https://prove2.me/theorems/d6a225f8-99ab-5dfe-8177-f0f54457371b
-- title:
--   Cohomology along an isomorphism of schemes
-- statement:
--   For an isomorphism $e:Z\to X$ (universe $0$) and an abelian sheaf $H$, `HIsoSchemeEquiv e H q` is the isomorphism $H^q(X,H)\cong H^q(Z,e^{*}H)$ given by restriction.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_d3.Def_WeilConjectures_Etale_ProperBaseChangeInj
import Definitions.hex_a9.hex_9c.Def_WeilConjectures_Etale_ProperBaseChangeOSh
import Definitions.hex_7a.hex_9a.Def_WeilConjectures_Etale_RfShriekField
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomology along an isomorphism of schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale WeilConjectures.Etale.HenselPair
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
open WeilConjectures.Etale.P1BaseChange

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open WeilConjectures.TraceFormula.Additivity

/-- Cohomology transported along an isomorphism of schemes. -/
def HIsoSchemeEquiv {X Z : Scheme.{0}} (e : Z ⟶ X) [IsIso e] (H : SmallEtaleAbelianSheaf X)
    (q : ℕ) : SmallEtaleCohomology X H q ≃+ SmallEtaleCohomology Z ((smallEtalePullback e).obj H) q :=
  (P1Proper.ElemFib.extTopEquiv H q).symm.trans
    ((AddEquiv.ofBijective (GabberAffine.res e H q) (bijective_res_of_isIso e H q)).trans
      (P1Proper.ElemFib.extTopEquiv _ q))

end WeilConjectures.Etale.RfShriek


