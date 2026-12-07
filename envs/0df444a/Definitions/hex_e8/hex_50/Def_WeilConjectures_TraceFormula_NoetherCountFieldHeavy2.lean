-- Prove2me | Definitions.hex_e8.hex_50.Def_WeilConjectures_TraceFormula_NoetherCountFieldHeavy2
-- name    : WeilConjectures_TraceFormula_NoetherCountFieldHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:29.559769+00:00
-- url     : https://prove2.me/theorems/e8500468-5507-55fd-85dd-79979b0cc1ba
-- title:
--   Points over a subfield inject into fixed points
-- statement:
--   The map from $E$-points to $\varphi$-fixed $K$-points is injective (`injective_pointsToFixed`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_TraceFormula_NoetherCountField`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Auxiliary material of this formalization (point counting), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_34.hex_9c.Def_WeilConjectures_TraceFormula_NoetherFixedDescent
import Theorems.hex_c6.hex_64.Thm_WeilConjectures_TraceFormula_Noether_spec_comp_injective
import Definitions.hex_03.hex_79.Def_WeilConjectures_TraceFormula_NoetherCountField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Points over a subfield inject into fixed points -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Noether

set_option backward.isDefEq.respectTransparency.types false

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  (φ : K →+* K) (j : E →+* K) (hjk : ∀ a : k, j (algebraMap k E a) = algebraMap k K a)
  (hj : ∀ a, φ (j a) = j a) {X : Scheme.{0}} (c : X ⟶ Spec (.of k))

lemma injective_pointsToFixed : Function.Injective (pointsToFixed φ j hjk hj c) :=
  fun _ _ h ↦ Subtype.ext (spec_comp_injective j (congrArg Subtype.val h))

end WeilConjectures.TraceFormula.Noether


