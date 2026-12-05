-- Prove2me | Definitions.hex_9c.hex_a6.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy1
-- name    : WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:43.622286+00:00
-- url     : https://prove2.me/theorems/9ca6b071-bf29-56ea-a19b-042e3abe9734
-- title:
--   The absolute integral closure of a domain is absolutely integrally closed
-- statement:
--   For a domain $B$, every monic polynomial of positive degree over the integral closure of $B$ in an algebraic closure of its fraction field has a root in it (`isAIC_absIntClosure`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Standard fact; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_9d.hex_1b.Thm_WeilConjectures_Etale_B7_isAIC_integralClosure
import Definitions.hex_2f.hex_ed.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKilling

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The absolute integral closure of a domain is absolutely integrally closed -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section AbsInt

variable (B : Type u) [CommRing B] [IsDomain B]

lemma isAIC_absIntClosure : IsAIC (absIntClosure B) := WeilConjectures.Etale.B7.isAIC_integralClosure B (OmegaB B)

end AbsInt

end WeilConjectures.Etale.B7


