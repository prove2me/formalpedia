-- Prove2me | Definitions.hex_8e.hex_f9.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy3
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:02.653131+00:00
-- url     : https://prove2.me/theorems/8ef9a71b-228b-5a03-94df-4de580a21d78
-- title:
--   Smoothness of the integral closure over a perfect field
-- statement:
--   The integral closure of $L_p[X]$ in `BC L C Lp` is smooth over $L_p$ (`smooth_integralClosure_bc`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b9.hex_3c.Def_WeilConjectures_TraceFormula_FinitenessRadGenPerfHeavy
import Definitions.hex_c1.hex_49.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Smoothness of the integral closure over a perfect field -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C]

section Perfect

variable [IsDomain C] [Algebra.Smooth L C] (Lp : Type) [Field Lp] [Algebra L Lp]
  [IsPurelyInseparable L Lp]

end Perfect

section PerfectN

variable [IsDomain C] [Algebra.Smooth L C] (g : L[X]) (hgu : IsUnit (algebraMap L[X] C g))
  (hgi : ∀ c : C, ∃ n : ℕ, IsIntegral L[X] (algebraMap L[X] C g ^ n * c))
  (Lp : Type) [Field Lp] [Algebra L Lp] [IsPurelyInseparable L Lp] [PerfectField Lp]

include hgu hgi in

theorem smooth_integralClosure_bc : Algebra.Smooth Lp (integralClosure Lp[X] (BC L C Lp)) := by
  have := isDomain_bc L C Lp
  have := isIntegrallyClosed_bc L C Lp
  have := finiteType_bc L C Lp
  exact smooth_integralClosure_of_domain Lp (BC L C Lp) (gE L Lp g)
    (algebraMap_gE_ne_zero L C Lp g hgu) (exists_isIntegral_bc L C Lp g hgi)

end PerfectN

section Compare

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

end Compare

section Main

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

end Main

end WeilConjectures.TraceFormula.Finiteness


