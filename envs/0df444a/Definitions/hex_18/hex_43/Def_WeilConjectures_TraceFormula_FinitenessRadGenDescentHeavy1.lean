-- Prove2me | Definitions.hex_18.hex_43.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:03.921186+00:00
-- url     : https://prove2.me/theorems/18430750-53e8-5bd5-a9eb-4dc53bf6de69
-- title:
--   The boundary is étale over a perfect field
-- statement:
--   Over a purely inseparable perfect extension $L_p$, the quotient of the integral closure in `BC L C Lp` by the radical of $g$ is étale over $L_p$ (`etale_quotient_bc`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_78.hex_5d.Thm_WeilConjectures_TraceFormula_Finiteness_etale_quotient_radical_of_domain
import Definitions.hex_c1.hex_49.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The boundary is étale over a perfect field -/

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

include hgu in

theorem etale_quotient_bc : Algebra.Etale Lp (integralClosure Lp[X] (BC L C Lp) ⧸
    (Ideal.span {algebraMap Lp[X] (integralClosure Lp[X] (BC L C Lp)) (gE L Lp g)}).radical) := by
  have := isDomain_bc L C Lp
  have := finiteType_bc L C Lp
  have hg : gE L Lp g ≠ 0 := fun h ↦ algebraMap_gE_ne_zero L C Lp g hgu (by rw [h, map_zero])
  exact WeilConjectures.TraceFormula.Finiteness.etale_quotient_radical_of_domain Lp (BC L C Lp) (gE L Lp g) hg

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


