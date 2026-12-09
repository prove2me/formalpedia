-- Prove2me | Definitions.hex_8a.hex_98.Def_Formalism_LocalToGlobal_Divisibility_ArithClauseRec
-- name    : Formalism_LocalToGlobal_Divisibility_ArithClauseRec
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T18:58:20.799887+00:00
-- url     : https://prove2.me/theorems/8a988dde-79aa-5e59-a23b-21d024357dc2
-- title:
--   Arith Clause Rec
-- statement:
--   Definitions and structural lemmas for Arith Clause Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ArithClauseRec.lean

import Mathlib
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open NumberField IsDedekindDomain
def c0F (Ch Cc CYL Ct : ℝ) : ℝ := max 28 (max (2 * (1 + |Cc|) + 1) (max 1 (Ch * (3 + 2 * CYL + (max Ct 5 + 3)))))
def ceF (C Ce cD C0 : ℝ) : ℝ := max C0 (C + 2 + C + (Ce + cD) + 1)
def x0F (eps Ct Cc CH ce : ℝ) : ℝ :=
  max (max 16 ((48 * (max Ct 5 + 3) / eps + 6 / eps + 2) ^ (6 / eps)))
    (max (3 + |Cc|) (max (max 9 (272 + 2 * ce))
      (max (⌈(9 * (max Ct 5 + 3) + 1 + 1) / eps⌉₊.factorial : ℝ) (⌈(max CH 0 + 1) / eps⌉₊.factorial : ℝ))))
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
end Formalism.L2.DIV.Arith4S
end


