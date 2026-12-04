-- Prove2me | Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
-- name    : Formalism_LocalToGlobal_Columns_ColFormsInst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:52:59.140157+00:00
-- url     : https://prove2.me/theorems/10b2268a-2c76-5aea-8272-69cb9255c761
-- title:
--   Col Forms Inst
-- statement:
--   Definitions and structural lemmas for Col Forms Inst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColFormsInst.lean

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
section Gauss
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)
def gaussianPrimesSmall : Primes (gaussFields ι LL hE) where
  cond := 4
  g := ![29, 5]
  piG := ![gz ι LL hE 5 2, gz ι LL hE 2 1]
  Word := Unit
  T := fun _ => 14145788201
  piT := fun _ => gz ι LL hE 84101 84100
end Gauss
end Formalism.L2.Col


