-- Prove2me | Definitions.hex_f9.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNormOne
-- name    : Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNormOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T12:18:03.57669+00:00
-- url     : https://prove2.me/theorems/f922627e-3706-5eda-bf15-65df2ce8080c
-- title:
--   JNorm One
-- statement:
--   Definitions and structural lemmas for JNorm One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/JNormOne.lean

import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Polynomial
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
section Abstract
variable {E : Type} [Field E] [CharZero E] [StarRing E]
def cay (s : E) (t : ℕ) : E := (1 + t * s) / (1 - t * s)
end Abstract
open Formalism.BasicNotions Formalism.MainNotions NumberField
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J


