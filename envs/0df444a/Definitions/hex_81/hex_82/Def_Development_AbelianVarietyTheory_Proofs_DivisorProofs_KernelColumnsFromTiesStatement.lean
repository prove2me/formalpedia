-- Prove2me | Definitions.hex_81.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelColumnsFromTiesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelColumnsFromTiesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T13:43:40.672994+00:00
-- url     : https://prove2.me/theorems/818235c2-ea0b-5032-bc73-863697220b6e
-- title:
--   Kernel Columns From Ties Statement
-- statement:
--   Definitions and structural lemmas for Kernel Columns From Ties Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelColumnsFromTiesStatement.lean

import Mathlib
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelColumnsFromTies
import Definitions.hex_c9.hex_85.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_ShiftOfColTie
import Definitions.hex_36.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_FaceOf3
import Definitions.hex_ad.hex_f4.Def_Formalism_LocalToGlobal_Divisibility_ColPins
import Definitions.hex_8c.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows GlobalTheory.ColRows


