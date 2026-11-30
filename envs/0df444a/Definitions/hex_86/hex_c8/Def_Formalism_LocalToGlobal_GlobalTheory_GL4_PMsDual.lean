-- Prove2me | Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:55:02.124466+00:00
-- url     : https://prove2.me/theorems/86c8a451-e21e-5a20-aa74-c303ea57a452
-- title:
--   PMs Dual
-- statement:
--   Definitions and structural lemmas for PMs Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsDual.lean

import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
section DualIndex
variable {E : Type} [Field E] [NumberField E] [StarRing E]
abbrev qModule (S : HSpace E) : Module ℚ S.V := Module.compHom S.V (algebraMap ℚ E)
end DualIndex
section DualIdxRecord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end DualIdxRecord
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


