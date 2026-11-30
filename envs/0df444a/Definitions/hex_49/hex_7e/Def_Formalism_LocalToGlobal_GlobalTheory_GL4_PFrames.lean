-- Prove2me | Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T19:55:59.767133+00:00
-- url     : https://prove2.me/theorems/497e3e4f-3ffe-5995-9272-7547e663f7cb
-- title:
--   PFrames
-- statement:
--   Definitions and structural lemmas for PFrames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrames.lean

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
section Gen
variable {E : Type} [Field E] [NumberField E]
end Gen
open Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


