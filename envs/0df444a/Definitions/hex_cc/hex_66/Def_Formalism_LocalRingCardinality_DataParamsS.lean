-- Prove2me | Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
-- name    : Formalism_LocalRingCardinality_DataParamsS
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:34:00.159767+00:00
-- url     : https://prove2.me/theorems/cc66abbf-6c18-4056-b927-a6eea5437f13
-- title:
--   Data Params S
-- statement:
--   Definitions and structural lemmas for Data Params S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsS.lean

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.SizeData₂
def hsSq {D : Formalism.BasicNotions.D7} (_L : Formalism.BasicNotions.SizeData₂ D) (u u' : D.what₂.Word) : ℝ := Formalism.MainNotions.S.hsSqD D u u'
def hsDiag {D : Formalism.BasicNotions.D7} (_L : Formalism.BasicNotions.SizeData₂ D) (u : D.what₂.Word) : ℝ := Formalism.MainNotions.S.hsDiagD D u
end Formalism.BasicNotions.SizeData₂
end


