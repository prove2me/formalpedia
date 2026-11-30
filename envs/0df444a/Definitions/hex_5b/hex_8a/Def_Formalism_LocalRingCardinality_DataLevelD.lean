-- Prove2me | Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
-- name    : Formalism_LocalRingCardinality_DataLevelD
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T13:34:55.708219+00:00
-- url     : https://prove2.me/theorems/5b8a8db7-87e2-53f1-949b-06eadf398e95
-- title:
--   Data Level D
-- statement:
--   Definitions and structural lemmas for Data Level D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataLevelD.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.BasicNotions
def LevelData (D : D7) :=
  letI := D.host.cmStar
  ∀ u, ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u)
end Formalism.BasicNotions


