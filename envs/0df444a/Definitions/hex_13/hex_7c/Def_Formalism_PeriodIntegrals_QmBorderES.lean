-- Prove2me | Definitions.hex_13.hex_7c.Def_Formalism_PeriodIntegrals_QmBorderES
-- name    : Formalism_PeriodIntegrals_QmBorderES
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T19:47:22.770203+00:00
-- url     : https://prove2.me/theorems/137ca77c-67e4-448c-8fcc-cdbfeca88f15
-- title:
--   Qm Border ES
-- statement:
--   Definitions and structural lemmas for Qm Border ES, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/QmBorderES.lean

import Definitions.hex_62.hex_cd.Def_Formalism_PeriodIntegrals_QmDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI
def QmBorderES : Prop := BorderE ∧ BorderS
end PI


