-- Prove2me | Definitions.hex_2b.hex_58.Def_Formalism_PeriodIntegrals_QmRowExp
-- name    : Formalism_PeriodIntegrals_QmRowExp
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T19:42:51.483012+00:00
-- url     : https://prove2.me/theorems/2b58f219-d0f8-4e18-8ec0-c02512e03c41
-- title:
--   Qm Row Exp
-- statement:
--   Definitions and structural lemmas for Qm Row Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/QmRowExp.lean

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
def QmRowExp : Prop := ExpFirstRow ∧ ExpLastRow
end PI


