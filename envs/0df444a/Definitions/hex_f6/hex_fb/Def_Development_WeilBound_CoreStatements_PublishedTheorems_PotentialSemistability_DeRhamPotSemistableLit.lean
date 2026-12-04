-- Prove2me | Definitions.hex_f6.hex_fb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PotentialSemistability_DeRhamPotSemistableLit
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_PotentialSemistability_DeRhamPotSemistableLit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:06:21.999521+00:00
-- url     : https://prove2.me/theorems/f6fbb2b8-0e7f-5328-92ba-45881fb504fa
-- title:
--   De Rham Pot Semistable Lit
-- statement:
--   Definitions and structural lemmas for De Rham Pot Semistable Lit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PotentialSemistability/DeRhamPotSemistableLit.lean

import Definitions.hex_95.hex_e9.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_PotentiallySemistableDeRham_SemistableDeRhamStatement_Second
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
def DeRhamPotSemistableLit : Prop := DeRhamPotentiallySemistable.DeRhamPotSemistable2


