-- Prove2me | Definitions.hex_48.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreads
-- name    : Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreads
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T16:35:26.136362+00:00
-- url     : https://prove2.me/theorems/487070df-3540-5f28-9646-3df7a44fc033
-- title:
--   Et Spreads
-- statement:
--   Definitions and structural lemmas for Et Spreads, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/EtSpreads.lean

import Definitions.hex_44.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_DescendPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
namespace LateralTheory.E.SpreadPf
def EtSpreads : Prop := MorphismProperty.PreIndSpreads.{0} Et
end LateralTheory.E.SpreadPf


