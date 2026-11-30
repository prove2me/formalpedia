-- Prove2me | Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
-- name    : Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T00:30:54.304135+00:00
-- url     : https://prove2.me/theorems/16f1a89b-c90e-48fb-a012-5bf6f50abd4b
-- title:
--   In Chi Split
-- statement:
--   Definitions and structural lemmas for In Chi Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/InChiSplit.lean

import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
import Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
end Formalism.RepresentationBoundsCohomology.JT


