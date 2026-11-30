-- Prove2me | Definitions.hex_57.hex_6c.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_HZeroInvariantsKilled
-- name    : Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_HZeroInvariantsKilled
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:21.186404+00:00
-- url     : https://prove2.me/theorems/576c1b1e-ea9b-509f-9880-4cf34098358a
-- title:
--   HZero Invariants Killed
-- statement:
--   Definitions and structural lemmas for HZero Invariants Killed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/HZeroInvariantsKilled.lean

import Definitions.hex_59.hex_c6.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_WachTwistTheoremFromTorsionBound
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
import Definitions.hex_62.hex_94.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_HZeroSplitAllPlaces
import Definitions.hex_56.hex_9a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocBK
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


