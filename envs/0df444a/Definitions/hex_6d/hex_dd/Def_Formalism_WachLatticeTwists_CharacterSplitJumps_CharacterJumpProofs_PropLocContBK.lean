-- Prove2me | Definitions.hex_6d.hex_dd.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocContBK
-- name    : Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocContBK
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T18:13:44.40721+00:00
-- url     : https://prove2.me/theorems/6ddd7749-c351-469f-892b-774bb3a34b0c
-- title:
--   Prop Loc Cont BK
-- statement:
--   Definitions and structural lemmas for Prop Loc Cont BK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/PropLocContBK.lean

import Definitions.hex_a1.hex_76.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_StatPropLocContBK
import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism.NG (KO annih)
open ReciprocityTheory.Gal
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.JT
open Formalism.RepresentationBoundsCohomology.LOC
end Formalism.RepresentationBoundsCohomology.JT


