-- Prove2me | Definitions.hex_71.hex_11.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelAmbTransfer
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelAmbTransfer
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:15:26.41643+00:00
-- url     : https://prove2.me/theorems/71111a92-9c84-50be-a616-e11c0ac6564c
-- title:
--   Level Amb Transfer
-- statement:
--   Definitions and structural lemmas for Level Amb Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelAmbTransfer.lean

import Mathlib
import Definitions.hex_2d.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_AllPartsTransferHolds
import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.TransferLatticeStatement Formalism.HN Formalism.L2.GlobalTheoryTheory.DivPassage
end Formalism.IndefR.LatticeTransfer


