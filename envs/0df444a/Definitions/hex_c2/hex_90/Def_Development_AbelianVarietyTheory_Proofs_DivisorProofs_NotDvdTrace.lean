-- Prove2me | Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdTrace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdTrace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:48:17.385702+00:00
-- url     : https://prove2.me/theorems/c2906bc7-a8b7-4a84-ae31-00833aa2de1d
-- title:
--   Not Dvd Trace
-- statement:
--   Definitions and structural lemmas for Not Dvd Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotDvdTrace.lean

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLossDegreeBounds
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G NumberField GlobalTheory.IndefiniteRowSideFullHecke.LevelLossDegreeBounds
namespace GlobalTheory.LevelCoprime
open Formalism.FrobeniusOrbits
section Host
variable {R : Ranks} (H : Host R)
end Host
end GlobalTheory.LevelCoprime


