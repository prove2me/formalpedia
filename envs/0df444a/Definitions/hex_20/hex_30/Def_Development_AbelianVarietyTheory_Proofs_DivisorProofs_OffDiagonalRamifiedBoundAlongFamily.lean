-- Prove2me | Definitions.hex_20.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalRamifiedBoundAlongFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalRamifiedBoundAlongFamily
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:02.035372+00:00
-- url     : https://prove2.me/theorems/20307f19-5d30-5956-8904-d511a39ba133
-- title:
--   Off Diagonal Ramified Bound Along Family
-- statement:
--   Definitions and structural lemmas for Off Diagonal Ramified Bound Along Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OffDiagonalRamifiedBoundAlongFamily.lean

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_ae.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedTau1NeRamifiedTau2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
namespace GlobalTheory.RamifiedOffD
open Formalism.MainNotions.G GlobalTheory.HCEntries GlobalTheory.FockDegreeGap GlobalTheory.RamifiedLoss
variable {D : D7} {L : SizeData₂ D}
end GlobalTheory.RamifiedOffD
end


