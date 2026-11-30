-- Prove2me | Definitions.hex_3a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardParitySignLengthOfEq
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardParitySignLengthOfEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:52:23.154049+00:00
-- url     : https://prove2.me/theorems/3a2ed47d-98c6-54db-b813-1ef482725df9
-- title:
--   Card Parity Sign Length Of Eq
-- statement:
--   Definitions and structural lemmas for Card Parity Sign Length Of Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardParitySignLengthOfEq.lean

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_43.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntSmulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
namespace GlobalTheory.NearerNeighbour
end GlobalTheory.NearerNeighbour


