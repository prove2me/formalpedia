-- Prove2me | Definitions.hex_fd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactConjCharpolyBoundedDenominatorsAwayP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactConjCharpolyBoundedDenominatorsAwayP
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:08:20.72128+00:00
-- url     : https://prove2.me/theorems/fde4d4a9-0b99-574f-8598-f813cf5d41d5
-- title:
--   Compact Conj Charpoly Bounded Denominators Away P
-- statement:
--   Definitions and structural lemmas for Compact Conj Charpoly Bounded Denominators Away P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactConjCharpolyBoundedDenominatorsAwayP.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_db.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyTensorLeftMulConjOneTmulStatement
import Definitions.hex_39.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPosDenominatorOfIsCompactFiniteAdeleStatement
import Definitions.hex_f7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowMulEqIntOfIntegralFiniteAdeleAwayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.AwayPDen
end GlobalTheory.AwayPDen


