-- Prove2me | Definitions.hex_b8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotPDivGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotPDivGroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:16:37.287102+00:00
-- url     : https://prove2.me/theorems/b88c591f-04cc-56ff-92b3-91befca5c533
-- title:
--   Exists Quot PDiv Group
-- statement:
--   Definitions and structural lemmas for Exists Quot PDiv Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotPDivGroup.lean

import Mathlib
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_af.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHopfQuotientTorsionIdealStatement
import Definitions.hex_9a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFibreDimQuotientPDivGroupLevelStatement
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRankAtStalkOfConstFibreDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
namespace GlobalTheory.HTPair
end GlobalTheory.HTPair


