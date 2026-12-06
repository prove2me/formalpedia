-- Prove2me | Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantInducedIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantInducedIso
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:01:21.520988+00:00
-- url     : https://prove2.me/theorems/ece5564b-0a1b-5edd-844c-a161d09f3092
-- title:
--   Full Rank Coinvariant Induced Iso
-- statement:
--   Definitions and structural lemmas for Full Rank Coinvariant Induced Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankCoinvariantInducedIso.lean

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_b8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankZetaStatement
import Definitions.hex_71.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjectiveStatement
import Definitions.hex_35.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip
open scoped Topology Matrix
namespace GlobalTheory.FullRankCoinv
end GlobalTheory.FullRankCoinv


