-- Prove2me | Definitions.hex_9d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFibreDimQuotientPDivGroupLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFibreDimQuotientPDivGroupLevel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T13:01:46.317831+00:00
-- url     : https://prove2.me/theorems/9dbcb412-16f3-5971-a950-4fbeae218ea2
-- title:
--   Torsion Fibre Dim Quotient PDiv Group Level
-- statement:
--   Definitions and structural lemmas for Torsion Fibre Dim Quotient PDiv Group Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFibreDimQuotientPDivGroupLevel.lean

import Mathlib
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_b5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearMapFibreRankSplitCompSurjectiveStatement
import Definitions.hex_f6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulPowFibreRankEqPDivGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
namespace GlobalTheory.TorsDim
end GlobalTheory.TorsDim


