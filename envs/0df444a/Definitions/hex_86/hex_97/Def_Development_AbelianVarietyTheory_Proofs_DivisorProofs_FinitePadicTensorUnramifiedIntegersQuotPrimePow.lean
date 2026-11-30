-- Prove2me | Definitions.hex_86.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicTensorUnramifiedIntegersQuotPrimePow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicTensorUnramifiedIntegersQuotPrimePow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:45:02.000355+00:00
-- url     : https://prove2.me/theorems/8697c794-bc92-56c4-88b9-f90e6b1c7646
-- title:
--   Finite Padic Tensor Unramified Integers Quot Prime Pow
-- statement:
--   Definitions and structural lemmas for Finite Padic Tensor Unramified Integers Quot Prime Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePadicTensorUnramifiedIntegersQuotPrimePow.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.TenFin
end GlobalTheory.TenFin


