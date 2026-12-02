-- Prove2me | Definitions.hex_f3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictHenselisationPrimeEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictHenselisationPrimeEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T10:45:26.983797+00:00
-- url     : https://prove2.me/theorems/f325500f-efa2-59d2-87e4-d7e48a2d997c
-- title:
--   Strict Henselisation Prime Eq
-- statement:
--   Definitions and structural lemmas for Strict Henselisation Prime Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrictHenselisationPrimeEq.lean

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_3a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadTorsorToEtaleAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open scoped TensorProduct
namespace GlobalTheory.KeyOriginCut
end GlobalTheory.KeyOriginCut


