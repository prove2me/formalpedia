-- Prove2me | Definitions.hex_72.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlock
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlock
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:24:26.262156+00:00
-- url     : https://prove2.me/theorems/7283e7c1-0770-5419-a304-a1051fba3925
-- title:
--   Fischer Pairing Adjoint Upper Block
-- statement:
--   Definitions and structural lemmas for Fischer Pairing Adjoint Upper Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointUpperBlock.lean

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
namespace GlobalTheory.CharPair.ActSFirstBlock
open GlobalTheory.DefLift.BilFischer
end GlobalTheory.CharPair.ActSFirstBlock
end


