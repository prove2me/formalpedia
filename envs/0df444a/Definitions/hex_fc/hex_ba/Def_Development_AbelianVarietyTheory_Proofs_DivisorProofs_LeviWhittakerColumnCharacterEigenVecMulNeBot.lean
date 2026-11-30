-- Prove2me | Definitions.hex_fc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBot
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:22:12.469049+00:00
-- url     : https://prove2.me/theorems/fcba2218-3793-4b8c-9d76-9e965cc853e6
-- title:
--   Levi Whittaker Column Character Eigen Vec Mul Ne Bot
-- statement:
--   Definitions and structural lemmas for Levi Whittaker Column Character Eigen Vec Mul Ne Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviWhittakerColumnCharacterEigenVecMulNeBot.lean

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FinGL.LeviWh
open GlobalTheory.FinGL Formalism.L2.DIV Module
section Mat
variable {F : Type} [Field F] {r : ℕ} {k : Fin r} {H U : Matrix (Fin r) (Fin r) F}
end Mat
variable {F : Type} [Field F] {r : ℕ}
end GlobalTheory.FinGL.LeviWh


