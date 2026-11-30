-- Prove2me | Definitions.hex_bc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLeOfMemSq
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLeOfMemSq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:06:06.462879+00:00
-- url     : https://prove2.me/theorems/bc99c91f-98a6-5c34-a2ec-7f3a6e9f9d2f
-- title:
--   Norm Le Of Mem Sq
-- statement:
--   Definitions and structural lemmas for Norm Le Of Mem Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLeOfMemSq.lean

import Mathlib
import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_24.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemPrimeOf
import Theorems.hex_fa.hex_24.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_mem_primeOf
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_natCast_mem_primeOf
import Theorems.hex_d2.hex_f8.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_primeOf_isMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace GlobalTheory.EmbSepUnram
open GlobalTheory.Proof.IdempotentLatticeSequence (primeOf mem_primeOf primeOf_isMaximal natCast_mem_primeOf norm_int_le)
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.EmbSepUnram


