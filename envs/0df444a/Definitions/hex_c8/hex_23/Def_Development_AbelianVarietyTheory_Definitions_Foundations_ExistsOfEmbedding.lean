-- Prove2me | Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:38:59.721714+00:00
-- url     : https://prove2.me/theorems/c8233a14-d954-59b0-bfa8-aa47272b538c
-- title:
--   Exists Of Embedding
-- statement:
--   Definitions and structural lemmas for Exists Of Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsOfEmbedding.lean

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqExpOfRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Glue
open GlobalTheory.KZ GlobalTheory.K5 Polynomial
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}
variable {p : ℕ} [hp : Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl]
end GlobalTheory.Glue


