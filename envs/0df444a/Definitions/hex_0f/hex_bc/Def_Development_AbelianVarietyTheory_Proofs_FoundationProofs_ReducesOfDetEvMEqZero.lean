-- Prove2me | Definitions.hex_0f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesOfDetEvMEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesOfDetEvMEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:08:24.087224+00:00
-- url     : https://prove2.me/theorems/0fbcf5be-b37c-5747-8eac-3ab0f18ccf65
-- title:
--   Reduces Of Det Ev MEq Zero
-- statement:
--   Definitions and structural lemmas for Reduces Of Det Ev MEq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducesOfDetEvMEqZero.lean

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_b6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOneSimpleZeroFormAtPoint
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EtaSixProductDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
namespace GlobalTheory.OddFrame
end GlobalTheory.OddFrame


