-- Prove2me | Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerOfNormEq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerOfNormEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:21:18.266936+00:00
-- url     : https://prove2.me/theorems/12f56199-2153-4cd0-9cea-3efb4fd40c33
-- title:
--   Inner Of Norm Eq
-- statement:
--   Definitions and structural lemmas for Inner Of Norm Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerOfNormEq.lean

import Mathlib
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped InnerProductSpace Topology
namespace GlobalTheory.ClosableSchur
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.ClosableSchur


