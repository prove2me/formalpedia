-- Prove2me | Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:40:06.728836+00:00
-- url     : https://prove2.me/theorems/74379a2d-496e-508c-b3f8-b6ddd7a35f8a
-- title:
--   Pseudo Unitary Off Diag Norm Sq Zero Iff Mem Max Compact
-- statement:
--   Definitions and structural lemmas for Pseudo Unitary Off Diag Norm Sq Zero Iff Mem Max Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
namespace GlobalTheory.OffDiagK
def sgn {n : ℕ} (ε : Fin n → Bool) (a : Fin n) : ℝ := if ε a then 1 else -1
def fi {n : ℕ} (ε : Fin n → Bool) (a : Fin n) : ℝ := if ε a then 0 else 1
end GlobalTheory.OffDiagK


