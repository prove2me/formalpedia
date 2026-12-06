-- Prove2me | Definitions.hex_f8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPairingSpaceResultOfSchrodingerCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPairingSpaceResultOfSchrodingerCoordinates
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:58.348786+00:00
-- url     : https://prove2.me/theorems/f8738350-90a2-51b0-82f4-26f281652ea2
-- title:
--   Real Pairing Space Result Of Schrodinger Coordinates
-- statement:
--   Definitions and structural lemmas for Real Pairing Space Result Of Schrodinger Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealPairingSpaceResultOfSchrodingerCoordinates.lean

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_37.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPairingCoordinatesSchrodingerFolland
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ArchUniq GlobalTheory.RealWeil MeasureTheory
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace GlobalTheory.ArchUniq.SchrTransport
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
end GlobalTheory.ArchUniq.SchrTransport


