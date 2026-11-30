-- Prove2me | Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:41:12.484046+00:00
-- url     : https://prove2.me/theorems/a50591ec-3c35-5f88-a04c-d6804c3bb47f
-- title:
--   Is Compact Pseudo Unitary Off Diag Norm Sublevel
-- statement:
--   Definitions and structural lemmas for Is Compact Pseudo Unitary Off Diag Norm Sublevel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactPseudoUnitaryOffDiagNormSublevel.lean

import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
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
namespace GlobalTheory.UJOffDiag
open Formalism.REAL
def sgn (e : Bool) : ℝ := if e then 1 else -1
def ind (e : Bool) : ℝ := if e then 1 else 0
end GlobalTheory.UJOffDiag
namespace GlobalTheory.UJOffDiag
open Formalism.REAL
end GlobalTheory.UJOffDiag
namespace GlobalTheory
open Formalism.REAL
end GlobalTheory


