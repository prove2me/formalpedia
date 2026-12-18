-- Prove2me | Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedPieceFrameOfFlag
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedPieceFrameOfFlag
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:09:50.385377+00:00
-- url     : https://prove2.me/theorems/565d5fd7-f72e-57e3-bd19-45985c324471
-- title:
--   Graded Piece Frame Of Flag
-- statement:
--   Definitions and structural lemmas for Graded Piece Frame Of Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedPieceFrameOfFlag.lean

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniREqUni
import Definitions.hex_35.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokernelSubbundleIsVB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
set_option autoImplicit false
namespace GlobalTheory.FlagCell
end GlobalTheory.FlagCell


