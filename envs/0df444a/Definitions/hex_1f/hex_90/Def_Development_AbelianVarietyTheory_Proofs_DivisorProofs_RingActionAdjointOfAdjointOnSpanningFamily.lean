-- Prove2me | Definitions.hex_1f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionAdjointOfAdjointOnSpanningFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionAdjointOfAdjointOnSpanningFamily
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:49.555532+00:00
-- url     : https://prove2.me/theorems/1f90a66a-c3be-5f27-81bf-f9412ffa0c15
-- title:
--   Ring Action Adjoint Of Adjoint On Spanning Family
-- statement:
--   Definitions and structural lemmas for Ring Action Adjoint Of Adjoint On Spanning Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingActionAdjointOfAdjointOnSpanningFamily.lean

import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.AdjSpan
open GlobalTheory.CechPic
end GlobalTheory.AdjSpan


