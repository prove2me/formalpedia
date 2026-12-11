-- Prove2me | Definitions.hex_43.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyExpLogCoverBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyExpLogCoverBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T06:16:27.759824+00:00
-- url     : https://prove2.me/theorems/43703669-abff-5738-8a95-ded522c7f5be
-- title:
--   Family Exp Log Cover Bound
-- statement:
--   Definitions and structural lemmas for Family Exp Log Cover Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyExpLogCoverBound.lean

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsStableFlag
import Definitions.hex_33.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFiniteFlat
import Definitions.hex_1b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaEquivariantFrobenius
import Definitions.hex_16.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalModuleActionLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open GlobalTheory.TanPtMod
namespace GlobalTheory.UPel.HT.ES.WTors
end GlobalTheory.UPel.HT.ES.WTors


