-- Prove2me | Definitions.hex_d1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeTranslateLocallyNoetherianBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeTranslateLocallyNoetherianBaseStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:58:47.052717+00:00
-- url     : https://prove2.me/theorems/d102917f-0277-571e-93df-9cbb0c0e4199
-- title:
--   Exists Hecke Translate Locally Noetherian Base Statement
-- statement:
--   Definitions and structural lemmas for Exists Hecke Translate Locally Noetherian Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeTranslateLocallyNoetherianBaseStatement.lean

import Mathlib
import Definitions.hex_66.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeTranslateLocallyNoetherianBase
import Definitions.hex_e2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranslA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.UPel.HT.HeckeAd


