-- Prove2me | Definitions.hex_ea.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryLocalPeriodsThetaModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryLocalPeriodsThetaModel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:36:04.401599+00:00
-- url     : https://prove2.me/theorems/ea50ebe3-fa09-5ef7-919a-1a74bbe697ff
-- title:
--   Exists Unitary Local Periods Theta Model
-- statement:
--   Definitions and structural lemmas for Exists Unitary Local Periods Theta Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryLocalPeriodsThetaModel.lean

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_08.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SharpOverIff
import Definitions.hex_6e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletionUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical


