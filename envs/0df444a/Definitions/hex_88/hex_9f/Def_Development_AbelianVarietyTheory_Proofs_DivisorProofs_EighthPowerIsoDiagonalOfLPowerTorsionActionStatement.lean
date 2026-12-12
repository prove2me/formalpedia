-- Prove2me | Definitions.hex_88.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerIsoDiagonalOfLPowerTorsionActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerIsoDiagonalOfLPowerTorsionActionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:10:30.37851+00:00
-- url     : https://prove2.me/theorems/889f18e5-3375-516a-85ec-47bd103fbefb
-- title:
--   Eighth Power Iso Diagonal Of LPower Torsion Action Statement
-- statement:
--   Definitions and structural lemmas for Eighth Power Iso Diagonal Of LPower Torsion Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerIsoDiagonalOfLPowerTorsionActionStatement.lean

import Mathlib
import Definitions.hex_44.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerIsoDiagonalOfLPowerTorsionAction
import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory


