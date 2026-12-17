-- Prove2me | Definitions.hex_cc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFibreIsoSharpTorsionGivesFactorIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFibreIsoSharpTorsionGivesFactorIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:56:01.298479+00:00
-- url     : https://prove2.me/theorems/ccb7afe8-47f7-5d1c-8ddc-8d642c0eeef9
-- title:
--   Eighth Power Fibre Iso Sharp Torsion Gives Factor Iso Statement
-- statement:
--   Definitions and structural lemmas for Eighth Power Fibre Iso Sharp Torsion Gives Factor Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerFibreIsoSharpTorsionGivesFactorIsoStatement.lean

import Mathlib
import Definitions.hex_b1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFibreIsoSharpTorsionGivesFactorIso
import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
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


