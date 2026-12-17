-- Prove2me | Definitions.hex_b1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFibreIsoSharpTorsionGivesFactorIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFibreIsoSharpTorsionGivesFactorIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:25:32.132965+00:00
-- url     : https://prove2.me/theorems/b1917e82-7e9a-5687-b09a-7bbd8707a907
-- title:
--   Eighth Power Fibre Iso Sharp Torsion Gives Factor Iso
-- statement:
--   Definitions and structural lemmas for Eighth Power Fibre Iso Sharp Torsion Gives Factor Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerFibreIsoSharpTorsionGivesFactorIso.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ba.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFibreIsoEqCoordinatewisePowerStatement
import Definitions.hex_3a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsE8WeightedBundleIsoPullbackStatement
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
noncomputable section


