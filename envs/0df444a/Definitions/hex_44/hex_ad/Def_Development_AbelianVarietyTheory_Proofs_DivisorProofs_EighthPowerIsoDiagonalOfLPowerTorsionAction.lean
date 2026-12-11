-- Prove2me | Definitions.hex_44.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerIsoDiagonalOfLPowerTorsionAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerIsoDiagonalOfLPowerTorsionAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:40:27.35619+00:00
-- url     : https://prove2.me/theorems/44ad1aab-4267-5adc-8784-201b5c71921f
-- title:
--   Eighth Power Iso Diagonal Of LPower Torsion Action
-- statement:
--   Definitions and structural lemmas for Eighth Power Iso Diagonal Of LPower Torsion Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerIsoDiagonalOfLPowerTorsionAction.lean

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
namespace GlobalTheory.PowerDiagonal
section General
variable {C : Type*} [Category C] [CartesianMonoidalCategory C]
end General
end GlobalTheory.PowerDiagonal


