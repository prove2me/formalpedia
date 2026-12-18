-- Prove2me | Definitions.hex_ad.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFourierTermSystemTraitsChartThetaModelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFourierTermSystemTraitsChartThetaModelStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T04:09:37.690932+00:00
-- url     : https://prove2.me/theorems/ad1a5713-5b6e-58ab-bc94-95737fe793e0
-- title:
--   Exists Fourier Term System Traits Chart Theta Model Statement
-- statement:
--   Definitions and structural lemmas for Exists Fourier Term System Traits Chart Theta Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFourierTermSystemTraitsChartThetaModelStatement.lean

import Mathlib
import Definitions.hex_1e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFourierTermSystemTraitsChartThetaModel
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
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


