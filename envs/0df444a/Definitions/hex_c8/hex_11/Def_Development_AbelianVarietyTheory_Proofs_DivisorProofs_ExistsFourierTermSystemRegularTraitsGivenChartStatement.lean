-- Prove2me | Definitions.hex_c8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFourierTermSystemRegularTraitsGivenChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFourierTermSystemRegularTraitsGivenChartStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T04:16:47.210805+00:00
-- url     : https://prove2.me/theorems/c8117694-e30d-582a-9d05-83a9fe3a2661
-- title:
--   Exists Fourier Term System Regular Traits Given Chart Statement
-- statement:
--   Definitions and structural lemmas for Exists Fourier Term System Regular Traits Given Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFourierTermSystemRegularTraitsGivenChartStatement.lean

import Mathlib
import Definitions.hex_7a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFourierTermSystemRegularTraitsGivenChart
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


