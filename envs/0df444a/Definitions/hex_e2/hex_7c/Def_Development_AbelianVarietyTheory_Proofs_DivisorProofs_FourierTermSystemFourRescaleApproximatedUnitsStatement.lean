-- Prove2me | Definitions.hex_e2.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemFourRescaleApproximatedUnitsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemFourRescaleApproximatedUnitsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:47:47.535887+00:00
-- url     : https://prove2.me/theorems/e27c3ece-21df-5384-91f4-56ae660bbf96
-- title:
--   Fourier Term System Four Rescale Approximated Units Statement
-- statement:
--   Definitions and structural lemmas for Fourier Term System Four Rescale Approximated Units Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierTermSystemFourRescaleApproximatedUnitsStatement.lean

import Mathlib
import Definitions.hex_47.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemFourRescaleApproximatedUnits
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


