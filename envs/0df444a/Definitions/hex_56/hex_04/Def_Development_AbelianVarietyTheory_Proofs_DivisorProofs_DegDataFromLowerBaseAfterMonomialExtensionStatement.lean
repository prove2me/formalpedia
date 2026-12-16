-- Prove2me | Definitions.hex_56.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataFromLowerBaseAfterMonomialExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataFromLowerBaseAfterMonomialExtensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:31:30.839623+00:00
-- url     : https://prove2.me/theorems/56045a97-ae87-56fb-8691-f1abfa9e6d65
-- title:
--   Deg Data From Lower Base After Monomial Extension Statement
-- statement:
--   Definitions and structural lemmas for Deg Data From Lower Base After Monomial Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegDataFromLowerBaseAfterMonomialExtensionStatement.lean

import Mathlib
import Definitions.hex_43.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegDataFromLowerBaseAfterMonomialExtension
import Mathlib
import Definitions.hex_69.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRel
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


