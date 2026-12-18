-- Prove2me | Definitions.hex_35.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointsTransportedFramesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointsTransportedFramesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:53:27.634521+00:00
-- url     : https://prove2.me/theorems/35c525a0-c431-5135-859b-747bcdeb464a
-- title:
--   Exists Torsion Points Transported Frames Statement
-- statement:
--   Definitions and structural lemmas for Exists Torsion Points Transported Frames Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionPointsTransportedFramesStatement.lean

import Mathlib
import Definitions.hex_43.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointsTransportedFrames
import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ba.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPull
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
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep.BaseTerms


