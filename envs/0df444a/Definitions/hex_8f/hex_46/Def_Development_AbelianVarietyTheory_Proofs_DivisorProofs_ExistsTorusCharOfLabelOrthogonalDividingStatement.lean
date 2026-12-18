-- Prove2me | Definitions.hex_8f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusCharOfLabelOrthogonalDividingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusCharOfLabelOrthogonalDividingStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T02:56:24.609347+00:00
-- url     : https://prove2.me/theorems/8f464207-24e6-5d92-a54d-b81c6facc7a9
-- title:
--   Exists Torus Char Of Label Orthogonal Dividing Statement
-- statement:
--   Definitions and structural lemmas for Exists Torus Char Of Label Orthogonal Dividing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusCharOfLabelOrthogonalDividingStatement.lean

import Mathlib
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusCharOfLabelOrthogonalDividing
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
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
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep


