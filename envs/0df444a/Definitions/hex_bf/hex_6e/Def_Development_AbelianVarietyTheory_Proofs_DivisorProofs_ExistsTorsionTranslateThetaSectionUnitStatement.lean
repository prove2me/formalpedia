-- Prove2me | Definitions.hex_bf.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTranslateThetaSectionUnitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTranslateThetaSectionUnitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:12:57.069169+00:00
-- url     : https://prove2.me/theorems/bf6e9245-888f-55c5-8174-e2ff223c600f
-- title:
--   Exists Torsion Translate Theta Section Unit Statement
-- statement:
--   Definitions and structural lemmas for Exists Torsion Translate Theta Section Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionTranslateThetaSectionUnitStatement.lean

import Mathlib
import Definitions.hex_8c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTranslateThetaSectionUnit
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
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


