-- Prove2me | Definitions.hex_e0.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRadicalSpanProdRelativeRegularParametersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRadicalSpanProdRelativeRegularParametersStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:52:14.245517+00:00
-- url     : https://prove2.me/theorems/e0408b84-db01-53be-b419-d38277b3adef
-- title:
--   Is Radical Span Prod Relative Regular Parameters Statement
-- statement:
--   Definitions and structural lemmas for Is Radical Span Prod Relative Regular Parameters Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRadicalSpanProdRelativeRegularParametersStatement.lean

import Mathlib
import Definitions.hex_f6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRadicalSpanProdRelativeRegularParameters
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj


