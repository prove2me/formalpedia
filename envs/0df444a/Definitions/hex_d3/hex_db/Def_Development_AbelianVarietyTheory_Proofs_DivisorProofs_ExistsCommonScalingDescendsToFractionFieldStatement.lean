-- Prove2me | Definitions.hex_d3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonScalingDescendsToFractionFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonScalingDescendsToFractionFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:27:19.710042+00:00
-- url     : https://prove2.me/theorems/d3dbeda7-85af-5b79-b7d5-ec10233ffc3e
-- title:
--   Exists Common Scaling Descends To Fraction Field Statement
-- statement:
--   Definitions and structural lemmas for Exists Common Scaling Descends To Fraction Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonScalingDescendsToFractionFieldStatement.lean

import Mathlib
import Definitions.hex_58.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonScalingDescendsToFractionField
import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


