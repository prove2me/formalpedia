-- Prove2me | Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyNeOriginStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyNeOriginStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:46:34.412227+00:00
-- url     : https://prove2.me/theorems/8ccc0f87-dddb-5e2f-9874-a50ff472cc64
-- title:
--   Exists Apply Ne Origin Statement
-- statement:
--   Definitions and structural lemmas for Exists Apply Ne Origin Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApplyNeOriginStatement.lean

import Mathlib
import Definitions.hex_68.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyNeOrigin
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory


