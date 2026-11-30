-- Prove2me | Definitions.hex_88.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentSumTemperedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentSumTemperedStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:55:29.729432+00:00
-- url     : https://prove2.me/theorems/889427c3-fe27-5d3b-9f5c-d5321c5d9f42
-- title:
--   Segment Sum Tempered Statement
-- statement:
--   Definitions and structural lemmas for Segment Sum Tempered Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SegmentSumTemperedStatement.lean

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentSumTempered
import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


