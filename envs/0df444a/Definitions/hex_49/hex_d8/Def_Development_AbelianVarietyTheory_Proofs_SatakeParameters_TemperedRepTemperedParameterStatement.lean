-- Prove2me | Definitions.hex_49.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameterStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameterStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T07:05:47.035034+00:00
-- url     : https://prove2.me/theorems/49d82a83-9363-56a0-8eb4-a06804746b88
-- title:
--   Tempered Rep Tempered Parameter Statement
-- statement:
--   Definitions and structural lemmas for Tempered Rep Tempered Parameter Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TemperedRepTemperedParameterStatement.lean

import Mathlib
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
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


