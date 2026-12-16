-- Prove2me | Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceSubgroupIndicatorWeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceSubgroupIndicatorWeightStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:30:34.318478+00:00
-- url     : https://prove2.me/theorems/52bc0f2a-f4ac-58a3-a839-09e775eac1f3
-- title:
--   Congruence Subgroup Indicator Weight Statement
-- statement:
--   Definitions and structural lemmas for Congruence Subgroup Indicator Weight Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruenceSubgroupIndicatorWeightStatement.lean

import Mathlib
import Definitions.hex_1a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceSubgroupIndicatorWeight
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical


