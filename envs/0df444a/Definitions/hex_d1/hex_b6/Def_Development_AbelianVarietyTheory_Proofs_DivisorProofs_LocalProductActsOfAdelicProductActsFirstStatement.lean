-- Prove2me | Definitions.hex_d1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalProductActsOfAdelicProductActsFirstStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalProductActsOfAdelicProductActsFirstStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:48:09.418859+00:00
-- url     : https://prove2.me/theorems/d1b69b1e-b154-56e2-a24c-fc3155603a40
-- title:
--   Local Product Acts Of Adelic Product Acts First Statement
-- statement:
--   Definitions and structural lemmas for Local Product Acts Of Adelic Product Acts First Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalProductActsOfAdelicProductActsFirstStatement.lean

import Mathlib
import Definitions.hex_df.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalProductActsOfAdelicProductActsFirst
import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertVacLag GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


