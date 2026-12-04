-- Prove2me | Definitions.hex_00.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedAbsDetMulIntegralCompMulVecFinitePlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedAbsDetMulIntegralCompMulVecFinitePlaceStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:25:14.920178+00:00
-- url     : https://prove2.me/theorems/0085f0cb-8f48-523a-a733-9a5c45786812
-- title:
--   Normalized Abs Det Mul Integral Comp Mul Vec Finite Place Statement
-- statement:
--   Definitions and structural lemmas for Normalized Abs Det Mul Integral Comp Mul Vec Finite Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedAbsDetMulIntegralCompMulVecFinitePlaceStatement.lean

import Mathlib
import Definitions.hex_e7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedAbsDetMulIntegralCompMulVecFinitePlace
import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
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


