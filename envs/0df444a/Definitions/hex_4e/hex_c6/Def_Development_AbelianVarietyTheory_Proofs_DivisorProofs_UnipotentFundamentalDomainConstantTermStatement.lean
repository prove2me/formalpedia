-- Prove2me | Definitions.hex_4e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainConstantTermStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainConstantTermStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:41:44.967453+00:00
-- url     : https://prove2.me/theorems/4ec6bdc6-1a48-574f-bfe6-09423e8cc4c4
-- title:
--   Unipotent Fundamental Domain Constant Term Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Fundamental Domain Constant Term Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentFundamentalDomainConstantTermStatement.lean

import Mathlib
import Definitions.hex_c6.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainConstantTerm
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCocompactInArithmetic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


