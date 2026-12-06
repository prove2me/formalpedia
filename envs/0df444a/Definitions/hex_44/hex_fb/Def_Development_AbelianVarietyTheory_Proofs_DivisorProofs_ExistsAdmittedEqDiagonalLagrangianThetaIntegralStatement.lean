-- Prove2me | Definitions.hex_44.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedEqDiagonalLagrangianThetaIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedEqDiagonalLagrangianThetaIntegralStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:24:25.470059+00:00
-- url     : https://prove2.me/theorems/44fb6668-5433-5923-beed-3f7b3273f5e3
-- title:
--   Exists Admitted Eq Diagonal Lagrangian Theta Integral Statement
-- statement:
--   Definitions and structural lemmas for Exists Admitted Eq Diagonal Lagrangian Theta Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdmittedEqDiagonalLagrangianThetaIntegralStatement.lean

import Mathlib
import Definitions.hex_a9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedEqDiagonalLagrangianThetaIntegral
import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF


