-- Prove2me | Definitions.hex_9a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAInductionThetaLiftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAInductionThetaLiftStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:44:05.509589+00:00
-- url     : https://prove2.me/theorems/9a902ee2-a92d-5a1c-bc22-f415b58df0b5
-- title:
--   Config AInduction Theta Lift Statement
-- statement:
--   Definitions and structural lemmas for Config AInduction Theta Lift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAInductionThetaLiftStatement.lean

import Mathlib
import Definitions.hex_43.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAInductionThetaLift
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)


