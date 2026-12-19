-- Prove2me | Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenLiftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenLiftStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T12:43:46.991682+00:00
-- url     : https://prove2.me/theorems/e7d56355-1ea9-5686-a80c-0b737c0d2567
-- title:
--   Adapted Models Eigen Lift Statement
-- statement:
--   Definitions and structural lemmas for Adapted Models Eigen Lift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedModelsEigenLiftStatement.lean

import Mathlib
import Definitions.hex_6d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenLift
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


