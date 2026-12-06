-- Prove2me | Definitions.hex_12.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInvariantFunctionalDetPowerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInvariantFunctionalDetPowerStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:51:23.92123+00:00
-- url     : https://prove2.me/theorems/12e8be5b-5dc0-5a76-96b0-ca6846dc2598
-- title:
--   Quasi Invariant Functional Det Power Statement
-- statement:
--   Definitions and structural lemmas for Quasi Invariant Functional Det Power Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiInvariantFunctionalDetPowerStatement.lean

import Mathlib
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInvariantFunctionalDetPower
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL


