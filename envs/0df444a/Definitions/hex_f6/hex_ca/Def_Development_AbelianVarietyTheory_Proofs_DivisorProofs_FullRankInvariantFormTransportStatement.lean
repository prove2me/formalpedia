-- Prove2me | Definitions.hex_f6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankInvariantFormTransportStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankInvariantFormTransportStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:52.501544+00:00
-- url     : https://prove2.me/theorems/f6caec61-1dea-5a97-9b93-34516411bc48
-- title:
--   Full Rank Invariant Form Transport Statement
-- statement:
--   Definitions and structural lemmas for Full Rank Invariant Form Transport Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankInvariantFormTransportStatement.lean

import Mathlib
import Definitions.hex_40.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankInvariantFormTransport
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


