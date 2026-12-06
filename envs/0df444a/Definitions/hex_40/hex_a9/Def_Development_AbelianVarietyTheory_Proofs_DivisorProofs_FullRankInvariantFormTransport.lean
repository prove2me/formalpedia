-- Prove2me | Definitions.hex_40.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankInvariantFormTransport
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankInvariantFormTransport
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T23:06:53.47206+00:00
-- url     : https://prove2.me/theorems/40a9490a-5222-516c-adf7-4c8ee074be58
-- title:
--   Full Rank Invariant Form Transport
-- statement:
--   Definitions and structural lemmas for Full Rank Invariant Form Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankInvariantFormTransport.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_b8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankZetaStatement
import Definitions.hex_f6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenUnitMinorSetStatement
import Definitions.hex_d1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGroupOfUnitMinorStableStatement
import Definitions.hex_41.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMinorStableIntegralGroupStatement
import Definitions.hex_7a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorTranslateStatement
import Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenCoverFiniteTranslatesSupportStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbitStatement
import Definitions.hex_94.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOrbitalIntegralStableStatement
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
open GlobalTheory.SplitFlip


