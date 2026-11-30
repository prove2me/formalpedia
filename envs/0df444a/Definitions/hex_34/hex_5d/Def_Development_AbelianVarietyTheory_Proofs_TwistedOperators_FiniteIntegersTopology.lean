-- Prove2me | Definitions.hex_34.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteIntegersTopology
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteIntegersTopology
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:13:52.321184+00:00
-- url     : https://prove2.me/theorems/345df6a0-9336-583d-a642-c29bc0accb45
-- title:
--   Finite Integers Topology
-- statement:
--   Definitions and structural lemmas for Finite Integers Topology, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteIntegersTopology.lean

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
namespace GlobalTheory.ModuLR
end GlobalTheory.ModuLR


