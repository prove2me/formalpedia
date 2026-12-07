-- Prove2me | Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleAbsPowerIntegrable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleAbsPowerIntegrable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:46:51.878585+00:00
-- url     : https://prove2.me/theorems/a9aae1aa-c73f-516f-b120-72ae6069a942
-- title:
--   Idele Abs Power Integrable
-- statement:
--   Definitions and structural lemmas for Idele Abs Power Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleAbsPowerIntegrable.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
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
namespace GlobalTheory.LocTateInt
end GlobalTheory.LocTateInt


