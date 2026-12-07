-- Prove2me | Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:20:19.220457+00:00
-- url     : https://prove2.me/theorems/d474377b-5d67-5b93-a2e9-9ba5c0f797c5
-- title:
--   Weil Action Maps Schwartz
-- statement:
--   Definitions and structural lemmas for Weil Action Maps Schwartz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilActionMapsSchwartz.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_37.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompact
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ArchLocality
noncomputable section
namespace GlobalTheory.ArchLocalityX
end GlobalTheory.ArchLocalityX


