-- Prove2me | Definitions.hex_89.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawCharacterConductorAtRamifiedPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawCharacterConductorAtRamifiedPlaceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:07:42.750026+00:00
-- url     : https://prove2.me/theorems/89c9e26d-c19d-581f-b89a-912077b0154e
-- title:
--   Seesaw Character Conductor At Ramified Place Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Character Conductor At Ramified Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawCharacterConductorAtRamifiedPlaceStatement.lean

import Mathlib
import Definitions.hex_6a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawCharacterConductorAtRamifiedPlace
import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


