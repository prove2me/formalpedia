-- Prove2me | Definitions.hex_8a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnipStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnipStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:04:53.937661+00:00
-- url     : https://prove2.me/theorems/8abfec60-f806-5703-9343-69025726d4db
-- title:
--   Is Closed Unip Statement
-- statement:
--   Definitions and structural lemmas for Is Closed Unip Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedUnipStatement.lean

import Mathlib
import Definitions.hex_35.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnip
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom


