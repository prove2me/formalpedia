-- Prove2me | Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePiPointsAtInfinitePlacesCMTypeImageStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePiPointsAtInfinitePlacesCMTypeImageStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:51:19.658861+00:00
-- url     : https://prove2.me/theorems/2befbb85-e2dd-5ce4-90f9-5a5fb3355824
-- title:
--   Measure Pi Points At Infinite Places CMType Image Statement
-- statement:
--   Definitions and structural lemmas for Measure Pi Points At Infinite Places CMType Image Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePiPointsAtInfinitePlacesCMTypeImageStatement.lean

import Mathlib
import Definitions.hex_f9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePiPointsAtInfinitePlacesCMTypeImage
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar


