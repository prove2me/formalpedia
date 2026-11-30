-- Prove2me | Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatAltBis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatAltBis
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:45:54.221449+00:00
-- url     : https://prove2.me/theorems/43e826fa-467d-53f2-a167-fecabe4fbd5b
-- title:
--   Theta Metric Chern Flat Alt Bis
-- statement:
--   Definitions and structural lemmas for Theta Metric Chern Flat Alt Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMetricChernFlatAltBis.lean

import Mathlib
import Definitions.hex_ac.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricIsMetricChernFlat
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff


