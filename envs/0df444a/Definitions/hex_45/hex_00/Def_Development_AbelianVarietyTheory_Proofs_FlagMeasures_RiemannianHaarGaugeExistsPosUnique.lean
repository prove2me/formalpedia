-- Prove2me | Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T01:38:10.406267+00:00
-- url     : https://prove2.me/theorems/45005ee0-3975-555a-87fd-69223109fee1
-- title:
--   Riemannian Haar Gauge Exists Pos Unique
-- statement:
--   Definitions and structural lemmas for Riemannian Haar Gauge Exists Pos Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RiemannianHaarGaugeExistsPosUnique.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.GaugeConst
end GlobalTheory.GaugeConst


