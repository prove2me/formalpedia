-- Prove2me | Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:58:03.343344+00:00
-- url     : https://prove2.me/theorems/59bd52a4-8619-4667-8d1a-d1c537ce85cc
-- title:
--   Exists Small Eq Zero
-- statement:
--   Definitions and structural lemmas for Exists Small Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSmallEqZero.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_20.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
namespace GlobalTheory.StrictDom
open Topology Filter
end GlobalTheory.StrictDom


