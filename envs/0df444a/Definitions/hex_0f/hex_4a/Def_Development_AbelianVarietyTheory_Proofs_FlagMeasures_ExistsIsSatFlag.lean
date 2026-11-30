-- Prove2me | Definitions.hex_0f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsSatFlag
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsSatFlag
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:32:39.502917+00:00
-- url     : https://prove2.me/theorems/0f4a84ec-b574-5ee6-9ace-6beb102c5ae7
-- title:
--   Exists Is Sat Flag
-- statement:
--   Definitions and structural lemmas for Exists Is Sat Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsSatFlag.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFlagIsotropicSelfDual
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
namespace GlobalTheory.FlagSat
end GlobalTheory.FlagSat


