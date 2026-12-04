-- Prove2me | Definitions.hex_ea.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenLinTamagawaVolume
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenLinTamagawaVolume
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:51:30.424558+00:00
-- url     : https://prove2.me/theorems/ea330e38-a739-5cf7-ab31-7c721705007a
-- title:
--   Gen Lin Tamagawa Volume
-- statement:
--   Definitions and structural lemmas for Gen Lin Tamagawa Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenLinTamagawaVolume.lean

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_05.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidueStatement
import Definitions.hex_6d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeSiegelStepStatement
import Definitions.hex_d8.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeDedekindZetaRealValueAndLeZetaPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
end GlobalTheory.FlagMeas


