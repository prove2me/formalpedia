-- Prove2me | Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmDataMaximalRealSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmDataMaximalRealSubfield
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:16:17.197534+00:00
-- url     : https://prove2.me/theorems/e84b8f5c-a680-5930-8042-a978d23375ca
-- title:
--   Cm Data Maximal Real Subfield
-- statement:
--   Definitions and structural lemmas for Cm Data Maximal Real Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmDataMaximalRealSubfield.lean

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_4f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPositiveAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.StdDefinite
open GlobalTheory.AutInhab
end GlobalTheory.StdDefinite


