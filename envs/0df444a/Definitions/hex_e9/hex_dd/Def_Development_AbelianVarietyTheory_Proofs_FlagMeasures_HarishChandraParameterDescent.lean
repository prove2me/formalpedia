-- Prove2me | Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescent
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T02:16:01.524812+00:00
-- url     : https://prove2.me/theorems/e9dd2126-4b1c-5323-9096-f2bdd5fa3b02
-- title:
--   Harish Chandra Parameter Descent
-- statement:
--   Definitions and structural lemmas for Harish Chandra Parameter Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraParameterDescent.lean

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_3c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraCentralActionStatement
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendSpecialUnitaryRepStatement
import Definitions.hex_1a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfinitesimalCharacterExtensionStatement
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtensionPreservesPropertiesStatement
import Definitions.hex_1a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtensionStatement
import Definitions.hex_8a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.SUtoU
variable {n : ℕ}
end GlobalTheory.SUtoU
end


