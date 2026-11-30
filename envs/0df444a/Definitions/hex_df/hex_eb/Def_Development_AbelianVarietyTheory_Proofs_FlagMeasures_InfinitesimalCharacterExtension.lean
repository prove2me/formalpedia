-- Prove2me | Definitions.hex_df.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfinitesimalCharacterExtension
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfinitesimalCharacterExtension
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T01:55:45.762663+00:00
-- url     : https://prove2.me/theorems/dfebdd5c-0418-5a5c-952f-2a6a8ec67c82
-- title:
--   Infinitesimal Character Extension
-- statement:
--   Definitions and structural lemmas for Infinitesimal Character Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfinitesimalCharacterExtension.lean

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtensionStatement
import Definitions.hex_f0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShiftStatement
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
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
namespace GlobalTheory.InfCharExt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.InfCharExt


