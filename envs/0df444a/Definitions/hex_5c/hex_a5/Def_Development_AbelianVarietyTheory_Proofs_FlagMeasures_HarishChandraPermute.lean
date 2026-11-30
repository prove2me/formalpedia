-- Prove2me | Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermute
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermute
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:27:31.930872+00:00
-- url     : https://prove2.me/theorems/5ca5e183-8d75-5bd8-a5d5-137af0964ea9
-- title:
--   Harish Chandra Permute
-- statement:
--   Definitions and structural lemmas for Harish Chandra Permute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraPermute.lean

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_7c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntIrrPerm
import Definitions.hex_f0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShiftStatement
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
namespace GlobalTheory.DSSU.Chamber
variable {n : ℕ}
end GlobalTheory.DSSU.Chamber
end


