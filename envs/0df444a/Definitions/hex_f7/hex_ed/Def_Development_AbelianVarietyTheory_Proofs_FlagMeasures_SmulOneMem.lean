-- Prove2me | Definitions.hex_f7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulOneMem
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulOneMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T22:12:51.499886+00:00
-- url     : https://prove2.me/theorems/f7ed9e8c-3e05-5e5d-a2c2-ea9d2299266a
-- title:
--   Smul One Mem
-- statement:
--   Definitions and structural lemmas for Smul One Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmulOneMem.lean

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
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
namespace GlobalTheory.CentralChar
variable {n : ℕ}
end GlobalTheory.CentralChar


