-- Prove2me | Definitions.hex_be.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalForm
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalForm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:32:31.442167+00:00
-- url     : https://prove2.me/theorems/be8b8156-d158-5c29-a7d0-f17d5da9f3dc
-- title:
--   Row Lattice Term Adapted Normal Form
-- statement:
--   Definitions and structural lemmas for Row Lattice Term Adapted Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticeTermAdaptedNormalForm.lean

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
namespace GlobalTheory.TermRow
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
abbrev aaI (𝔡 : Ideal (𝓞 E)) (a : Fin r) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E :=
  (𝔡 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) ^ (-((r : ℤ) - a.val))
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end GlobalTheory.TermRow


