-- Prove2me | Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:46:12.009779+00:00
-- url     : https://prove2.me/theorems/7224b3da-4903-4dd4-abfe-88a9f1a08951
-- title:
--   Root Measure Transport Double Coset
-- statement:
--   Definitions and structural lemmas for Root Measure Transport Double Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RootMeasureTransportDoubleCoset.lean

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ENNReal
namespace GlobalTheory.Amp.RootMove
variable {k r : ℕ}
def lr (a b : MatKR k r) : Mt k r → Mt k r := fun x => fun i j => (a * Matrix.of x * b) i j
end GlobalTheory.Amp.RootMove


