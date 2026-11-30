-- Prove2me | Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:57:44.264403+00:00
-- url     : https://prove2.me/theorems/2ffcd8a1-134d-59c7-9306-42e73dd9f707
-- title:
--   Is HCParam Of Setup
-- statement:
--   Definitions and structural lemmas for Is HCParam Of Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHCParamOfSetup.lean

import Mathlib
import Definitions.hex_e6.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsPeriodMapDet
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.Mom.LowVec
variable {k r : ℕ}
abbrev flagSpan (k r : ℕ) (a : Fin (r + 1)) : Submodule ℂ (Fin (2 * r + k + 1) → ℂ) :=
  Submodule.span ℂ (Set.range fun b : {b : Fin r // b.val < a.val} => bvec (eI k r b.1))
end GlobalTheory.Mom.LowVec


