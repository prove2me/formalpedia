-- Prove2me | Definitions.hex_2c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentModelActionIsActionAndFaithful
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentModelActionIsActionAndFaithful
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:54.552239+00:00
-- url     : https://prove2.me/theorems/2cddbd7a-d52f-5024-8576-9cba28d7ab8b
-- title:
--   Unipotent Model Action Is Action And Faithful
-- statement:
--   Definitions and structural lemmas for Unipotent Model Action Is Action And Faithful, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentModelActionIsActionAndFaithful.lean

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
namespace GlobalTheory.SnMass.VolN
end GlobalTheory.SnMass.VolN


