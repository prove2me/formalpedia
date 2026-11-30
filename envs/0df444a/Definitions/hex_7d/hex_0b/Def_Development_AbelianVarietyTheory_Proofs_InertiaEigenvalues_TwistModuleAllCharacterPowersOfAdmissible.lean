-- Prove2me | Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistModuleAllCharacterPowersOfAdmissible
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistModuleAllCharacterPowersOfAdmissible
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:21:48.496238+00:00
-- url     : https://prove2.me/theorems/7d0bc3ce-cab7-4b95-a41d-c3896f5b2f81
-- title:
--   Twist Module All Character Powers Of Admissible
-- statement:
--   Definitions and structural lemmas for Twist Module All Character Powers Of Admissible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistModuleAllCharacterPowersOfAdmissible.lean

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
namespace GlobalTheory.ExportFromInputs
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open GlobalTheory.TwistInputsTest GlobalTheory.TwAll
end GlobalTheory.ExportFromInputs
end


