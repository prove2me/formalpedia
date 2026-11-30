-- Prove2me | Definitions.hex_cb.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinpolySeparableOfComplexNormalReading
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinpolySeparableOfComplexNormalReading
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:27:47.679449+00:00
-- url     : https://prove2.me/theorems/cb245a6d-46d8-534a-b9fa-c4c3d721352b
-- title:
--   Minpoly Separable Of Complex Normal Reading
-- statement:
--   Definitions and structural lemmas for Minpoly Separable Of Complex Normal Reading, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MinpolySeparableOfComplexNormalReading.lean

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw
open scoped TensorProduct
namespace GlobalTheory.NormalSeparable
section SlopeTestRemainingChoices
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end SlopeTestRemainingChoices
end GlobalTheory.NormalSeparable


