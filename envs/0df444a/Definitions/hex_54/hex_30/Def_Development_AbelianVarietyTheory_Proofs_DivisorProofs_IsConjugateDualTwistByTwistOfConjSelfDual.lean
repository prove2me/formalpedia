-- Prove2me | Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjugateDualTwistByTwistOfConjSelfDual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjugateDualTwistByTwistOfConjSelfDual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T08:35:42.936784+00:00
-- url     : https://prove2.me/theorems/5430f293-9c67-57c2-928f-0f41144b9bab
-- title:
--   Is Conjugate Dual Twist By Twist Of Conj Self Dual
-- statement:
--   Definitions and structural lemmas for Is Conjugate Dual Twist By Twist Of Conj Self Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConjugateDualTwistByTwistOfConjSelfDual.lean

import Mathlib
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory.CuspRep Formalism.L2.Host
namespace GlobalTheory.ConjDualTwist
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {m : ℕ}
end GlobalTheory.ConjDualTwist
end


