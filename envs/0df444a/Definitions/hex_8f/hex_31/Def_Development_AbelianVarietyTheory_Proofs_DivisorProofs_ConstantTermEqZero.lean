-- Prove2me | Definitions.hex_8f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermEqZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T23:02:01.916292+00:00
-- url     : https://prove2.me/theorems/8f314cf1-2ed1-5e24-9d27-c822c621551d
-- title:
--   Constant Term Eq Zero
-- statement:
--   Definitions and structural lemmas for Constant Term Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermEqZero.lean

import Mathlib
import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
namespace GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CuspRep


