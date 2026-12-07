-- Prove2me | Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionComm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionComm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:49:52.470486+00:00
-- url     : https://prove2.me/theorems/14e62d45-b2d4-54ba-b6a0-b6a7d9a159dd
-- title:
--   Polynomial Inclusion Fock Action Comm
-- statement:
--   Definitions and structural lemmas for Polynomial Inclusion Fock Action Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
noncomputable section
namespace GlobalTheory.FockInclAct
variable {P Q R S : ℕ} (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1))
end GlobalTheory.FockInclAct


