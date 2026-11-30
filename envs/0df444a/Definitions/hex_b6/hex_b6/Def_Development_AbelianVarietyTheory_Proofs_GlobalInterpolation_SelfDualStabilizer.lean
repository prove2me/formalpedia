-- Prove2me | Definitions.hex_b6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualStabilizer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:18:33.230923+00:00
-- url     : https://prove2.me/theorems/b6b6a64d-e6fe-56b3-817c-9f0ff6ad2291
-- title:
--   Self Dual Stabilizer
-- statement:
--   Definitions and structural lemmas for Self Dual Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualStabilizer.lean

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerCompletions
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Proof.SelfDualStabilizer
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
section Clauses
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Clauses
end GlobalTheory.Proof.SelfDualStabilizer


