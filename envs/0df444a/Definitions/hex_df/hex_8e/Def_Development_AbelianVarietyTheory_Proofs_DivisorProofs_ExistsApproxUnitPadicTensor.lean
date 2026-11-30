-- Prove2me | Definitions.hex_df.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxUnitPadicTensor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxUnitPadicTensor
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:29:56.03102+00:00
-- url     : https://prove2.me/theorems/df8e8e75-5bac-4b76-a61a-1a016e05f874
-- title:
--   Exists Approx Unit Padic Tensor
-- statement:
--   Definitions and structural lemmas for Exists Approx Unit Padic Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxUnitPadicTensor.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
namespace GlobalTheory.PadicTensorApprox
variable {E : Type} [CommRing E] [Algebra ℚ E] {ℓ : ℕ} [Fact ℓ.Prime]
end GlobalTheory.PadicTensorApprox


