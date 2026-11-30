-- Prove2me | Definitions.hex_33.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSigmaLiftW
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSigmaLiftW
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:39:38.731426+00:00
-- url     : https://prove2.me/theorems/3320ff78-6bb9-5a5b-976c-73a3fdeadf3a
-- title:
--   Eq Sigma Lift W
-- statement:
--   Definitions and structural lemmas for Eq Sigma Lift W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqSigmaLiftW.lean

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_93.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingLiesOverOrComplexConjLiesOverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
noncomputable section
open scoped TensorProduct
namespace GlobalTheory.MaxIdealTensorPadic
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
end GlobalTheory.MaxIdealTensorPadic


