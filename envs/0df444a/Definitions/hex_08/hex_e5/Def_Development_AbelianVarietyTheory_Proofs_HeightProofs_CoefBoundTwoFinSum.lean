-- Prove2me | Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoefBoundTwoFinSum
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_CoefBoundTwoFinSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:30:16.926721+00:00
-- url     : https://prove2.me/theorems/08e51a31-bd97-5631-9b42-bba1c4e80b1c
-- title:
--   Coef Bound Two Fin Sum
-- statement:
--   Definitions and structural lemmas for Coef Bound Two Fin Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CoefBoundTwoFinSum.lean

import Mathlib
import Definitions.hex_a3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IterateOnePlusCasOfEq
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundTwo
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRankOneIsAvg
import Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInnerApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.TypeSum
open GlobalTheory.LowTypeDetermined
section SobSum
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
end SobSum
end GlobalTheory.TypeSum
end


