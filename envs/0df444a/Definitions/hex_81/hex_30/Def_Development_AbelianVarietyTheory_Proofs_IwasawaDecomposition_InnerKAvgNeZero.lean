-- Prove2me | Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerKAvgNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerKAvgNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T14:59:23.464726+00:00
-- url     : https://prove2.me/theorems/8130ad5c-18d5-5aa1-92c5-90cf886bc557
-- title:
--   Inner KAvg Ne Zero
-- statement:
--   Definitions and structural lemmas for Inner KAvg Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerKAvgNeZero.lean

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
namespace GlobalTheory.TypeSum.KCoef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
variable [CompleteSpace H]
end GlobalTheory.TypeSum.KCoef
namespace GlobalTheory.TypeSum
end GlobalTheory.TypeSum


