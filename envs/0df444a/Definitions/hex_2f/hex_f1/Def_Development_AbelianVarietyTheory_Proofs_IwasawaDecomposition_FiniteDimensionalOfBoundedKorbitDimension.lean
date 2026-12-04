-- Prove2me | Definitions.hex_2f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalOfBoundedKorbitDimension
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalOfBoundedKorbitDimension
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:16:49.436611+00:00
-- url     : https://prove2.me/theorems/2ff19a7c-b7f5-5cf3-9c93-23e5dcbb3fb2
-- title:
--   Finite Dimensional Of Bounded Korbit Dimension
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Of Bounded Korbit Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalOfBoundedKorbitDimension.lean

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_50.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevEmbeddingDiscreteSeriesHilbertSchmidtStatement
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
namespace GlobalTheory.TypeSum.admitted
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
variable [CompleteSpace H]
end GlobalTheory.TypeSum.admitted
namespace GlobalTheory.TypeSum
end GlobalTheory.TypeSum


