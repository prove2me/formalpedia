-- Prove2me | Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KAverageSmoothFunctional
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_KAverageSmoothFunctional
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:31:38.249374+00:00
-- url     : https://prove2.me/theorems/4621a96e-2107-5bcf-8900-47ad356dbb34
-- title:
--   KAverage Smooth Functional
-- statement:
--   Definitions and structural lemmas for KAverage Smooth Functional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KAverageSmoothFunctional.lean

import Mathlib
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace Topology
namespace GlobalTheory.IrredAverage
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}
end GlobalTheory.IrredAverage
end


