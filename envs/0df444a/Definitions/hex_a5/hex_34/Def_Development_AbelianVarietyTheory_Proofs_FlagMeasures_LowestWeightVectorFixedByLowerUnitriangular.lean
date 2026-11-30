-- Prove2me | Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestWeightVectorFixedByLowerUnitriangular
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestWeightVectorFixedByLowerUnitriangular
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T05:00:16.080944+00:00
-- url     : https://prove2.me/theorems/a5344929-78ff-4760-9b85-492d64038ae0
-- title:
--   Lowest Weight Vector Fixed By Lower Unitriangular
-- statement:
--   Definitions and structural lemmas for Lowest Weight Vector Fixed By Lower Unitriangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestWeightVectorFixedByLowerUnitriangular.lean

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.Dec.LowFix
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
def Nil (ε : Fin n → Bool) (N : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j, i ≤ j → N i j = 0) ∧ N * Jm ε = Jm ε * N
end GlobalTheory.Dec.LowFix


