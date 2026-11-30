-- Prove2me | Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:20:49.859072+00:00
-- url     : https://prove2.me/theorems/f159eef1-2768-5422-ba94-d055bee14d0b
-- title:
--   Filtration Adjoint Stable
-- statement:
--   Definitions and structural lemmas for Filtration Adjoint Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean

import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
section
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end
def SimpleRaisingKillsExtremalProjector : Prop :=
  ∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n : ℕ)
    (E : GLOps n K V), IsGLRep E → ∀ mu : Fin n → ℤ,
      (∀ a b : Fin n, a < b → 1 ≤ mu a - mu b + ((b : ℤ) - (a : ℤ))) →
      ∀ ord, NormalOrder n ord → ∀ T : ℕ, Module.finrank K V ≤ T →
        ∀ x ∈ weightSp E mu, ∀ a b : Fin n, a.val + 1 = b.val → E a b (pp E mu ord T x) = 0
end Formalism.MainNotions.G.GLWeightTheory


