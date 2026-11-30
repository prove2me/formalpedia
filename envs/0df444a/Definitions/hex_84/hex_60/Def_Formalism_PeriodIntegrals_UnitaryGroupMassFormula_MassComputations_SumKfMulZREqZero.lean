-- Prove2me | Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:40:21.341853+00:00
-- url     : https://prove2.me/theorems/8460063f-f21c-52ae-9b08-81302aab4ce3
-- title:
--   Sum Kf Mul ZREq Zero
-- statement:
--   Definitions and structural lemmas for Sum Kf Mul ZREq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SumKfMulZREqZero.lean

import Definitions.hex_c9.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MapSubOneMulVec
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
namespace MassDataMassesW.NRatW
def RatN {E : Type} [Field E] {n r : ℕ} (e K : Fin r → Fin n → E) (M : Matrix (Fin n) (Fin n) E) : Prop :=
  (∀ a : Fin r, (M - 1) *ᵥ e a ∈ Submodule.span E (e '' {b | b < a})) ∧
  ∀ y : Fin n → E, (∀ a, ∑ j, K a j * y j = 0) → (M - 1) *ᵥ y ∈ Submodule.span E (Set.range e)
section Spec
variable {D : D7} (X : HidaSetting D)
def Kf {r : ℕ} (x : Fin r → Fin X.B.I.n → X.B.I.E) : Fin r → Fin X.B.I.n → X.B.I.E :=
  fun a j => ∑ i, star (x a i) * X.B.I.J i j
end Spec
end MassDataMassesW.NRatW


