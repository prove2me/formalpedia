-- Prove2me | Definitions.hex_73.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolydiscIntegrality_NormPPosLtOne
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolydiscIntegrality_NormPPosLtOne
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T08:23:22.29078+00:00
-- url     : https://prove2.me/theorems/7396e35c-904e-4c16-896f-c565f1e12d21
-- title:
--   Norm PPos Lt One
-- statement:
--   Definitions and structural lemmas for Norm PPos Lt One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PolydiscIntegrality/NormPPosLtOne.lean

import Mathlib
import Definitions.hex_dd.hex_69.Def_Formalism_PeriodIntegrals_PolydiscInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.PolydiscIntegrality₂
def Hyp (p : ℕ) [Fact p.Prime] (n : ℕ) (a : (Fin n →₀ ℕ) → ℂ_[p]) : Prop :=
  ∀ z : Fin n → ℂ_[p], (∀ i, ‖z i‖ < 1) →
      Summable (fun α : Fin n →₀ ℕ => a α * ∏ i, z i ^ α i) ∧
      ‖∑' α : Fin n →₀ ℕ, a α * ∏ i, z i ^ α i‖ ≤ 1
def KeyBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (a : (Fin n →₀ ℕ) → ℂ_[p]), Hyp p n a →
    ∀ c : ℂ_[p], ‖c‖ < 1 → ∀ β : Fin n →₀ ℕ, ‖a β‖ * ‖c‖ ^ (∑ i, β i) ≤ 1
end PI.PolydiscIntegrality₂


