-- Prove2me | Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:16:07.901054+00:00
-- url     : https://prove2.me/theorems/9b044f0d-7158-4334-b5b2-72180dd442d6
-- title:
--   Ordered At Ranks Of Position Element
-- statement:
--   Definitions and structural lemmas for Ordered At Ranks Of Position Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OrderedAtRanksOfPositionElement.lean

import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Pos
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (σ : CayleySignature.Mat k r → (H →L[ℂ] H))
  (hmul : ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∀ y ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), σ (x * y) = (σ x).comp (σ y))
  (hone : σ 1 = 1)
end Pos
def PositionElement : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (c c' : Fin r → ℂ), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z →
    (∀ a, c a ≠ 0) → Formalism.QuantumDeterminants.inWb k r z' → 0 < Formalism.QuantumDeterminants.Tz k r z' → (∀ a, c' a ≠ 0) →
  ∀ g g' : CayleySignature.Mat k r, IsFrameW k r z g → IsFrameW k r z' g' →
  ∃ a ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∃ ai ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), a * ai = 1 ∧
    (∀ m ∈ Formalism.QuantumDeterminants.Nset k r, ai * m * a ∈ Formalism.QuantumDeterminants.Nset k r ∧ psiGen k r z' c' m = psiGen k r z c (ai * m * a)) ∧
    (∀ h ∈ Formalism.QuantumDeterminants.UWset k r z', ai * h * a ∈ Formalism.QuantumDeterminants.UWset k r z) ∧
    ∃ g'', IsFrameW k r z' g'' ∧ ∀ h0 : Matrix (Fin k) (Fin k) ℂ,
      ai * (g'' * blockW k r h0 * g''⁻¹) * a = g * blockW k r h0 * g⁻¹
end Formalism.MainNotions.LeviCoordinates
end


