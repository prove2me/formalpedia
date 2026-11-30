-- Prove2me | Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:07:36.201971+00:00
-- url     : https://prove2.me/theorems/58884ef1-e5c0-428b-8e3c-84d2b6509bd5
-- title:
--   Idempotent Translate Measurable
-- statement:
--   Definitions and structural lemmas for Idempotent Translate Measurable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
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
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
section Grp
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin (2 * r + k + 1) → Bool}
  {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mat k r → (H →L[ℂ] H)}
end Grp
namespace BData
variable (X : BData)
def EFix : Prop :=
  ∀ y : X.H, ∫ x, X.e (Matrix.of x) * ⟪y, X.σ (Matrix.of x) X.w⟫_ℂ ∂X.μG = ⟪y, X.w⟫_ℂ
def E2 (g y : Mat X.k X.r) : ℂ := (fdegH X.μG X.σ X.w : ℂ) * star ⟪X.σ g X.w, X.σ y X.w⟫_ℂ
variable {X}
end BData
end Formalism.MainNotions.LeviCoordinates
end


