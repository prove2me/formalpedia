-- Prove2me | Definitions.hex_2d.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SmoothVectorsTranslateUnitary
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SmoothVectorsTranslateUnitary
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:01:29.80573+00:00
-- url     : https://prove2.me/theorems/2dd92659-93c2-592f-b2a9-037073eed80d
-- title:
--   Smooth Vectors Translate Unitary
-- statement:
--   Definitions and structural lemmas for Smooth Vectors Translate Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/SmoothVectorsTranslateUnitary.lean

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
open scoped InnerProductSpace ENNReal ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Sm
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mat k r → (H →L[ℂ] H)}
end Sm
namespace BData
variable (X : BData)
def LowSmooth : Prop := X.w ∈ smoothVecs (k := X.k) (r := X.r) X.σ
def SmoothCyc : Prop :=
  ∀ x ∈ smoothVecs (k := X.k) (r := X.r) X.σ, ∀ Ws : List (List (Mat X.k X.r)),
    (∀ w ∈ Ws, ∀ Y ∈ w, InLieHpk X.k X.r Y) → ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ) (c : Fin N → ℂ) (g : Fin N → Mat X.k X.r), (∀ i, g i ∈ X.G) ∧
      (Ws.map fun w => ‖dsigW (k := X.k) (r := X.r) X.σ w (x - ∑ i, c i • X.σ (g i) X.w)‖).sum < δ
variable {X}
end BData
end Formalism.MainNotions.LeviCoordinates
end


