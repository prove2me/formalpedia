-- Prove2me | Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DiscreteSeriesDegreeBound
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DiscreteSeriesDegreeBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:44:36.770719+00:00
-- url     : https://prove2.me/theorems/0fd073c0-71e5-54c0-b394-b9984e3503d0
-- title:
--   Discrete Series Degree Bound
-- statement:
--   Definitions and structural lemmas for Discrete Series Degree Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/DiscreteSeriesDegreeBound.lean

import Mathlib
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.QuantumDeterminants Formalism.MainNotions.OnePlaceEstimates
namespace GlobalTheory.Core.Deg
def DiscreteSeriesDegreeBound : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (μ : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (X : TensorDS n ε μ H σ) (h : ℝ),
    IsHCParam μ → IsDS ε μ σ → GapAtLeast ε μ h → Formalism.MainNotions.GapDS.thrX ε + 2 < h →
    1 ≤ Formalism.MainNotions.PlaceDegreeData.pOf ε → 1 ≤ Formalism.MainNotions.PlaceDegreeData.qOf ε →
    ∀ s ∈ X.Sm, ∀ (v : H) (vs : X.Hs s), v ≠ 0 → vs ≠ 0 →
      fdegOf (Formalism.REAL.muG ε) (X.σs s) vs / fdegOf (Formalism.REAL.muG ε) σ v =
        ∏ s' ∈ Finset.univ.erase s, (μ s + 1 - μ s') / (μ s - μ s')
end GlobalTheory.Core.Deg


