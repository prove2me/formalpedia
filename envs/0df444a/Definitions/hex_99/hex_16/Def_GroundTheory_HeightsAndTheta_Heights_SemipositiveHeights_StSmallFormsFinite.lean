-- Prove2me | Definitions.hex_99.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StSmallFormsFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StSmallFormsFinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:50:59.983353+00:00
-- url     : https://prove2.me/theorems/9916dc5a-412f-580a-9aad-d2dace9e4fe8
-- title:
--   St Small Forms Finite
-- statement:
--   Definitions and structural lemmas for St Small Forms Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/StSmallFormsFinite.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
noncomputable section
def SmallFormsFinite.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ), IsArithVar (mCoordIdeal y) (D + 1) →
    ∀ (m : ℕ) (R : ℝ), {σ : Ω | σ ∈ secM y (fun _ => m) ∧
      ∀ g : MRing ι, IsMultiHomog g (fun _ => m) → aeval y g = σ →
        ∀ z ∈ mcPts (mCoordIdeal y), ‖eval z (map (Int.castRingHom ℂ) g)‖ ≤ R * (fsH ι).h z ^ m}.Finite
end
end GroundTheory.Heights₂.Heights.ForSecondHalf


