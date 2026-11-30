-- Prove2me | Definitions.hex_f9.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegAmple
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegAmple
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:31.60361+00:00
-- url     : https://prove2.me/theorems/f9938506-c706-544c-a1eb-b9f9d28bf5ae
-- title:
--   Statements Gen Deg Ample
-- statement:
--   Definitions and structural lemmas for Statements Gen Deg Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsGenDegAmple.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def GenDegAmple.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (d : K → ℤ),
    IsArithVar (mCoordIdeal y) (D + 1) → (∀ k, 1 ≤ d k) → 0 < genDeg (mCoordIdeal y) D d
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


