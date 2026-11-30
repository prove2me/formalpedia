-- Prove2me | Definitions.hex_bb.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOne
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:02.723155+00:00
-- url     : https://prove2.me/theorems/bbccf8df-b390-5d14-b234-f973c2c04d81
-- title:
--   Division Dim One
-- statement:
--   Definitions and structural lemmas for Division Dim One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/DivisionDimOne.lean

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
def DivisionDimOne.Statement : Prop :=
  ∀ (T : ℕ) (X : EmbDatum 1) (Z : ZeroDatum X) (φA : TwistWeight X.A X.L₂ X.L 1), 1 ≤ T →
    ∀ F ∈ Vnat X.A X.L₂ X.L φA.φ (fsWeight X.e) T, IsFil X.A Z.s F (T - 1) →
      ∃ h ∈ Vnat X.A X.L₂ X.L φA.φ (fsWeight X.e) 1, F = Z.s 0 ^ (T - 1) * h
end
end GroundTheory.Heights₂.Heights.EffectiveHS


