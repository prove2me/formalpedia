-- Prove2me | Definitions.hex_2c.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionNearS
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionNearS
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:40:54.944526+00:00
-- url     : https://prove2.me/theorems/2c88ade8-f1cb-422c-9a5f-73128f004404
-- title:
--   Division Near S
-- statement:
--   Definitions and structural lemmas for Division Near S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/DivisionNearS.lean

import Mathlib
import Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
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
def DivisionNearS.Statement : Prop :=
  ∀ (D T : ℕ) (X : EmbDatum D) (Z : ZeroDatum X) (φA : TwistWeight X.A X.L₂ X.L D), 1 ≤ D → D ≤ T →
    ∀ F ∈ Vnat X.A X.L₂ X.L φA.φ (fsWeight X.e) T, IsFil X.A Z.s F (T - D) →
      ∀ t : ℝ, t < (T : ℝ) - 1 →
        skodaNormSq X.A Z.s (fun a x => φA.φ a x + ((T : ℝ) - 1 - t) * fsWeight X.e a x) (t + 1) F
          < ⊤
end
end GroundTheory.Heights₂.Heights.EffectiveHS


