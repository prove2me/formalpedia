-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_add_f6287cc15da4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:00:32.468355+00:00
-- url     : https://prove2.me/submissions/b98a11e6-703f-46ec-86d9-3829f8563070

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_86.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverageBasics

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
variable {K : Type} [Field K] [Algebra K ℂ] (P : RigSymForm K)
namespace GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
theorem _root_.solution (N₁ N₂ : ℕ) (u v : Fin P.g → ℤ) (w : Fin P.g → ℂ) :
    P.autL (N₁ + N₂) u v w = P.autL N₁ u v w * P.autL N₂ u v w := by
  simp only [autL, ← perFactor_add, ← autFactor_add]; ring
end GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
