-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_mul_7a3e24f16247
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:10:30.537162+00:00
-- url     : https://prove2.me/submissions/e547e7b4-50fe-44c9-ac6d-af26bd1c455c

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_86.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverageBasics
import Theorems.hex_1a.hex_70.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_RigSymForm_autL_add_f6287cc15da4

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
theorem _root_.solution (d k : ℕ) (u v : Fin P.g → ℤ) (w : Fin P.g → ℂ) :
    P.autL (d * k) u v w = P.autL d u v w ^ k := by
  induction k with
  | zero =>
    simp [autL, perFactor, autFactor]
  | succ k ih => rw [Nat.mul_succ, autL_add, ih, pow_succ]
end GroundTheory.Heights₂.Heights.KeyFormula.RigSymForm
