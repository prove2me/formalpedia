-- Prove2me | Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:30:34.175186+00:00
-- url     : https://prove2.me/theorems/883ec507-2cf8-5204-9561-808046257960
-- title:
--   Interp Statement Pf G
-- statement:
--   Definitions and structural lemmas for Interp Statement Pf G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfG.lean

import Definitions.hex_9d.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfF
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
def nsq (s : Fin n → V n → ℂ) (y : V n) : ℝ := ∑ k, Complex.normSq (s k y)
def wgt (ψ : V n → ℝ) (s : Fin n → V n → ℂ) (y : V n) : ℝ := ψ y + n * Real.log (nsq s y)
def ann (ε : ℝ) : Set (V n) := {y | ε ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ε}
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE


