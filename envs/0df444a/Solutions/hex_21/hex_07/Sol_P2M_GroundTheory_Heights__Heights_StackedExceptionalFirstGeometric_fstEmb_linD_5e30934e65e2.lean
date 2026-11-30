-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_linD_5e30934e65e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:00:05.020943+00:00
-- url     : https://prove2.me/submissions/44c2e2c1-2c58-42c1-8f1c-202ff7eb23e4

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
theorem _root_.solution (m : T → ℤ) : fstEmb (linD m) = ∑ s, C (m s) * graphFirst s := by
  simp [fstEmb, linD, graphFirst]
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
