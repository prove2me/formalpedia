-- Prove2me | solution 2 for P2M_ReciprocityTheory_ChartRestriction_G_T0_continuous_torusPoint__ab6524de73bb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:49.043417+00:00
-- url     : https://prove2.me/submissions/f81aa447-9de6-4536-8388-b841b47d53eb

import Mathlib
import Definitions.hex_11.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AevalElimEqRenameLinearSubstitution
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_f2.hex_97.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ContinuousTorusPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MeasureTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed
theorem solution {κ : Type} : Continuous (fun θ : κ → ℝ => torusPoint θ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold torusPoint; first | fun_prop | continuity | measurability | simp_all | aesop)
