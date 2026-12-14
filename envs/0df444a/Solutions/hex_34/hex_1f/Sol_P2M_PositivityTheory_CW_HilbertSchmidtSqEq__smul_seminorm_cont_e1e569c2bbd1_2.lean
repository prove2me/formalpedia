-- Prove2me | solution 2 for P2M_PositivityTheory_CW_HilbertSchmidtSqEq__smul_seminorm_cont_e1e569c2bbd1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:56.560761+00:00
-- url     : https://prove2.me/submissions/eb01a44e-dd33-4df6-8980-6f57802f87ee

import Mathlib
import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_e3.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_EigenspacesOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.HilbertSchmidtSqEq₂
theorem solution {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] {q : Seminorm ℂ E}
    (hq : Continuous q) (c : NNReal) : Continuous (c • q) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
