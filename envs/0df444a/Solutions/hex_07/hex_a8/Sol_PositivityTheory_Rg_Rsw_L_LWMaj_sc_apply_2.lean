-- Prove2me | solution 2 for PositivityTheory.Rg.Rsw.L.LWMaj.sc_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:15.749484+00:00
-- url     : https://prove2.me/submissions/b2de871b-20b3-4127-a4ee-0f8540f1ea1f

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
omit [FiniteDimensional ℝ Z]
theorem solution (j : ℕ) (z : Z) : sc j z = ((2 : ℝ) ^ j)⁻¹ • z := by 
  rfl
