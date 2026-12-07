-- Prove2me | solution 2 for ReciprocityTheory.GeometryOfNumbersTheory.polydisc_differentiable_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:45:41.733313+00:00
-- url     : https://prove2.me/submissions/42d396b4-d1ba-43ef-8793-378ffbcc86d4

import Definitions.hex_df.hex_5d.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_DiscSt
import Definitions.hex_7e.hex_8d.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_PolydiscSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open MeasureTheory
theorem solution {D : ℕ} :
    Differentiable ℂ (fun p : ℂ × (Fin D → ℂ) => (Fin.cons p.1 p.2 : Fin (D + 1) → ℂ)) := by 
  first | fun_prop | exact differentiable_const _ | exact differentiable_id | exact contDiff_const | exact contDiff_id
