-- Prove2me | solution 1 for WeakCosmicCensorship.sum_ginv3_mul_metric
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:20:31.778644+00:00
-- url     : https://prove2.me/submissions/2b188911-8865-4946-949e-52879c0a7aba

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- The defining relation of the inverse metric, in summation form. -/
theorem solution (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x d e * h x e c = if d = c then 1 else 0 := by
  have h' := Matrix.nonsing_inv_mul (h x) hdet
  have hdc := congrFun (congrFun h' d) c
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hdc

