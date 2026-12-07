-- Prove2me | solution 2 for GlobalTheory.FrameSumBound.swapIdx_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:03:28.170733+00:00
-- url     : https://prove2.me/submissions/aa56295c-b6d9-4082-8bd1-4fc0769dfe02

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfC
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameSumBound
theorem solution {r p : ℕ} (hp : p ≤ r) (a : Fin p) :
    swapIdx hp (Sum.inr a) = Fin.castLE hp a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
