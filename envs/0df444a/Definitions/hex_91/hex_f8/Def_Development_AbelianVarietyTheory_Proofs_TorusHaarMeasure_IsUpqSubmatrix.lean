-- Prove2me | Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:03:41.032502+00:00
-- url     : https://prove2.me/theorems/91f8e9e7-fc90-5b86-9c8c-17d42d237116
-- title:
--   Is Upq Submatrix
-- statement:
--   Definitions and structural lemmas for Is Upq Submatrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IsUpqSubmatrix.lean

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfC
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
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
namespace GlobalTheory.FrameSumBound
def swapIdx {r p : ℕ} (hp : p ≤ r) : Fin (r - p) ⊕ Fin p ≃ Fin r :=
  ((Equiv.sumComm _ _).trans finSumFinEquiv).trans (finCongr (by omega))
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.FrameSumBound


