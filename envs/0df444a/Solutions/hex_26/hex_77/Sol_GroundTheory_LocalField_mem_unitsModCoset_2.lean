-- Prove2me | solution 2 for GroundTheory.LocalField.mem_unitsModCoset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:38.383542+00:00
-- url     : https://prove2.me/submissions/bc38140e-3a1a-44ed-bb62-198a5b14719f

import Mathlib
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
theorem solution {c : ℕ} {t : unitsModFiltration K c} {x : Kˣ} :
    x ∈ unitsModCoset t ↔ (unitsModRep t)⁻¹ * x ∈ unitFiltrationUnits K c := by 
  exact Iff.rfl
