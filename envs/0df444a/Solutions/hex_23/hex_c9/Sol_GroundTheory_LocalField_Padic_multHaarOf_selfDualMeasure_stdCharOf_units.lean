-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.multHaarOf_selfDualMeasure_stdCharOf_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:31.62258+00:00
-- url     : https://prove2.me/submissions/eeb262d4-ac1d-4e5a-b9b9-7a480e0a5f69

import Mathlib
import Definitions.hex_fa.hex_7f.Def_GroundTheory_LocalFields_LocalFourierPadic
import Definitions.hex_ff.hex_c1.Def_GroundTheory_LocalFields_LocalFourierMult
import Theorems.hex_dc.hex_b7.Thm_GroundTheory_LocalField_multHaarOf_unitFiltrationUnits_zero
import Theorems.hex_5a.hex_f4.Thm_GroundTheory_LocalField_Padic_selfDualMeasure_stdCharOf_integers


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
open ValuativeRel MeasureTheory Measure Topology
open scoped NNReal ENNReal
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
open GroundTheory.LocalField.Padic
variable (p : ℕ) [Fact p.Prime] (K) [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution :
    multHaarOf (selfDualMeasure (stdCharOf p K)) (unitFiltrationUnits K 0 : Set Kˣ) =
      ((Nat.card (𝒪[K] ⧸ differentIdeal 𝒪[ℚ_[p]] 𝒪[K]) : ℝ≥0) ^ (-(1 / 2 : ℝ)) : ℝ≥0) := by
  rw [multHaarOf_unitFiltrationUnits_zero, selfDualMeasure_stdCharOf_integers]
end GroundTheory.LocalField.Padic
