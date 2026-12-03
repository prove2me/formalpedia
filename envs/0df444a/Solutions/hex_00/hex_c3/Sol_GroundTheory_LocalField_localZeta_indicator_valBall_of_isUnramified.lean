-- Prove2me | solution 1 for GroundTheory.LocalField.localZeta_indicator_valBall_of_isUnramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:01:05.028234+00:00
-- url     : https://prove2.me/submissions/ea846f81-f2fc-4bff-b9c7-d55a55445292

import Mathlib
import Definitions.hex_da.hex_a3.Def_GroundTheory_LocalFields_LocalZetaTate
import Definitions.hex_39.hex_1d.Def_GroundTheory_LocalFields_PadicLogHom
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Theorems.hex_6b.hex_37.Thm_GroundTheory_LocalField_indicator_valBall_mem_schwartzBruhat
import Theorems.hex_74.hex_1f.Thm_GroundTheory_LocalField_localLFactor_of_isUnramified
import Theorems.hex_75.hex_e0.Thm_GroundTheory_LocalField_localZeta_eq_sum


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
variable [MeasurableSpace K] [BorelSpace K]
variable {χ : Kˣ →* ℂˣ}
namespace GroundTheory.LocalField
theorem _root_.solution (hχ : Continuous χ) (hu : IsUnramifiedChar χ)
    (k : ℤ) {s : ℂ} (hs : -quasiCharExponent χ < s.re) :
    localZeta ((valBall K k : Set K).indicator fun _ => 1) χ s =
      (((χ (unifUnit K) : ℂˣ) : ℂ) * (residueCard K : ℂ) ^ (-s)) ^ k * localLFactor χ s := by
  rw [localZeta_eq_sum (indicator_valBall_mem_schwartzBruhat k) hχ le_rfl
    (fun x hx => by by_contra h; exact hx (Set.indicator_of_notMem h _))
    (fun x hx => by rw [Set.indicator_of_mem hx, Set.indicator_of_mem (zero_mem _)]) hs,
    if_pos hu, Finset.Ico_self, Finset.sum_empty, zero_add,
    Set.indicator_of_mem (show (0 : K) ∈ (valBall K k : Set K) from zero_mem _), one_mul,
    localLFactor_of_isUnramified hu]
end GroundTheory.LocalField
