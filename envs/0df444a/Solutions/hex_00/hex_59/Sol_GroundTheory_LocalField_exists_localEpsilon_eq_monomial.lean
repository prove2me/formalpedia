-- Prove2me | solution 1 for GroundTheory.LocalField.exists_localEpsilon_eq_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:00:44.876366+00:00
-- url     : https://prove2.me/submissions/19f3fef3-8ddd-4d4e-8870-6cb1498173c1

import Mathlib
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Theorems.hex_3e.hex_51.Thm_GroundTheory_LocalField_exists_localEpsilon_eq_mul_zpow
import Theorems.hex_63.hex_00.Thm_GroundTheory_LocalField_localEpsilon_mul_localEpsilon_inv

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
variable {χ : Kˣ →* ℂˣ} {ψ : AddChar K Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
  (hχ : Continuous χ)
include hψ hψ1 hχ
namespace GroundTheory.LocalField
theorem _root_.solution :
    ∃ a : ℂ, a ≠ 0 ∧ ∃ k : ℤ, ∀ s : ℂ,
      localEpsilon χ ψ s = a * ((residueCard K : ℂ) ^ (-s)) ^ k := by
  obtain ⟨a, k, h⟩ := exists_localEpsilon_eq_mul_zpow (χ := χ) (ψ := ψ)
  refine ⟨a, fun ha => ?_, k, h⟩
  have := localEpsilon_mul_localEpsilon_inv hψ hψ1 hχ 0
  rw [h, ha, zero_mul, zero_mul] at this
  exact zero_ne_one this
end GroundTheory.LocalField
