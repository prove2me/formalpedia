-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_integral_comp_linearEquiv_334dffea2e8c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:04:45.383115+00:00
-- url     : https://prove2.me/submissions/3e635f2d-15e7-499d-a8bb-8c90d706173c

import Mathlib
import Definitions.hex_23.hex_a3.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarch
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Theorems.hex_2c.hex_73.Thm_P2M_GroundTheory_Heights__Theta_map_linearEquiv_selfDualPi_463f261da6e2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise ComplexConjugate
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F Circle}
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (L : (ι → F) ≃ₗ[F] (ι → F)) (g : (ι → F) → ℂ) :
    ∫ x, g (L x) ∂selfDualPi ι ψ =
      (((modulus (LinearEquiv.det L : F))⁻¹ : ℝ≥0) : ℝ) * ∫ x, g x ∂selfDualPi ι ψ := by
  have h := integral_map_equiv (μ := selfDualPi ι ψ) (linearEquivHomeomorph L).toMeasurableEquiv g
  have he : ((linearEquivHomeomorph L).toMeasurableEquiv : (ι → F) → (ι → F)) = L := rfl
  rw [he, map_linearEquiv_selfDualPi, integral_smul_nnreal_measure] at h
  rw [← h, NNReal.smul_def, Complex.real_smul]
end GroundTheory.Heights₂.Theta
