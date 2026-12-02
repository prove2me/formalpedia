-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unifiedFrameError_commutator_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:10.963448+00:00
-- url     : https://prove2.me/submissions/76b50c8f-3ce4-4851-96fd-2e404045dafc

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_7c.hex_b8.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_commutator_telescope
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (Ω B D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    unifiedFrameError Ω (adL Ω B) D = ∑' n : ℕ,
      ((frameCoeff (n + 1) : ℝ) : ℂ) •
        ((adL Ω ^ (n + 1)) (adL B D) - adL B ((adL Ω ^ (n + 1)) D)) := by
  rw [unifiedFrameError_positive_series Ω (adL Ω B) D,
    (summable_frameError_positive Ω (adL Ω B) D ha).tsum_eq_zero_add]
  have hz : cubicPowDerivative (adL Ω) (adL (adL Ω B)) 0 D = 0 := by
    simp [cubicPowDerivative]
  rw [hz, smul_zero, zero_add]
  apply tsum_congr
  intro n
  rw [cubicPowDerivative_commutator_telescope]
end UnitaryProducts.PaperProof
