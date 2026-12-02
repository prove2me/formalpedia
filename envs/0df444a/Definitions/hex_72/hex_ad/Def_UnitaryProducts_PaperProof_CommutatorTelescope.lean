-- Prove2me | Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
-- name    : UnitaryProducts_PaperProof_CommutatorTelescope
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:32:16.361938+00:00
-- url     : https://prove2.me/theorems/72adf5e4-0009-51d3-bc24-9e263580aceb
-- title:
--   Commutator Telescope
-- statement:
--   Definitions and structural lemmas for Commutator Telescope, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg
public import Theorems.hex_f5.hex_b3.Thm_UnitaryProducts_Corrector_summable_frameCoeff_power
public import Theorems.hex_b0.hex_e4.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_norm_derivative
public import Theorems.hex_dc.hex_60.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_outer_sum
public import Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
theorem frame_nonnegativeSeries : NonnegativeSeries frameCoeff where
  nonneg := frameCoeff_nonneg
  converges := fun r hr0 hr ↦ summable_frameCoeff_power (by rwa [abs_of_nonneg hr0])
def unifiedFrameError (Ω Ωd D : 𝕄) : 𝕄 :=
  ∑' n, (frameCoeff n : ℂ) • cubicPowDerivative (adL Ω) (adL Ωd) n D
theorem unifiedFrameError_positive_series (Ω Ωd D : 𝕄) :
    unifiedFrameError Ω Ωd D = ∑' n,
      (frameCoeff n : ℂ) • cubicPowDerivative (adL Ω) (adL Ωd) n D := rfl
theorem summable_frameError_positive [NeZero d] (Ω A D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    Summable (fun n : ℕ ↦ (frameCoeff n : ℂ) •
      cubicPowDerivative (adL Ω) (adL A) n D) := by
  have ha' : ‖adL Ω‖ < 2 * π := by simpa only [norm_smul, Complex.norm_I, one_mul] using ha
  have hs := (frame_nonnegativeSeries.summable_norm_derivative
    (a := adL Ω) (b := adL A) le_rfl ha').of_norm
  simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] using
    (ContinuousLinearMap.apply ℂ 𝕄 D).summable hs
theorem unifiedFrameError_add_direction [NeZero d] (Ω A B D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    unifiedFrameError Ω (A + B) D = unifiedFrameError Ω A D + unifiedFrameError Ω B D := by
  have had : adL (A + B) = adL A + adL B := by
    apply ContinuousLinearMap.ext
    intro X
    simp only [ContinuousLinearMap.add_apply, adL_apply, add_mul, mul_add]
    abel
  have hpow (n : ℕ) : cubicPowDerivative (adL Ω) (adL (A + B)) n D =
      cubicPowDerivative (adL Ω) (adL A) n D +
        cubicPowDerivative (adL Ω) (adL B) n D := by
    simp only [cubicPowDerivative, had, mul_add, add_mul, Finset.sum_add_distrib,
      ContinuousLinearMap.add_apply]
  rw [unifiedFrameError_positive_series Ω (A + B) D,
    unifiedFrameError_positive_series Ω A D, unifiedFrameError_positive_series Ω B D]
  simp_rw [hpow, smul_add]
  exact (summable_frameError_positive Ω A D ha).tsum_add
    (summable_frameError_positive Ω B D ha)
theorem unifiedFrameError_smul_direction (Ω A D : 𝕄) (z : ℂ) :
    unifiedFrameError Ω (z • A) D = z • unifiedFrameError Ω A D := by
  have had : adL (z • A) = z • adL A := by
    change adLCLM d (z • A) = z • adLCLM d A
    exact map_smul (adLCLM d) z A
  have hp (n : ℕ) : cubicPowDerivative (adL Ω) (adL (z • A)) n D =
      z • cubicPowDerivative (adL Ω) (adL A) n D := by
    rw [cubicPowDerivative_outer_sum, cubicPowDerivative_outer_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [had, ContinuousLinearMap.smul_apply, map_smul]
  unfold unifiedFrameError
  calc
    _ = ∑' n, z • ((frameCoeff n : ℂ) •
        cubicPowDerivative (adL Ω) (adL A) n D) := by
      apply tsum_congr
      intro n
      rw [hp, smul_comm]
    _ = _ := tsum_const_smul'' z
def unifiedFrameErrorLinearMap [NeZero d] (Ω D : 𝕄) (ha : ‖I • adL Ω‖ < 2 * π) :
    𝕄 →ₗ[ℂ] 𝕄 where
  toFun A := unifiedFrameError Ω A D
  map_add' A B := unifiedFrameError_add_direction Ω A B D ha
  map_smul' z A := unifiedFrameError_smul_direction Ω A D z
end UnitaryProducts.PaperProof


