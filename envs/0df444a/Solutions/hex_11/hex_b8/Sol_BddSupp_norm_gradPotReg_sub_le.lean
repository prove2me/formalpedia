-- Prove2me | solution 1 for BddSupp.norm_gradPotReg_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:03:29.741801+00:00
-- url     : https://prove2.me/submissions/d7e10d49-3de1-4bee-9ff3-76fd8d18a79b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_8b.hex_d3.Thm_integrableOn_ball_inv_norm
public import Theorems.hex_58.hex_72.Thm_BddSupp_nonneg_M
public import Theorems.hex_d5.hex_17.Thm_continuous_gradReg
public import Theorems.hex_64.hex_19.Thm_measurable_gradKer
public import Theorems.hex_43.hex_a9.Thm_norm_gradReg_sub_gradKer_le
public import Theorems.hex_92.hex_cb.Thm_BddSupp_integrable_gradKer
public import Theorems.hex_9f.hex_a1.Thm_BddSupp_integrable_gradReg

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) {ε : ℝ} (hε : 0 < ε) {R : ℝ} {w : ℂ}
    (hw : ‖w‖ ≤ R) :
    ‖gradPotReg ε f w - gradPot f w‖ ≤
      M * ∫ y in ball (0 : ℂ) (R + ρ + 1), ‖gradReg ε y - gradKer y‖ := by
  set R' := R + ρ + 1
  set D : ℂ → ℝ := fun y => ‖gradReg ε y - gradKer y‖
  have hDi : IntegrableOn D (ball 0 R') := by
    refine Integrable.mono' (integrableOn_ball_inv_norm R') ?_ ?_
    · exact (((continuous_gradReg hε.ne').measurable.sub measurable_gradKer).norm).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        simpa [D] using norm_gradReg_sub_gradKer_le (ε := ε) y
  unfold gradPotReg gradPot
  rw [← integral_sub (hf.integrable_gradReg hε w) (hf.integrable_gradKer w)]
  have hgi : Integrable (fun η => M * (ball 0 R').indicator D (w - η)) := by
    refine Integrable.const_mul ?_ M
    have := (hDi.integrable_indicator measurableSet_ball).comp_sub_left w
    exact this
  calc ‖∫ η, (f η • gradReg ε (w - η) - f η • gradKer (w - η))‖
      ≤ ∫ η, M * (ball 0 R').indicator D (w - η) := by
        refine norm_integral_le_of_norm_le hgi (Eventually.of_forall fun η => ?_)
        have hsmul : f η • gradReg ε (w - η) - f η • gradKer (w - η) =
            f η • (gradReg ε (w - η) - gradKer (w - η)) := by rw [smul_sub]
        rw [hsmul, norm_smul, Real.norm_eq_abs]
        by_cases hη : ρ < ‖η‖
        · simp only [hf.supp η hη, abs_zero, zero_mul]
          exact mul_nonneg hf.nonneg_M (indicator_nonneg (fun _ _ => norm_nonneg _) _)
        · have hmem : w - η ∈ ball (0 : ℂ) R' := by
            rw [mem_ball_zero_iff]
            calc ‖w - η‖ ≤ ‖w‖ + ‖η‖ := norm_sub_le _ _
              _ < R' := by simp only [R']; linarith [not_lt.1 hη]
          rw [indicator_of_mem hmem]
          exact mul_le_mul_of_nonneg_right (hf.bdd η) (norm_nonneg _)
    _ = M * ∫ y in ball (0 : ℂ) R', D y := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun y => (ball 0 R').indicator D y),
          integral_indicator measurableSet_ball]
end BddSupp
