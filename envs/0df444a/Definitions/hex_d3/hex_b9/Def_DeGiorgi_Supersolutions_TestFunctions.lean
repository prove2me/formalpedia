-- Prove2me | Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
-- name    : DeGiorgi_Supersolutions_TestFunctions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:05:39.342091+00:00
-- url     : https://prove2.me/theorems/d3b9b477-3da7-5397-8fe2-b961915ffac9
-- title:
--   Test Functions
-- statement:
--   Definitions and structural lemmas for Test Functions, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_00.hex_5e.Thm_DeGiorgi_hasCompactSupport_of_tsupport_subset_ball
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
noncomputable def C_weakHarnack0Forward
    (d : ℕ) [NeZero d] (_hd : 2 < (d : ℝ)) : ℝ :=
  (C_weakHarnack0 d * (volume.real (Metric.ball (0 : AmbientSpace d) 1) + 1)) ^
    (moserChi d)
noncomputable def superPowerCutoff
    (η u : E → ℝ) (p : ℝ) : E → ℝ :=
  fun x => η x * |(u x)⁻¹| ^ (p / 2)
noncomputable def superFderivVec
    (η : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ η x)
noncomputable def regInvPow (ε p : ℝ) : ℝ → ℝ :=
  fun t => (Real.sqrt (t ^ 2 + ε ^ 2)) ^ (-(p / 2)) - ε ^ (-(p / 2))
noncomputable def superExactLeftTransition (ε : ℝ) : ℝ → ℝ :=
  fun t => Real.smoothTransition (1 + (2 / ε) * t)
noncomputable def superExactInput (ε : ℝ) : ℝ → ℝ :=
  fun t => t * superExactLeftTransition ε t
theorem superExactLeftTransition_eq_one_of_nonneg
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    superExactLeftTransition ε t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : 0 ≤ (2 / ε) * t := by positivity
  linarith
theorem superExactInput_eq_self_of_nonneg
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    superExactInput ε t = t := by
  rw [superExactInput, superExactLeftTransition_eq_one_of_nonneg hε ht]
  ring
theorem superExactInput_eq_zero_of_le_neg_half
    {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε / 2) :
    superExactInput ε t = 0 := by
  have hσ : superExactLeftTransition ε t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have hcoeff_nonneg : 0 ≤ 2 / ε := by positivity
    have hmul : (2 / ε) * t ≤ (2 / ε) * (-ε / 2) :=
      mul_le_mul_of_nonneg_left ht hcoeff_nonneg
    have hEq : (2 / ε) * (-ε / 2) = (-1 : ℝ) := by
      field_simp [hε.ne']
    linarith [hmul, hEq]
  simp [superExactInput, hσ]
theorem superExactInput_lower_bound
    {ε t : ℝ} (hε : 0 < ε) :
    -ε / 2 ≤ superExactInput ε t := by
  by_cases hlow : t ≤ -ε / 2
  · rw [superExactInput_eq_zero_of_le_neg_half hε hlow]
    linarith
  · have hlow' : -ε / 2 < t := lt_of_not_ge hlow
    by_cases hnonneg : 0 ≤ t
    · rw [superExactInput_eq_self_of_nonneg hε hnonneg]
      linarith
    · have ht_neg : t < 0 := lt_of_not_ge hnonneg
      have hσ_nonneg : 0 ≤ superExactLeftTransition ε t := Real.smoothTransition.nonneg _
      have hσ_le : superExactLeftTransition ε t ≤ 1 := Real.smoothTransition.le_one _
      have hmul : t ≤ t * superExactLeftTransition ε t := by
        have := mul_le_mul_of_nonpos_left hσ_le ht_neg.le
        simpa [one_mul] using this
      dsimp [superExactInput]
      linarith
theorem superExactLeftTransition_contDiff
    {ε : ℝ} (_hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (superExactLeftTransition ε) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 + (2 / ε) * t) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  exact Real.smoothTransition.contDiff.comp hlin
theorem superExactInput_contDiff
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (superExactInput ε) := by
  exact contDiff_id.mul (superExactLeftTransition_contDiff (ε := ε) hε)
theorem superExactBase_ne_zero
    {ε : ℝ} (hε : 0 < ε) :
    ∀ t : ℝ, ε + superExactInput ε t ≠ 0 := by
  intro t
  have hbase_lb : ε / 2 ≤ ε + superExactInput ε t := by
    have hinput_lb := superExactInput_lower_bound (ε := ε) hε (t := t)
    linarith
  have hbase_pos : 0 < ε + superExactInput ε t := by
    have : 0 < ε / 2 := by positivity
    exact lt_of_lt_of_le this hbase_lb
  exact hbase_pos.ne'
noncomputable def superExactShiftPow (ε a : ℝ) : ℝ → ℝ :=
  fun t => (ε + superExactInput ε t) ^ a
noncomputable def superExactShiftReg (ε a : ℝ) : ℝ → ℝ :=
  fun t => superExactShiftPow ε a t - ε ^ a
theorem superExactShiftPow_contDiff
    {ε a : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (superExactShiftPow ε a) := by
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ε + superExactInput ε t) := by
    exact contDiff_const.add (superExactInput_contDiff (ε := ε) hε)
  exact hbase.rpow_const_of_ne (superExactBase_ne_zero (ε := ε) hε)
theorem superExactShiftReg_contDiff
    {ε a : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (superExactShiftReg ε a) := by
  exact (superExactShiftPow_contDiff (ε := ε) (a := a) hε).sub contDiff_const
theorem superExactShiftPow_eq_shifted_of_nonneg
    {ε a t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    superExactShiftPow ε a t = (ε + t) ^ a := by
  rw [superExactShiftPow, superExactInput_eq_self_of_nonneg hε ht]
theorem superExactShiftReg_eq_shifted_of_nonneg
    {ε a t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    superExactShiftReg ε a t = (ε + t) ^ a - ε ^ a := by
  rw [superExactShiftReg, superExactShiftPow_eq_shifted_of_nonneg hε ht]
theorem superExactShiftPow_eq_const_of_le_neg_half
    {ε a t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε / 2) :
    superExactShiftPow ε a t = ε ^ a := by
  rw [superExactShiftPow, superExactInput_eq_zero_of_le_neg_half hε ht]
  simp
theorem superExactShiftReg_eq_zero_of_le_neg_half
    {ε a t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε / 2) :
    superExactShiftReg ε a t = 0 := by
  rw [superExactShiftReg, superExactShiftPow_eq_const_of_le_neg_half hε ht]
  ring
theorem superExactShiftReg_zero
    {ε a : ℝ} (hε : 0 < ε) :
    superExactShiftReg ε a 0 = 0 := by
  rw [superExactShiftReg_eq_shifted_of_nonneg (ε := ε) (a := a) hε (by positivity)]
  ring_nf
theorem superExactShiftReg_hasDerivAt_shifted
    {ε a t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (superExactShiftReg ε a)
      (a * (ε + t) ^ (a - 1)) t := by
  have hloc :
      superExactShiftReg ε a =ᶠ[nhds t]
        fun y : ℝ => (ε + y) ^ a - ε ^ a := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [superExactShiftReg_eq_shifted_of_nonneg (ε := ε) (a := a) hε hy.le]
  have hbase :
      HasDerivAt (fun y : ℝ => (ε + y) ^ a - ε ^ a)
        (a * (ε + t) ^ (a - 1)) t := by
    have hpow :
        HasDerivAt (fun y : ℝ => (ε + y) ^ a)
          (a * (ε + t) ^ (a - 1)) t := by
      simpa using
        (((hasDerivAt_id t).const_add ε).rpow_const
          (p := a) (Or.inl (by linarith : ε + t ≠ 0)))
    simpa using hpow.sub_const (ε ^ a)
  exact hbase.congr_of_eventuallyEq hloc
theorem superExactShiftReg_deriv_eq_shifted
    {ε a t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    deriv (superExactShiftReg ε a) t = a * (ε + t) ^ (a - 1) :=
  (superExactShiftReg_hasDerivAt_shifted (ε := ε) (a := a) hε ht).deriv
theorem superExactShiftReg_deriv_bounded
    {ε a : ℝ} (hε : 0 < ε) (ha : a < 1) :
    ∃ M : ℝ, ∀ t, |deriv (superExactShiftReg ε a) t| ≤ M := by
  have h1 : ContDiff ℝ 1 (superExactShiftReg ε a) :=
    (superExactShiftReg_contDiff (ε := ε) (a := a) hε).of_le (by simp)
  have hcont : Continuous (deriv (superExactShiftReg ε a)) := h1.continuous_deriv_one
  obtain ⟨Mmid, -, hMmid_max⟩ := (isCompact_Icc (a := -ε / 2) (b := (0 : ℝ))).exists_isMaxOn
    (Set.nonempty_Icc.2 (by linarith : -ε / 2 ≤ (0 : ℝ))) hcont.norm.continuousOn
  let M : ℝ := max ‖deriv (superExactShiftReg ε a) Mmid‖ (|a| * ε ^ (a - 1))
  refine ⟨M, ?_⟩
  intro t
  by_cases hlow : t < -ε / 2
  · have hloc : superExactShiftReg ε a =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlow] with y hy
      exact superExactShiftReg_eq_zero_of_le_neg_half (ε := ε) (a := a) hε hy.le
    rw [hloc.deriv_eq, deriv_const, abs_zero]
    have hMnonneg : 0 ≤ M := by
      change (0 : ℝ) ≤ max ‖deriv (superExactShiftReg ε a) Mmid‖ (|a| * ε ^ (a - 1))
      exact le_trans (norm_nonneg _) (le_max_left _ _)
    exact hMnonneg
  · push_neg at hlow
    by_cases hnonpos : t ≤ 0
    · have hbound :
          ‖deriv (superExactShiftReg ε a) t‖ ≤ ‖deriv (superExactShiftReg ε a) Mmid‖ :=
        Filter.eventually_principal.mp hMmid_max t (Set.mem_Icc.2 ⟨hlow, hnonpos⟩)
      calc
        |deriv (superExactShiftReg ε a) t|
            = ‖deriv (superExactShiftReg ε a) t‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖deriv (superExactShiftReg ε a) Mmid‖ := hbound
        _ ≤ M := le_max_left _ _
    · have ht : 0 < t := lt_of_not_ge hnonpos
      have hpow_nonneg : 0 ≤ (ε + t) ^ (a - 1) := Real.rpow_nonneg (by linarith) _
      have hpow_le : (ε + t) ^ (a - 1) ≤ ε ^ (a - 1) := by
        exact Real.rpow_le_rpow_of_nonpos hε (by linarith : ε ≤ ε + t) (by linarith)
      calc
        |deriv (superExactShiftReg ε a) t|
            = |a * (ε + t) ^ (a - 1)| := by
                rw [superExactShiftReg_deriv_eq_shifted (ε := ε) (a := a) hε ht]
        _ = |a| * (ε + t) ^ (a - 1) := by
              rw [abs_mul, abs_of_nonneg hpow_nonneg]
        _ ≤ |a| * ε ^ (a - 1) := by
              exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
        _ ≤ M := le_max_right _ _
noncomputable def superExactPowerCutoff
    (η u : E → ℝ) (ε a : ℝ) : E → ℝ :=
  fun x => η x * superExactShiftReg ε a (u x) + ε ^ a * η x
noncomputable def superExactPowerCutoffReg
    (η u : E → ℝ) (ε a : ℝ) : E → ℝ :=
  fun x => η x * superExactShiftReg ε a (u x)
noncomputable def superExactTestCutoff
    (η u : E → ℝ) (ε a : ℝ) : E → ℝ :=
  fun x => η x * superExactPowerCutoff η u ε a x
noncomputable def superExactTestCutoffReg
    (η u : E → ℝ) (ε a : ℝ) : E → ℝ :=
  fun x => η x * (η x * superExactShiftReg ε a (u x))
omit [NeZero d] in
@[simp] lemma superExactPowerCutoff_eq_mul_shiftPow
    {u η : E → ℝ} {ε a : ℝ} {x : E} :
    superExactPowerCutoff η u ε a x =
      η x * superExactShiftPow ε a (u x) := by
  simp [superExactPowerCutoff, superExactShiftReg]
  ring
noncomputable def superExactPowerCutoffRegWitness
    {u η : E → ℝ} {ε a Cη : ℝ}
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    MemW1pWitness 2
      (superExactPowerCutoffReg η u ε a)
      (Metric.ball (0 : E) 1) := by
  let hwReg :
      MemW1pWitness 2
        (fun x => superExactShiftReg ε a (u x))
        (Metric.ball (0 : E) 1) :=
    MemW1pWitness.comp_smooth_bounded (d := d) Metric.isOpen_ball hu1
      (superExactShiftReg ε a)
      (superExactShiftReg_contDiff (ε := ε) (a := a) hε)
      (superExactShiftReg_zero (ε := ε) (a := a) hε)
      (superExactShiftReg_deriv_bounded (ε := ε) (a := a) hε ha)
  have hCη_nonneg : 0 ≤ Cη := by
    exact le_trans (norm_nonneg _) (hη_grad_bound (0 : E))
  exact hwReg.mul_smooth_bounded Metric.isOpen_ball hη
    (C₀ := 1) (C₁ := Cη) (by norm_num) hCη_nonneg hη_bound hη_grad_bound
noncomputable def superExactTestCutoffRegWitness
    {u η : E → ℝ} {ε a Cη : ℝ}
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    MemW1pWitness 2
      (superExactTestCutoffReg η u ε a)
      (Metric.ball (0 : E) 1) := by
  let hwReg :
      MemW1pWitness 2
        (fun x => superExactShiftReg ε a (u x))
        (Metric.ball (0 : E) 1) :=
    MemW1pWitness.comp_smooth_bounded (d := d) Metric.isOpen_ball hu1
      (superExactShiftReg ε a)
      (superExactShiftReg_contDiff (ε := ε) (a := a) hε)
      (superExactShiftReg_zero (ε := ε) (a := a) hε)
      (superExactShiftReg_deriv_bounded (ε := ε) (a := a) hε ha)
  have hCη_nonneg : 0 ≤ Cη := by
    exact le_trans (norm_nonneg _) (hη_grad_bound (0 : E))
  let hwηReg :=
    hwReg.mul_smooth_bounded Metric.isOpen_ball hη
      (C₀ := 1) (C₁ := Cη) (by norm_num) hCη_nonneg hη_bound hη_grad_bound
  exact hwηReg.mul_smooth_bounded Metric.isOpen_ball hη
    (C₀ := 1) (C₁ := Cη) (by norm_num) hCη_nonneg hη_bound hη_grad_bound
noncomputable def superEtaWitness
    {η : E → ℝ} {s : ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    MemW1pWitness 2 η (Metric.ball (0 : E) 1) := by
  let hwUniv : MemW1pWitness 2 η Set.univ :=
    MemW1pWitness.of_contDiff_hasCompactSupport (p := 2) hη
      (hasCompactSupport_of_tsupport_subset_ball (f := η) hη_sub_ball)
  exact hwUniv.restrict Metric.isOpen_ball (by intro x hx; simp)
noncomputable def superExactPowerCutoffWitness
    {u η : E → ℝ} {ε a s Cη : ℝ}
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    MemW1pWitness 2
      (superExactPowerCutoff η u ε a)
      (Metric.ball (0 : E) 1) := by
  let hwReg :=
    superExactPowerCutoffRegWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound
  let hwη := superEtaWitness (d := d) (η := η) (s := s) hη hη_sub_ball
  exact hwReg.add (hwη.smul (ε ^ a))
noncomputable def superExactTestCutoffWitness
    {u η : E → ℝ} {ε a s Cη : ℝ}
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    MemW1pWitness 2
      (superExactTestCutoff η u ε a)
      (Metric.ball (0 : E) 1) := by
  let hwPow :=
    superExactPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (s := s) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_sub_ball
  have hCη_nonneg : 0 ≤ Cη := by
    exact le_trans (norm_nonneg _) (hη_grad_bound (0 : E))
  change MemW1pWitness 2
    (fun x => η x * superExactPowerCutoff η u ε a x)
    (Metric.ball (0 : E) 1)
  exact hwPow.mul_smooth_bounded (η := η) Metric.isOpen_ball hη
      (C₀ := 1) (C₁ := Cη) (by norm_num) hCη_nonneg hη_bound hη_grad_bound
end DeGiorgi


