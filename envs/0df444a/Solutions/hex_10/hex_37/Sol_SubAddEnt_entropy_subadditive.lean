-- Prove2me | solution 1 for SubAddEnt.entropy_subadditive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:57:15.630691+00:00
-- url     : https://prove2.me/submissions/1bb0f7be-bbeb-4b84-8b90-ba1ef27da6c4

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_47.hex_65.Thm_SubAddEnt_f_mul_log_condExpFirstK_integrable
import Theorems.hex_f8.hex_e1.Thm_SubAddEnt_condExpFirstK_tower
import Theorems.hex_d3.hex_6b.Thm_SubAddEnt_f_mul_log_condExpExceptCoord_condExpFirstK_integrable
import Theorems.hex_57.hex_b3.Thm_SubAddEnt_term_le_expected_condEnt
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_b3.hex_5f.Thm_SubAddEnt_entropy_telescoping_pointwise
attribute [local simp] LogSobolev.logExtendedReal_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    LogSobolev.entropy μˢ f ≤ ∑ i : Fin n, ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ := by
  unfold LogSobolev.entropy

  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- n = 0: f is constant on the trivial space, so Ent(f) = 0
    subst hn
    simp only [Fin.sum_univ_zero]
    have h_const : ∀ x y : Fin 0 → Ω, x = y := fun x y => funext (fun i => Fin.elim0 i)
    have hf_const_val : ∀ x y : Fin 0 → Ω, f x = f y := fun x y => by rw [h_const x y]
    have pt : Fin 0 → Ω := Fin.elim0
    have hf_eq_pt : ∀ x, f x = f pt := fun x => hf_const_val x pt
    have hflog_eq_pt : ∀ x, f x * log (f x) = f pt * log (f pt) := fun x => by rw [hf_eq_pt x]
    conv_lhs =>
      arg 1
      rw [integral_eq_const (Eventually.of_forall hflog_eq_pt)]
    conv_lhs =>
      arg 2
      arg 1
      rw [integral_eq_const (Eventually.of_forall hf_eq_pt)]
    conv_lhs =>
      arg 2
      arg 2
      arg 1
      rw [integral_eq_const (Eventually.of_forall hf_eq_pt)]
    ring_nf
    exact le_refl 0

  · -- n > 0: use telescoping + term bounds
    have h_tele := entropy_telescoping_pointwise (μs := μs) f

    have h_term_bound : ∀ i : Fin n,
        ∫ x, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                    log (condExpFirstK (μs := μs) i.castSucc f x)) ∂μˢ ≤
        ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ := by
      intro i
      exact term_le_expected_condEnt i f hf_meas hf_nn hf_int hf_log_int

    have h_sum_eq_ent : ∫ x, f x * (log (f x) - log (∫ z, f z ∂μˢ)) ∂μˢ =
        ∑ i : Fin n, ∫ x, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                                  log (condExpFirstK (μs := μs) i.castSucc f x)) ∂μˢ := by
      have h_ae : ∀ x, f x * (log (f x) - log (∫ z, f z ∂μˢ)) =
          ∑ i : Fin n, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                               log (condExpFirstK (μs := μs) i.castSucc f x)) := h_tele
      rw [integral_congr_ae (Eventually.of_forall h_ae)]
      have h_term_int : ∀ i : Fin n, Integrable (fun x => f x *
          (log (condExpFirstK (μs := μs) i.succ f x) -
           log (condExpFirstK (μs := μs) i.castSucc f x))) μˢ := by
        intro i
        have h_tower : (fun x => condExpFirstK (μs := μs) i.castSucc f x) =ᵐ[μˢ]
            (fun x => condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x) :=
          condExpFirstK_tower i f hf_meas hf_nn hf_int
        have h_eq : (fun x => f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                     log (condExpFirstK (μs := μs) i.castSucc f x))) =ᵐ[μˢ]
            (fun x => f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                     log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x))) := by
          filter_upwards [h_tower] with x hx
          rw [hx]
        apply Integrable.congr _ h_eq.symm
        have h_decomp : ∀ x, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
            log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) =
            f x * log (condExpFirstK (μs := μs) i.succ f x) -
            f x * log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x) := by
          intro x; ring
        simp_rw [h_decomp]
        exact Integrable.sub
          (f_mul_log_condExpFirstK_integrable i.succ f hf_meas hf_nn hf_int hf_log_int)
          (f_mul_log_condExpExceptCoord_condExpFirstK_integrable i f hf_meas hf_nn hf_int hf_log_int)
      rw [integral_finsetSum Finset.univ (fun i _ => h_term_int i)]

    have h_ent_eq : LogSobolev.entropy μˢ f =
        ∫ x, f x * (log (f x) - log (∫ z, f z ∂μˢ)) ∂μˢ := by
      unfold LogSobolev.entropy
      rw [sub_eq_iff_eq_add]
      have h_const_factor : ∫ x, f x * log (∫ z, f z ∂μˢ) ∂μˢ =
          log (∫ z, f z ∂μˢ) * ∫ x, f x ∂μˢ := by
        have h1 : ∫ x, f x * log (∫ z, f z ∂μˢ) ∂μˢ = ∫ x, log (∫ z, f z ∂μˢ) * f x ∂μˢ := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        rw [h1, integral_const_mul]
      have h_decomp : ∫ x, f x * (log (f x) - log (∫ z, f z ∂μˢ)) ∂μˢ =
          ∫ x, f x * log (f x) ∂μˢ - ∫ x, f x * log (∫ z, f z ∂μˢ) ∂μˢ := by
        rw [← integral_sub hf_log_int]
        · apply integral_congr_ae
          filter_upwards with x
          ring
        · exact hf_int.mul_const _
      rw [h_decomp, h_const_factor]
      ring

    have h_goal : ∫ x, f x * log (f x) ∂μˢ - (∫ x, f x ∂μˢ) * log (∫ x, f x ∂μˢ) =
        LogSobolev.entropy μˢ f := rfl
    rw [h_goal, h_ent_eq, h_sum_eq_ent]
    apply Finset.sum_le_sum
    intro i _
    exact h_term_bound i
end SubAddEnt
