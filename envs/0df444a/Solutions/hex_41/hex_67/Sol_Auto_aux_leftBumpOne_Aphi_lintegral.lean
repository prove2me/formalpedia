-- Prove2me | solution 1 for Auto.aux_leftBumpOne_Aphi_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:44:33.824138+00:00
-- url     : https://prove2.me/submissions/f8cf9427-819a-4fae-b2c3-dc8338963fc4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_ba.hex_58.Thm_Auto_aux_leftBumpOne_logarithmic_setIntegral_rescale
public import Theorems.hex_71.hex_bd.Thm_Auto_aux_twistedAverageAtScale_hasDerivAt


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℤ) :
    (∫⁻ t,
      ‖twistedAverageAtScale t (fun u ↦ phi u) (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ)
        ∂aux_logarithmicMeasure ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) =
      ∫⁻ t in Set.Icc (1 : ℝ) 2,
        ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun u ↦ phi u)
          (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹ := by
  let α : ℝ := (2 : ℝ) ^ k
  let β : ℝ := (2 : ℝ) ^ (k + 1)
  let a : ℝ → ℝ := fun t ↦
    twistedAverageAtScale t (fun u ↦ phi u) (fun i y ↦ f i y) x
  let g : ℝ → ℝ := fun t ↦
    twistedAverageAtScale (α * t) (fun u ↦ phi u) (fun i y ↦ f i y) x
  have hα : 0 < α := by
    dsimp [α]
    exact zpow_pos (by norm_num) _
  have hβ : β = α * 2 := by
    dsimp [α, β]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hconta : ContinuousOn a (Set.Icc α β) := by
    intro t ht
    exact (aux_twistedAverageAtScale_hasDerivAt phi f x t
      (lt_of_lt_of_le hα ht.1)).continuousAt.continuousWithinAt
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc α β) :=
    continuousOn_id.inv₀ (fun t ht ↦ ne_of_gt (lt_of_lt_of_le hα ht.1))
  have hleftCont : ContinuousOn (fun t ↦ |a t| ^ 2 * t⁻¹)
      (Set.Icc α β) := by
    change ContinuousOn ((fun t ↦ |a t| ^ 2) * fun t ↦ t⁻¹)
      (Set.Icc α β)
    exact (hconta.abs.pow 2).mul hinv
  have hleftInt : Integrable (fun t ↦ |a t| ^ 2 * t⁻¹)
      (volume.restrict (Set.Icc α β)) := hleftCont.integrableOn_Icc
  have hcontg : ContinuousOn g (Set.Icc (1 : ℝ) 2) := by
    have hscale : ContinuousOn (fun t : ℝ ↦ α * t) (Set.Icc (1 : ℝ) 2) :=
      (continuous_const.mul continuous_id).continuousOn
    have hmaps : MapsTo (fun t : ℝ ↦ α * t) (Set.Icc (1 : ℝ) 2)
        (Set.Icc α β) := by
      intro t ht
      constructor
      · calc
          α = α * 1 := (mul_one _).symm
          _ ≤ α * t := mul_le_mul_of_nonneg_left ht.1 hα.le
      · calc
          α * t ≤ α * 2 := mul_le_mul_of_nonneg_left ht.2 hα.le
          _ = β := hβ.symm
    change ContinuousOn (a ∘ fun t : ℝ ↦ α * t) (Set.Icc (1 : ℝ) 2)
    exact hconta.comp hscale hmaps
  have hinvOne : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc (1 : ℝ) 2) :=
    continuousOn_id.inv₀ (fun t ht ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  have hrightCont : ContinuousOn (fun t ↦ |g t| ^ 2 * t⁻¹)
      (Set.Icc (1 : ℝ) 2) := by
    change ContinuousOn ((fun t ↦ |g t| ^ 2) * fun t ↦ t⁻¹)
      (Set.Icc (1 : ℝ) 2)
    exact (hcontg.abs.pow 2).mul hinvOne
  have hrightInt : Integrable (fun t ↦ |g t| ^ 2 * t⁻¹)
      (volume.restrict (Set.Icc (1 : ℝ) 2)) := hrightCont.integrableOn_Icc
  have hFTC :
      (∫ t in Set.Icc α β, |a t| ^ 2 * t⁻¹) =
        ∫ t in Set.Icc (1 : ℝ) 2, |g t| ^ 2 * t⁻¹ := by
    rw [hβ]
    exact aux_leftBumpOne_logarithmic_setIntegral_rescale α hα a
  have hleftNonneg : 0 ≤ᵐ[volume.restrict (Set.Icc α β)]
      fun t ↦ |a t| ^ 2 * t⁻¹ := by
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (lt_of_lt_of_le hα ht.1).le)
  have hrightNonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (1 : ℝ) 2)]
      fun t ↦ |g t| ^ 2 * t⁻¹ := by
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one ht.1).le)
  have hleftOfReal := ofReal_integral_eq_lintegral_ofReal hleftInt hleftNonneg
  have hrightOfReal := ofReal_integral_eq_lintegral_ofReal hrightInt hrightNonneg
  have hweightMeas : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹)
      (volume.restrict (Set.Icc α β)) :=
    (measurable_inv.comp measurable_id).ennreal_ofReal.aemeasurable
  have hweightFinite : ∀ᵐ t : ℝ ∂volume.restrict (Set.Icc α β),
      ENNReal.ofReal t⁻¹ < ∞ :=
    ae_of_all _ fun _ ↦ lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
  have hleftDensity :
      (∫⁻ t, ‖a t‖ₑ ^ (2 : ℝ) ∂aux_logarithmicMeasure α β) =
        ∫⁻ t in Set.Icc α β, ENNReal.ofReal (|a t| ^ 2 * t⁻¹) := by
    unfold aux_logarithmicMeasure
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hweightMeas hweightFinite]
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    have htpos : 0 < t := lt_of_lt_of_le hα ht.1
    change ENNReal.ofReal t⁻¹ * ‖a t‖ₑ ^ (2 : ℝ) = _
    rw [show ‖a t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|a t| ^ 2) by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two]]
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    rw [ENNReal.ofReal_inv_of_pos htpos]
    ring
  have hrightEnorm :
      (∫⁻ t in Set.Icc (1 : ℝ) 2,
        ENNReal.ofReal (|g t| ^ 2 * t⁻¹)) =
      ∫⁻ t in Set.Icc (1 : ℝ) 2, ‖g t‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹ := by
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    rw [show ENNReal.ofReal (|g t| ^ 2) = ‖g t‖ₑ ^ (2 : ℝ) by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two]]
  change (∫⁻ t, ‖a t‖ₑ ^ (2 : ℝ)
      ∂aux_logarithmicMeasure α β) =
    ∫⁻ t in Set.Icc (1 : ℝ) 2, ‖g t‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹
  rw [hleftDensity, ← hleftOfReal, hFTC, hrightOfReal, hrightEnorm]
end Auto
