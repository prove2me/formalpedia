-- Prove2me | solution 1 for Kyprianou.Ch07.integratedFriendlyBoundsFromSpectralProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T09:12:34.035113+00:00
-- url     : https://prove2.me/submissions/750cbd60-d0cb-4bda-b434-ab87030c2e7f

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Theorems.hex_3a.hex_d4.Thm_Kyprianou_Ch07_positiveJumpFirstSecondTailCharacteristicTransformsV1
import Theorems.hex_f3.hex_ee.Thm_Kyprianou_Ch07_reflectedDensityCharacteristicTransformV1
import Theorems.hex_fb.hex_d6.Thm_Kyprianou_Ch07_finiteDensityFactorProductIdentifiesConvolutionV1
import Theorems.hex_f7.hex_a1.Thm_Kyprianou_Ch07_integratedFriendlyBoundsFromDensityIdentityV1

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

private noncomputable def ftail (M : Measure ℝ) (x : ℝ) : ENNReal :=
  if 0 < x then M (Ioi x) else 0
private noncomputable def stail (M : Measure ℝ) (x : ℝ) : ENNReal :=
  if 0 < x then ∫⁻ z, ENNReal.ofReal (z-x) ∂M else 0

private theorem measurable_ftail (M : Measure ℝ) : Measurable (ftail M) := by
  have h : Antitone (fun x : ℝ => M (Ioi x)) := fun _ _ h => measure_mono (Ioi_subset_Ioi h)
  exact Measurable.ite measurableSet_Ioi h.measurable measurable_const

private theorem measurable_stail (M : Measure ℝ) : Measurable (stail M) := by
  have h : Antitone (fun x : ℝ => ∫⁻ z, ENNReal.ofReal (z-x) ∂M) :=
    fun _ _ h => lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (sub_le_sub_left h _)
  exact Measurable.ite measurableSet_Ioi h.measurable measurable_const

private theorem densityMass (F : ℝ → ENNReal) :
    (volume.withDensity F) univ = ∫⁻ x, F x ∂volume := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

private theorem charFun_add_finite (A B : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B]
    (θ : ℝ) : charFun (A+B) θ = charFun A θ + charFun B θ := by
  let f (x : ℝ) := Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)
  have hi (M : Measure ℝ) [IsFiniteMeasure M] : Integrable f M := by
    apply Integrable.mono' (integrable_const (1:ℝ))
    · exact (show Measurable f by unfold f; fun_prop).aestronglyMeasurable
    · exact ae_of_all _ fun x => by
        rw [show ‖f x‖ = 1 by
          unfold f
          rw [Complex.norm_exp]
          simp [Complex.mul_re,Complex.mul_im]]
  simp only [charFun_apply_real]
  exact integral_add_measure (hi A) (hi B)

theorem _root_.solution
    (ν μ A B : Measure ℝ) [SFinite ν] [SFinite μ] [SFinite A] [SFinite B]
    (e : NNReal)
    (hν : ν (Iic 0) = 0) (hμ : μ (Iic 0) = 0)
    (hA : A (Iic 0) = 0) (hB : B (Iic 0) = 0)
    (mν : (∫⁻ z, ENNReal.ofReal (max z 0) ∂ν) < ⊤)
    (mμ : (∫⁻ z, ENNReal.ofReal (max z 0) ∂μ) < ⊤)
    (mA : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂A) < ⊤)
    (mB : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂B) < ⊤)
    (hWH : ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (∫ z, (1-Complex.exp (c*(z:ℂ))) ∂ν) *
        (((e:ℝ):ℂ)*c + ∫ z, (1-Complex.exp (-c*(z:ℂ))) ∂μ) =
      -((∫ z, (Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)) ∂A) +
        (∫ z, (Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ)) ∂B))) :
    ∀ x : ℝ, 0 < x →
      (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume) ≤
        (∫⁻ z, ENNReal.ofReal (z-x) ∂A) ∧
      (∫⁻ z, ENNReal.ofReal (z-x) ∂B) =
        (∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume) := by
  let F := ftail ν
  let G (x : ℝ) := ftail μ (-x)
  let H (x : ℝ) := stail A x + stail B (-x)
  have hmF : Measurable F := measurable_ftail ν
  have hmG : Measurable G := (measurable_ftail μ).comp measurable_neg
  have hmA := measurable_stail A
  have hmB := (measurable_stail B).comp measurable_neg
  have hmH : Measurable H := hmA.add hmB
  obtain ⟨fν,tν⟩ := positiveJumpFirstSecondTailCharacteristicTransformsV1 ν hν false mν
  obtain ⟨fμ,tμ⟩ := positiveJumpFirstSecondTailCharacteristicTransformsV1 μ hμ false mμ
  obtain ⟨fA,tA⟩ := positiveJumpFirstSecondTailCharacteristicTransformsV1 A hA true mA
  obtain ⟨fB,tB⟩ := positiveJumpFirstSecondTailCharacteristicTransformsV1 B hB true mB
  change (volume.withDensity F) univ < ⊤ at fν
  change (volume.withDensity (ftail μ)) univ < ⊤ at fμ
  change (volume.withDensity (stail A)) univ < ⊤ at fA
  change (volume.withDensity (stail B)) univ < ⊤ at fB
  obtain ⟨rG,cG⟩ := reflectedDensityCharacteristicTransformV1 (ftail μ) (measurable_ftail μ)
  obtain ⟨rB,cB⟩ := reflectedDensityCharacteristicTransformV1 (stail B) (measurable_stail B)
  have fG : (volume.withDensity G) univ < ⊤ := by
    rw [show volume.withDensity G = _ from rG.symm,Measure.map_apply measurable_neg MeasurableSet.univ]
    simpa using fμ
  have fBr : (volume.withDensity (fun x => stail B (-x))) univ < ⊤ := by
    rw [← rB,Measure.map_apply measurable_neg MeasurableSet.univ]
    simpa using fB
  letI : IsFiniteMeasure (volume.withDensity (stail A)) := ⟨fA⟩
  letI : IsFiniteMeasure (volume.withDensity (fun x => stail B (-x))) := ⟨fBr⟩
  have hsH : volume.withDensity H =
      volume.withDensity (stail A) + volume.withDensity (fun x => stail B (-x)) :=
    withDensity_add_left hmA _
  have fH : (volume.withDensity H) univ < ⊤ := by
    rw [hsH,Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨fA,fBr⟩
  have ht (θ : ℝ) (hne : θ ≠ 0) : charFun (volume.withDensity H) θ =
      charFun (volume.withDensity F) θ * (((e:ℝ):ℂ) + charFun (volume.withDensity G) θ) := by
    let c := (θ:ℂ)*Complex.I
    let f := charFun (volume.withDensity F) θ
    let g := charFun (volume.withDensity G) θ
    let a := charFun (volume.withDensity (stail A)) θ
    let b := charFun (volume.withDensity (fun x => stail B (-x))) θ
    have eqF : c*f = ∫ z, (Complex.exp (c*(z:ℂ))-1) ∂ν := tν θ
    have eqG : -c*g = ∫ z, (Complex.exp (-c*(z:ℂ))-1) ∂μ := by
      dsimp only [g,G]
      rw [cG θ]
      simpa only [c,Complex.ofReal_neg,neg_mul] using (show
        ((((-θ):ℝ):ℂ)*Complex.I) * charFun (volume.withDensity (ftail μ)) (-θ) =
          ∫ z, (Complex.exp (((((-θ):ℝ):ℂ)*Complex.I)*(z:ℂ))-1) ∂μ from tμ (-θ))
    have eqA : c^2*a = ∫ z, (Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)) ∂A := tA θ
    have eqB : c^2*b = ∫ z, (Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ)) ∂B := by
      dsimp only [b]
      rw [cB θ]
      simpa only [c,Complex.ofReal_neg,neg_mul,neg_sq,sub_neg_eq_add] using (show
        ((((-θ):ℝ):ℂ)*Complex.I)^2 * charFun (volume.withDensity (stail B)) (-θ) =
          ∫ z, (Complex.exp (((((-θ):ℝ):ℂ)*Complex.I)*(z:ℂ))-1-
            ((((-θ):ℝ):ℂ)*Complex.I)*(z:ℂ)) ∂B from tB (-θ))
    have eu : (∫ z, (1-Complex.exp (c*(z:ℂ))) ∂ν) = -(c*f) := by
      rw [eqF,← integral_neg]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring
    have ed : (∫ z, (1-Complex.exp (-c*(z:ℂ))) ∂μ) = c*g := by
      calc
        _ = -(∫ z, (Complex.exp (-c*(z:ℂ))-1) ∂μ) := by
          rw [← integral_neg]
          apply integral_congr_ae
          exact ae_of_all _ fun _ => by ring
        _ = -(-c*g) := by rw [eqG]
        _ = _ := by ring
    have hp := hWH θ
    change (∫ z, (1-Complex.exp (c*(z:ℂ))) ∂ν) *
      (((e:ℝ):ℂ)*c + ∫ z, (1-Complex.exp (-c*(z:ℂ))) ∂μ) =
      -((∫ z, (Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)) ∂A) +
        (∫ z, (Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ)) ∂B)) at hp
    rw [eu,ed,← eqA,← eqB] at hp
    rw [hsH,charFun_add_finite]
    change a+b = f*(((e:ℝ):ℂ)+g)
    have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hne) Complex.I_ne_zero
    apply mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hc))
    linear_combination -hp
  have ha := finiteDensityFactorProductIdentifiesConvolutionV1 F G H hmF hmG hmH
    ((densityMass F) ▸ fν) ((densityMass G) ▸ fG) ((densityMass H) ▸ fH) e ht
  apply integratedFriendlyBoundsFromDensityIdentityV1 ν μ A B e
  dsimp only [H,F,G] at ha
  unfold ftail stail at ha
  filter_upwards [ha] with x hx
  simpa only [sub_neg_eq_add] using hx

end Kyprianou.Ch07
