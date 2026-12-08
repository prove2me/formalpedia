-- Prove2me | solution 1 for Noba2018.Periodic.strictPositiveTiltedScore
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:15:05.981532+00:00
-- url     : https://prove2.me/submissions/324b98a7-6461-4a20-9c28-2d3bf84fb5a8

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

/-- The exponentially tilted positive tail strictly exceeds the endpoint
value when the scale is strictly increasing on nonnegative reserves. -/
theorem solution (W : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hW : StrictMonoOn W (Ici 0))
    (hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0)) :
    ∀ b ≥ 0, W b < θ*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (b+y)) := by
  intro b hb
  let H (y : ℝ) := Real.exp (-θ*y)*W (b+y)
  let ν := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  have hShift : IntegrableOn (fun y => Real.exp (-θ*(y+b))*W (y+b)) (Ioi 0) := by
    have hbI := hI.mono_set (Ioi_subset_Ioi hb)
    have hm : MeasurePreserving (fun y : ℝ => y+b) volume volume :=
      ⟨(continuous_id.add continuous_const).measurable,by rw [map_add_right_eq_self]⟩
    have he := (MeasurePreserving.integrableOn_comp_preimage
      hm (Homeomorph.addRight b).measurableEmbedding).2 hbI
    have hs : (fun y : ℝ => y+b) ⁻¹' Ioi b = Ioi 0 := by ext y; simp
    simpa only [hs, Function.comp_def] using he
  have hH : Integrable H ν := by
    have hh := hShift.const_mul (Real.exp (θ*b))
    have hF (y : ℝ) : Real.exp (θ*b)*(Real.exp (-θ*(y+b))*W (y+b)) = H y := by
      unfold H
      rw [← mul_assoc,← Real.exp_add,add_comm b y]
      congr 2
      ring
    simpa only [hF] using hh
  have hC : IntegrableOn (fun y => W b*Real.exp (-θ*y)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hθ).const_mul _
  have hE : (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)) = θ⁻¹ := by
    simpa only [mul_zero,Real.exp_zero,neg_div,div_neg,neg_neg,one_div] using
      integral_exp_mul_Ioi (neg_neg_of_pos hθ) (0:ℝ)
  have hp : ∀ᵐ y ∂ν, 0 < H y-W b*Real.exp (-θ*y) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
    have hy' : 0 < y := hy
    have hby : b < b+y := lt_add_of_pos_right _ hy'
    have Hpos := hW (mem_Ici.mpr hb) (mem_Ici.mpr (hb.trans hby.le)) hby
    unfold H
    nlinarith [mul_pos (Real.exp_pos (-θ*y)) (sub_pos.mpr Hpos)]
  have hi : 0 < ∫ y, (H y-W b*Real.exp (-θ*y)) ∂ν := by
    have hin : Integrable (fun y => H y-W b*Real.exp (-θ*y)) ν := hH.sub hC
    refine lt_of_le_of_ne (integral_nonneg_of_ae (hp.mono fun _ hy => hy.le)) ?_
    intro he
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ hy => hy.le) hin).mp he.symm
    have H : ∀ᵐ y ∂ν, False := by
      filter_upwards [hp,h0] with y hy hz
      exact hy.ne' hz
    have hu : ν univ = 0 := by simpa [ae_iff] using H
    have hu0 : ν univ = ⊤ := by simp [ν,Measure.restrict_apply,Real.volume_Ioi]
    rw [hu0] at hu
    exact ENNReal.top_ne_zero hu
  rw [integral_sub hH hC,integral_const_mul,show (∫ y, Real.exp (-θ*y) ∂ν) = θ⁻¹ from hE] at hi
  have hl := mul_pos hθ hi
  change 0 < θ*((∫ y in Ioi (0 : ℝ), H y)-W b*θ⁻¹) at hl
  rw [mul_sub,show θ*(W b*θ⁻¹) = W b by field_simp [hθ.ne']] at hl
  exact sub_pos.mp hl

