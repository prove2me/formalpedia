-- Prove2me | solution 1 for RefractedLevy2010.Bridges.translatedDownDensityExact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:35:09.248002+00:00
-- url     : https://prove2.me/submissions/03e8829e-6966-4cc4-95c9-4173e9a5dec0

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_99.hex_f4.Thm_RefractedLevy2010_Bridges_refractedKernelTranslation
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology Classical
noncomputable section

theorem solution (W V : ℝ → ℝ) (δ b x y r c : ℝ) (hWc : W c ≠ 0)
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0)) :
    let C := if b ≤ y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b
    let D := Real.exp (r*c)/W c*tailLaplace (deriv W) r (b+c)
    let H := w W V δ (b+c) (x+c) 0/W c
    downDensity W V δ (b+c) r (x+c) (y+c) =
      if 0 ≤ y+c then H/D*C-kernel W V δ b x y else 0 := by
  intro C D H
  by_cases hy0 : 0 ≤ y+c
  · rw [downDensity,if_pos hy0,if_pos hy0,(Bridges.refractedKernelTranslation W V δ b x y c).2]
    have hTail (hy : y ≤ b) :
        tailLaplace (fun z => deriv W (z-(y+c))) r (b+c) =
          Real.exp (-r*c)*tailLaplace (fun z => deriv W (z-y)) r b := by
      let G (z : ℝ) := deriv W (z-(y+c))
      have he : - (y+c)+(b+c) = b-y := by ring
      have hI' := hI.mono_set (Ioi_subset_Ioi (sub_nonneg.mpr hy))
      have hN := (Bridges.translateTailLaplace (deriv W) r (-(y+c)) (b+c) (by
        simpa only [he] using hI')).1
      have hG : IntegrableOn (fun z => Real.exp (-r*z)*G z) (Ioi (b+c)) := by
        convert hN using 1
        funext z
        dsimp [G]
        rw [sub_eq_neg_add]
      have h := (Bridges.translateTailLaplace G r c b (by simpa only [add_comm] using hG)).2
      have hK : (fun z => G (c+z)) = fun z => deriv W (z-y) := by
        funext z
        dsimp [G]
        rw [show c+z-(y+c) = z-y from by ring]
      rw [hK,add_comm c b] at h
      change tailLaplace (fun z => deriv W (z-y)) r b =
        Real.exp (r*c)*tailLaplace (fun z => deriv W (z-(y+c))) r (b+c) at h
      rw [h,← mul_assoc,← Real.exp_add,show -r*c+r*c=0 from by ring,Real.exp_zero,one_mul]
    have hC : (if b+c ≤ y+c then Real.exp (-r*(y+c))/δ else
        tailLaplace (fun z => deriv W (z-(y+c))) r (b+c)) = Real.exp (-r*c)*C := by
      by_cases hy : b ≤ y
      · simp only [add_le_add_iff_right,if_pos hy,C,← mul_div_assoc,← Real.exp_add]
        congr 2
        ring
      · simp only [add_le_add_iff_right,if_neg hy,C,hTail (le_of_not_ge hy)]
    rw [hC]
    congr 1
    dsimp [D,H]
    rw [show Real.exp (-r*c) = (Real.exp (r*c))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
    simp only [div_mul_eq_mul_div,div_div_eq_mul_div,div_eq_mul_inv,
      inv_inv, mul_assoc]
    field_simp [hWc,(Real.exp_pos _).ne']
    <;> ring
  · simp [downDensity,hy0]
