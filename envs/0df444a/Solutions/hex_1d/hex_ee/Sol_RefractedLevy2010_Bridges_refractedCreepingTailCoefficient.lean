-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedCreepingTailCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:06:34.480927+00:00
-- url     : https://prove2.me/submissions/6541d89d-8481-43a8-95d8-42852f42f9a9

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_d7.hex_3c.Thm_RefractedLevy2010_Bridges_positiveScaleShiftLaplace

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬(X.BoundedVariation ∧ X.drift≤0))
    (δ q r b y : ℝ) (hδ : 0<δ) (hq : 0≤q) (hr : 0<r) (hb : 0≤b) (hy : 0≤y)
    (hyb : y≠b) (hψ : X.ψ r-q=δ*r)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    let C := if b≤y then Real.exp (-r*y)/δ
      else tailLaplace (fun z => deriv W (z-y)) r b
    C = r*tailLaplace (fun z => W (z-y)) r b-Real.exp (-r*b)*W (b-y) := by
  intro C
  have hQ : q < X.ψ r := by linarith [mul_pos hδ hr]
  have hI : IntegrableOn (fun z => Real.exp (-r*z)*W z) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 r hr.le hQ).1
  have hL : tailLaplace W r 0 = (δ*r)⁻¹ := by
    simpa only [tailLaplace,neg_mul,hψ] using (hW.2.2.2.2 r hr.le hQ).2
  let T (z : ℝ) := W (z-y)
  have e (f : ℝ → ℝ) : (fun z=>f (-y+z))=(fun z=>f (z-y)) := by funext z; congr 1; ring
  by_cases H : b ≤ y
  · have H' : b < y := lt_of_le_of_ne H hyb.symm
    have ht : tailLaplace T r b=tailLaplace T r 0 := by
      unfold tailLaplace
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hb)
      intro z hz
      have hzb : z≤b := le_of_not_gt hz.2
      dsimp only [T]
      rw [hW.1 _ (sub_neg.mpr (hzb.trans_lt H')),mul_zero]
    have hPhase := (Bridges.positiveScaleShiftLaplace W hW.1 r y hy hI).2
    change C = r*tailLaplace T r b-Real.exp (-r*b)*W (b-y)
    rw [show C=Real.exp (-r*y)/δ from if_pos H, ht,hPhase,hL,hW.1 _ (sub_neg.mpr H'),mul_zero,sub_zero]
    field_simp <;> ring
  · have hby : 0≤b-y := sub_nonneg.mpr (le_of_not_ge H)
    have hv := hI.mono_set (Ioi_subset_Ioi hby)
    have hD := Bridges.scaleDerivativeTailFormula X hX q hq W hW (b-y) r hby hr hv
    obtain ⟨_,ht⟩ := Bridges.translateTailLaplace W r (-y) b
      (by simpa only [sub_eq_add_neg,add_comm] using hv)
    obtain ⟨_,hd⟩ := Bridges.translateTailLaplace (deriv W) r (-y) b
      (by simpa only [sub_eq_add_neg,add_comm] using hD.1)
    rw [e W,show -y+b=b-y by ring] at ht
    rw [e (deriv W),show -y+b=b-y by ring] at hd
    rw [show C=tailLaplace (fun z => deriv W (z-y)) r b from if_neg H,hd,ht,hD.2]
    have hh : Real.exp (r*(-y))*Real.exp (-r*(b-y))=Real.exp (-r*b) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith only [show Real.exp (r * -y)*(r*tailLaplace W r (b-y)-Real.exp (-r*(b-y))*W (b-y))=
      r*(Real.exp (r * -y)*tailLaplace W r (b-y))-(Real.exp (r * -y)*Real.exp (-r*(b-y)))*W (b-y) by ring,
      congrArg (fun p => p*W (b-y)) hh]
