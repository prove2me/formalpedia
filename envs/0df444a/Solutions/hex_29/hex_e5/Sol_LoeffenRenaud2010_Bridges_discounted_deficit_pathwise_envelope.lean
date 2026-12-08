-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.discounted_deficit_pathwise_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:48:02.557901+00:00
-- url     : https://prove2.me/submissions/d093e13c-b9b8-4c0c-a795-733b929394f9

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem atomBound {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (A : Set α)
    (j : α → β) (hj : Measurable j) (g : β → ℝ≥0∞) (hg : Measurable g)
    (t : α) (ht : t ∈ A) :
    g (j t) ≤ ∫⁻ y, g y ∂((Measure.count.restrict A).map j) := by
  rw [lintegral_map hg hj]
  have hle : ({t} : Set α) ⊆ A := singleton_subset_iff.mpr ht
  have H := Measure.restrict_mono hle (le_refl (Measure.count : Measure α))
  have hsingle : (Measure.count : Measure α).restrict {t} = Measure.dirac t := by
    rw [Measure.restrict_singleton, Measure.count_singleton, one_smul]
  rw [hsingle] at H
  exact (lintegral_dirac' t (hg.comp hj)).symm.le.trans (lintegral_mono' H le_rfl)

theorem solution (J : ℝ≥0 → ℝ) (hJ : Measurable J)
    (a : ℝ) (ha : 0 ≤ a) (t : ℝ≥0) (ht : 0 < t)
    (d : ℝ) (hd : 0 ≤ d) (hdJ : d ≤ -J t)
    (B : ℝ≥0∞)
    (hB : B = ∫⁻ p, ((Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2) *
        ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ)))
      ∂((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ J s ≠ 0}).map (fun s => (s,J s))))
    (hfin : B ≠ ⊤) :
    Real.exp (-(2*a) * (t : ℝ)) * d ≤
      Real.exp (-a * (t : ℝ)) * (1+B.toReal) := by
  let e := Real.exp (-a * (t : ℝ))
  have he : 0 < e := Real.exp_pos _
  have heu : e ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) t.2)
  have hee : Real.exp (-(2*a) * (t : ℝ)) = e*e := by
    rw [show -(2*a) * (t : ℝ) = (-a * (t : ℝ)) + (-a * (t : ℝ)) by ring, Real.exp_add]
  rw [hee,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he.le
  by_cases h : J t ≤ -1
  · let g (p : ℝ≥0 × ℝ) := ((Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2) *
        ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ)))
    have hg : Measurable g :=
      ((measurable_id.neg.ennreal_ofReal.indicator measurableSet_Iic).comp measurable_snd).mul
      ((Real.continuous_exp.measurable.comp
        (measurable_coe_nnreal_real.const_mul (-a))).ennreal_ofReal.comp measurable_fst)
    have H := atomBound {s : ℝ≥0 | 0 < s ∧ J s ≠ 0} (fun s => (s,J s)) (measurable_id.prodMk hJ) g hg t
      ⟨ht,by linarith⟩
    rw [← hB] at H
    change (Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) (J t) * ENNReal.ofReal e ≤ B at H
    rw [Set.indicator_of_mem (show J t ∈ Iic (-1 : ℝ) from h), ← ENNReal.ofReal_mul (by linarith : 0 ≤ -J t)] at H
    have H' := ENNReal.toReal_mono hfin H
    rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) he.le)] at H'
    calc
      e*d ≤ (-J t)*e := by rw [mul_comm e d]; exact mul_le_mul_of_nonneg_right hdJ he.le
      _ ≤ B.toReal := H'
      _ ≤ _ := by linarith
  · have hd1 : d ≤ 1 := by linarith
    calc
      e*d ≤ 1*d := mul_le_mul_of_nonneg_right heu hd
      _ ≤ 1 := by simpa using hd1
      _ ≤ _ := by linarith [ENNReal.toReal_nonneg (a := B)]
