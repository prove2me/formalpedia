-- Prove2me | solution 1 for LowRandomnessDP.KNorm.theorem_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:55:51.749656+00:00
-- url     : https://prove2.me/submissions/6359fe5a-9789-442f-9f66-e93098eb325c

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace LRDP_PRV

open LowRandomnessDP.KNorm

theorem gibbs_prob {ι O : Type} [MeasurableSpace O] (ε : ℝ) (s : ι → ℝ) (out : ι → O)
    (h : Normalizable ε s) : IsProbabilityMeasure (gibbsMeasure ε s out) := by
  constructor
  unfold gibbsMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  unfold gibbsMass
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel h.1.ne' h.2.ne

theorem weight_le {ι : Type} (ε : ℝ) (hε : 0 < ε) (s t : ι → ℝ) (i : ι)
    (h : |s i - t i| ≤ 1) :
    gibbsWeight ε s i ≤ ENNReal.ofReal (Real.exp (ε / 2)) * gibbsWeight ε t i := by
  unfold gibbsWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h1 := (abs_le.mp h).1
  nlinarith

theorem mass_le {ι : Type} (ε : ℝ) (hε : 0 < ε) (s t : ι → ℝ)
    (hs : Normalizable ε s) (ht : Normalizable ε t)
    (h : ∀ i, |s i - t i| ≤ 1) (i : ι) :
    gibbsMass ε s i ≤ ENNReal.ofReal (Real.exp ε) * gibbsMass ε t i := by
  set a := ENNReal.ofReal (Real.exp (ε / 2)) with ha
  have hZ : normalizer ε t ≤ a * normalizer ε s := by
    unfold normalizer
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum (fun j => weight_le ε hε t s j ?_)
    rw [abs_sub_comm]; exact h j
  have hw := weight_le ε hε s t i (h i)
  have haa : ENNReal.ofReal (Real.exp ε) = a * a := by
    rw [ha, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  rw [haa]
  unfold gibbsMass
  rw [ENNReal.div_le_iff hs.1.ne' hs.2.ne]
  calc gibbsWeight ε s i ≤ a * gibbsWeight ε t i := hw
    _ = a * (gibbsWeight ε t i / normalizer ε t * normalizer ε t) := by
        rw [ENNReal.div_mul_cancel ht.1.ne' ht.2.ne]
    _ ≤ a * (gibbsWeight ε t i / normalizer ε t * (a * normalizer ε s)) := by gcongr
    _ = a * a * (gibbsWeight ε t i / normalizer ε t) * normalizer ε s := by ring

theorem gibbs_dp {ι O : Type} [MeasurableSpace O] (ε : ℝ) (hε : 0 < ε) (s t : ι → ℝ)
    (out : ι → O) (hs : Normalizable ε s) (ht : Normalizable ε t)
    (h : ∀ i, |s i - t i| ≤ 1) (E : Set O) (hE : MeasurableSet E) :
    gibbsMeasure ε s out E ≤ ENNReal.ofReal (Real.exp ε) * gibbsMeasure ε t out E := by
  unfold gibbsMeasure
  rw [Measure.sum_apply _ hE, Measure.sum_apply _ hE, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun i => ?_)
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  gcongr
  exact mass_le ε hε s t hs ht h i

end LRDP_PRV

open LowRandomnessDP.KNorm

theorem solution {D ι O : Type} [Countable ι] [MeasurableSpace O]
    (adj : D → D → Prop) (hadj : Std.Symm adj) (ε : ℝ) (hε : 0 < ε)
    (score : D → ι → ℝ) (out : ι → O)
    (hsens : ∀ x y, adj x y → ∀ i, |score x i - score y i| ≤ 1)
    (hnorm : ∀ x, Normalizable ε (score x)) :
    (∀ x, IsProbabilityMeasure (gibbsMeasure ε (score x) out)) ∧
    PureDP adj ε (fun x => gibbsMeasure ε (score x) out) := by
  refine ⟨fun x => LRDP_PRV.gibbs_prob ε (score x) out (hnorm x), ?_⟩
  intro x y hxy E hE
  exact LRDP_PRV.gibbs_dp ε hε (score x) (score y) out (hnorm x) (hnorm y) (hsens x y hxy) E hE
