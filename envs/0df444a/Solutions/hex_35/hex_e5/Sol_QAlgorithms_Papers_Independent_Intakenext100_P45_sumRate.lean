-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P45.sumRate
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:09:55.091126+00:00
-- url     : https://prove2.me/submissions/88111e74-2c49-47c5-a518-1eba812e4f1d

import Definitions.hex_85.hex_8e.Def_QAlgorithms_Papers_Independent_Intakenext100_P45
import Mathlib.Tactic

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P45

open QAlgorithms Filter

open scoped Matrix ComplexConjugate ComplexOrder ENNReal BigOperators Topology

open QAlgorithms.Papers.Independent.Information100.P07
  (support positivePart positiveProjection IsProjection)

open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

open QAlgorithms.Papers.Independent.Information100.P60 (Mat copies)

open QAlgorithms.Papers.Independent.Dependency50.P28 (logNonnegativeExtended relativeEntropy)

open QAlgorithms.Papers.Independent.Claimed50.P15 (positiveMatrixRpow)

attribute [local instance] Classical.propDecidable Classical.decEq

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- arXiv:0708.4282v1, PDF p.28: Lemma 7, rate of a sum. -/
theorem _root_.solution (x y : ℕ → ℝ) (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k)
    (xr yr : EReal) (hrx : HasRate x xr) (hry : HasRate y yr) :
    HasRate (fun k => x k+y k) (min xr yr)  := by
  unfold HasRate at *
  set u : ℕ → ℝ := fun k => -(Real.log (x k)) / ((k+1 : ℕ) : ℝ) with hu
  set v : ℕ → ℝ := fun k => -(Real.log (y k)) / ((k+1 : ℕ) : ℝ) with hv
  have rt : ∀ a : ℝ, 0 < a → ∀ k, rateTerm a k = ((-(Real.log a) / ((k+1 : ℕ) : ℝ) : ℝ) : EReal) := by
    intro a ha k
    unfold rateTerm logNonnegativeExtended
    rw [if_pos ha, ← EReal.coe_neg, ← EReal.coe_mul]
    congr 1; ring
  have ex : (fun k => rateTerm (x k) k) = fun k => (u k : EReal) := funext fun k => rt _ (hx k) k
  have ey : (fun k => rateTerm (y k) k) = fun k => (v k : EReal) := funext fun k => rt _ (hy k) k
  have es : (fun k => rateTerm (x k + y k) k)
      = fun k => ((-(Real.log (x k + y k)) / ((k+1 : ℕ) : ℝ) : ℝ) : EReal) :=
    funext fun k => rt _ (add_pos (hx k) (hy k)) k
  rw [ex] at hrx; rw [ey] at hry; rw [es]
  have hmin : Tendsto (fun k => min (u k : EReal) (v k : EReal)) atTop (nhds (min xr yr)) := hrx.min hry
  set c : ℕ → ℝ := fun k => -(Real.log 2) / ((k+1 : ℕ) : ℝ) with hc
  have hc0 : Tendsto c atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-(Real.log 2))
    rw [mul_zero] at h1
    refine h1.congr fun k => ?_
    simp only [hc]; push_cast; ring
  have hlow : Tendsto (fun k => min (u k : EReal) (v k : EReal) + (c k : EReal)) atTop (nhds (min xr yr)) := by
    have hce : Tendsto (fun k => (c k : EReal)) atTop (nhds ((0:ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr hc0
    have hadd : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) (min xr yr, ((0:ℝ):EReal)) :=
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    have := hadd.tendsto.comp (hmin.prodMk_nhds hce)
    simpa [Function.comp_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hmin (fun k => ?_) (fun k => ?_)
  · show min (u k : EReal) (v k : EReal) + (c k : EReal) ≤ _
    rw [← EReal.coe_strictMono.monotone.map_min, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hn : (0:ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
    simp only [hu, hv, hc]
    rw [min_div_div_right hn.le, ← add_div, div_le_div_iff_of_pos_right hn]
    have hxy : Real.log (x k + y k) ≤ Real.log 2 + max (Real.log (x k)) (Real.log (y k)) := by
      rcases le_total (x k) (y k) with h | h
      · have : Real.log (x k + y k) ≤ Real.log (2 * y k) :=
          Real.log_le_log (add_pos (hx k) (hy k)) (by linarith)
        rw [Real.log_mul two_ne_zero (hy k).ne'] at this
        linarith [le_max_right (Real.log (x k)) (Real.log (y k))]
      · have : Real.log (x k + y k) ≤ Real.log (2 * x k) :=
          Real.log_le_log (add_pos (hx k) (hy k)) (by linarith)
        rw [Real.log_mul two_ne_zero (hx k).ne'] at this
        linarith [le_max_left (Real.log (x k)) (Real.log (y k))]
    rw [min_neg_neg]; linarith
  · show _ ≤ min (u k : EReal) (v k : EReal)
    rw [← EReal.coe_strictMono.monotone.map_min, EReal.coe_le_coe_iff]
    have hn : (0:ℝ) ≤ ((k+1 : ℕ) : ℝ) := by positivity
    refine le_min ?_ ?_
    · exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (hx k) (by linarith [hy k]))) hn
    · exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (hy k) (by linarith [hx k]))) hn


end QAlgorithms.Papers.Independent.Intakenext100.P45

end

