-- Prove2me | solution 1 for CryptoMiningMFG.clock_count_exponential_identity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:46:19.484489+00:00
-- url     : https://prove2.me/submissions/a89481ad-cbad-4038-802f-be6e2094ac55
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_19.hex_c5.Thm_CryptoMiningMFG_adaptive_clock_product_mean_one
import Theorems.hex_0f.hex_6f.Thm_CryptoMiningMFG_reward_history_clock_thresholds
import Definitions.hex_4f.hex_fb.Def_CryptoMiningMFG_RewardProcess

open MeasureTheory ProbabilityTheory Set CryptoMiningMFG
open scoped ENNReal

private noncomputable def weight (z h e : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if e ≤ h then z * Real.exp ((1-z)*e) else Real.exp ((1-z)*h))

private theorem measurable_weight (z : ℝ) : Measurable (fun p : ℝ × ℝ => weight z p.1 p.2) := by
  unfold weight
  apply ENNReal.measurable_ofReal.comp
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by fun_prop) (by fun_prop)

theorem solution (P : CryptoMiningMFG.Model)
    (b : ℝ) (_hb : 0 < b) (t : ℝ) (_ht : t ∈ Set.Icc P.t0 P.T)
    (u : CryptoMiningMFG.Control) (θ : ℝ) (_hθ : 0 < θ) :
    (∫⁻ E, ENNReal.ofReal (Real.exp
      (-θ * (((u.rewardCount P (fun _ => b) t E P.T).toNat : ℕ) : ℝ)
       + (1 - Real.exp (-θ)) *
         (∫⁻ s in Set.Ioc t P.T, ENNReal.ofReal
           (P.K * u.rateAt P (fun _ => b) t E s /
             (u.rateAt P (fun _ => b) t E s + P.M * b))).toReal))
      ∂CryptoMiningMFG.clockLaw) = 1 := by
  classical
  let _ : IsProbabilityMeasure clockLaw := inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi fun _ : ℕ => expMeasure 1))
  obtain ⟨h,mh,hn,hpath⟩ := CryptoMiningMFG.reward_history_clock_thresholds P b _hb t _ht u
  let z := Real.exp (-θ)
  let threshold (j : ℕ) (E : ℕ → ℝ) := h j (fun i => E i.val)
  let mass (N : ℕ) (E : ℕ → ℝ) := ∑ j ∈ Finset.range N, min (E j) (threshold j E)
  let hits (N : ℕ) (E : ℕ → ℝ) := ∑ j ∈ Finset.range N, (if E j ≤ threshold j E then 1 else 0 : ℕ)
  let product (N : ℕ) (E : ℕ → ℝ) := ∏ j ∈ Finset.range N, weight z (threshold j E) (E j)
  let terminal (E : ℕ → ℝ) := ENNReal.ofReal (Real.exp
      (-θ * ((u.rewardCount P (fun _ => b) t E P.T).toNat : ℝ)
       + (1-z) * (∫⁻ s in Ioc t P.T, ENNReal.ofReal (P.K * u.rateAt P (fun _ => b) t E s /
                (u.rateAt P (fun _ => b) t E s + P.M * b))).toReal))
  have mprod (N : ℕ) : Measurable (product N) := by
    apply Finset.measurable_prod
    intro j _
    exact (measurable_weight z).comp (((mh j).comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))).prodMk (measurable_pi_apply j))
  have form (N : ℕ) (E : ℕ → ℝ) : product N E =
      ENNReal.ofReal (Real.exp (-θ * (hits N E : ℝ) + (1-z)*mass N E)) := by
    induction N with
    | zero => simp [product,hits,mass]
    | succ n ih =>
      simp only [product,Finset.prod_range_succ] at ih ⊢
      rw [ih]
      by_cases he : E n ≤ threshold n E
      · simp only [hits,mass,Finset.sum_range_succ,he,if_true,min_eq_left he,Nat.cast_add,Nat.cast_one,weight]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        change ENNReal.ofReal (Real.exp _ * (Real.exp (-θ) * Real.exp _)) = _
        rw [← Real.exp_add,← Real.exp_add]
        congr 2
        ring
      · simp only [hits,mass,Finset.sum_range_succ,he,if_false,min_eq_right (le_of_not_ge he),add_zero,weight]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
        congr 2
        ring
  let cap := ENNReal.ofReal (Real.exp ((1-z)*(P.K*(P.T-t))))
  have bound (N : ℕ) : product N ≤ᵐ[clockLaw] (fun _ => cap) := by
    filter_upwards [hpath] with E hE
    rw [form]
    apply ENNReal.ofReal_le_ofReal ∘ Real.exp_le_exp.mpr
    have hz : 0 ≤ 1-z := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hE.1 N) hz)
  have tends : ∀ᵐ E ∂clockLaw, Filter.Tendsto (fun N => product N E) Filter.atTop (nhds (terminal E)) := by
    filter_upwards [hpath] with E hE
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hE.2] with N hN
    rw [form]
    change hits N E = _ ∧ mass N E = _ at hN
    rw [hN.1,hN.2]
  have total (N : ℕ) : (∫⁻ E, product N E ∂clockLaw) = 1 :=
    CryptoMiningMFG.adaptive_clock_product_mean_one z (Real.exp_pos _) h mh hn N
  have limit := tendsto_lintegral_of_dominated_convergence (fun _ => cap) mprod bound
    (by simp [cap]) tends
  simp only [total] at limit
  exact (tendsto_nhds_unique tendsto_const_nhds limit).symm
