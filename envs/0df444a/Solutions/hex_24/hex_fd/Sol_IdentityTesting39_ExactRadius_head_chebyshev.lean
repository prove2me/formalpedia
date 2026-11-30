-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.head_chebyshev
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:58:10.564203+00:00
-- url     : https://prove2.me/submissions/c719235c-39aa-4307-b38e-724371fa0432

import Definitions.hex_fc.hex_0f.Def_IdentityTesting39_ExactRadius_HeadLaws

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace HMcheb
open IdentityTesting39.ExactRadius

lemma tp_isProb (lo hi p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointLaw lo hi p) := by
  constructor
  simp only [twoPointLaw, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hp0]
  simp

lemma tp_integral (lo hi p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → ℝ) :
    ∫ u, f u ∂(twoPointLaw lo hi p) = (1-p) * f lo + p * f hi := by
  unfold twoPointLaw
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  · simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - p)]
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma tp_ae (lo hi p : ℝ) : ∀ᵐ u ∂(twoPointLaw lo hi p), u = lo ∨ u = hi := by
  unfold twoPointLaw
  rw [ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; simp [Filter.eventually_pure]) _
  · exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; simp [Filter.eventually_pure]) _

lemma tp_memLp (lo hi p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : ℝ → ℝ) (hg : Measurable g) :
    MemLp g 2 (twoPointLaw lo hi p) := by
  have := tp_isProb lo hi p hp0 hp1
  refine MemLp.of_bound hg.aestronglyMeasurable (|g lo| + |g hi|) ?_
  filter_upwards [tp_ae lo hi p] with u hu
  rcases hu with rfl | rfl
  · simp [Real.norm_eq_abs]
  · simp [Real.norm_eq_abs]

lemma tp_variance (lo hi p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : ℝ → ℝ) (hg : Measurable g) :
    variance g (twoPointLaw lo hi p) = p*(1-p)*(g hi - g lo)^2 := by
  rw [variance_eq_integral hg.aemeasurable, tp_integral lo hi p hp0 hp1,
    tp_integral lo hi p hp0 hp1]
  ring

end HMcheb

namespace IdentityTesting39.ExactRadius
open HMcheb

theorem head_chebyshev_aux {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι)
    (lo hi p : ι → ℝ) (hp : ∀ i, i ≠ i₀ → 0 ≤ p i ∧ p i ≤ 1)
    (hgap : ε < ∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i)) :
    (Measure.pi (fun i => if i = i₀ then Measure.dirac 0 else twoPointLaw (lo i) (hi i) (p i))
      {U | ∑ i ∈ Finset.univ.erase i₀, max (U i - q i) 0 ≤ ε}).toReal ≤
      (∑ i ∈ Finset.univ.erase i₀, tpExcessVar (q i) (lo i) (hi i) (p i)) /
        (∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i) - ε)^2 := by
  set μ : ι → Measure ℝ := fun i => if i = i₀ then Measure.dirac 0 else twoPointLaw (lo i) (hi i) (p i)
    with hμdef
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i
    by_cases h : i = i₀
    · simp only [hμdef, h, if_true]; infer_instance
    · simp only [hμdef, h, if_false]; exact tp_isProb _ _ _ (hp i h).1 (hp i h).2
  set X : ι → ℝ → ℝ := fun i u => if i = i₀ then 0 else max (u - q i) 0 with hXdef
  have hXm : ∀ i, Measurable (X i) := by
    intro i; by_cases h : i = i₀
    · simp only [hXdef, h, if_true]; exact measurable_const
    · simp only [hXdef, h, if_false]; fun_prop
  have hmem : ∀ i, MemLp (X i) 2 (μ i) := by
    intro i; by_cases h : i = i₀
    · simp only [hXdef, hμdef, h, if_true]; exact memLp_const 0
    · simp only [hμdef, h, if_false]; exact tp_memLp _ _ _ (hp i h).1 (hp i h).2 _ (hXm i)
  set Y : (ι → ℝ) → ℝ := ∑ i, fun ω => X i (ω i) with hYdef
  have hYeval : ∀ U : ι → ℝ, Y U = ∑ i ∈ Finset.univ.erase i₀, max (U i - q i) 0 := by
    intro U
    rw [hYdef, Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [hXdef, if_true, zero_add]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  have hvar : variance Y (Measure.pi μ) =
      ∑ i ∈ Finset.univ.erase i₀, tpExcessVar (q i) (lo i) (hi i) (p i) := by
    rw [hYdef, variance_sum_pi hmem, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [hXdef, hμdef, if_true]
    rw [variance_dirac, zero_add]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have h := Finset.ne_of_mem_erase hi
    simp only [h, if_false]
    rw [tp_variance _ _ _ (hp i h).1 (hp i h).2 _ (by fun_prop)]
    simp [tpExcessVar]
  have hint : ∀ i, Integrable (fun ω : ι → ℝ => X i (ω i)) (Measure.pi μ) := fun i =>
    ((hmem i).comp_measurePreserving (measurePreserving_eval μ i)).integrable (by norm_num)
  have hmean : (Measure.pi μ)[Y] =
      ∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i) := by
    rw [hYdef]
    have : (∑ i, fun ω : ι → ℝ => X i (ω i)) = fun ω => ∑ i, X i (ω i) := by
      ext ω; simp [Finset.sum_apply]
    rw [this, integral_finsetSum _ (fun i _ => hint i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [hXdef, if_true, integral_zero, zero_add]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have h := Finset.ne_of_mem_erase hi
    simp only [h, if_false]
    rw [show (∫ a : ι → ℝ, max (a i - q i) 0 ∂Measure.pi μ) =
        ∫ a : ι → ℝ, (fun u => max (u - q i) 0) (a i) ∂Measure.pi μ from rfl,
      integral_comp_eval (μ := μ) (i := i) (f := fun u => max (u - q i) 0)
        (Measurable.aestronglyMeasurable (by fun_prop))]
    simp only [hμdef, h, if_false]
    rw [tp_integral _ _ _ (hp i h).1 (hp i h).2]
    simp [tpExcess]
  have hYmem : MemLp Y (2 : ℝ≥0∞) (Measure.pi μ) := by
    rw [hYdef]
    exact memLp_finsetSum' _ (fun i _ => (hmem i).comp_measurePreserving (measurePreserving_eval μ i))
  set S := ∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i)
  have hc : 0 < S - ε := by linarith
  have hsub : {U : ι → ℝ | ∑ i ∈ Finset.univ.erase i₀, max (U i - q i) 0 ≤ ε} ⊆
      {U | S - ε ≤ |Y U - (Measure.pi μ)[Y]|} := by
    intro U hU
    simp only [Set.mem_ofPred_eq] at hU ⊢
    rw [hYeval, hmean]
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq hYmem hc
  rw [hvar] at hcheb
  have hle := (measure_mono hsub).trans hcheb
  refine ENNReal.toReal_le_of_le_ofReal ?_ hle
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i hi => by
      have h := Finset.ne_of_mem_erase hi
      unfold tpExcessVar
      have := hp i h
      exact mul_nonneg (mul_nonneg this.1 (by linarith)) (sq_nonneg _))
  · exact sq_nonneg _

end IdentityTesting39.ExactRadius

open IdentityTesting39.ExactRadius in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι)
    (lo hi p : ι → ℝ) (hp : ∀ i, i ≠ i₀ → 0 ≤ p i ∧ p i ≤ 1)
    (hgap : ε < ∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i)) :
    (Measure.pi (fun i => if i = i₀ then Measure.dirac 0 else twoPointLaw (lo i) (hi i) (p i))
      {U | ∑ i ∈ Finset.univ.erase i₀, max (U i - q i) 0 ≤ ε}).toReal ≤
      (∑ i ∈ Finset.univ.erase i₀, tpExcessVar (q i) (lo i) (hi i) (p i)) /
        (∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i) - ε)^2 :=
  head_chebyshev_aux q ε i₀ lo hi p hp hgap
