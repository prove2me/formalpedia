-- Prove2me | solution 1 for Mata2024.hat_properties
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T12:48:11.634398+00:00
-- url     : https://prove2.me/submissions/9bd61607-9481-4f2b-80f8-9ee72998f68a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem affineGrowth {E : Type} (f : ℝ → E → ℝ) (i : E) (β : ℝ)
    (hc : ContinuousOn (fun x => f x i) (Ici 0))
    (C : ℝ) (hC : ∀ x ≥ 0, |f x i| ≤ C*(1+x)) :
    Continuous (fun x => affineExtend β f x i) ∧
      ∀ x, |affineExtend β f x i| ≤ (max C 0 + |β|)*(1+|x|) := by
  have HC : 0 ≤ C := by simpa using (abs_nonneg (f 0 i)).trans (hC 0 le_rfl)
  have he (x : ℝ) : affineExtend β f x i = f (max 0 x) i + β * min x 0 := by
    by_cases h : x ≤ 0
    · simp [affineExtend,h,max_eq_left h,min_eq_left h,add_comm]
    · have h' : 0 ≤ x := (lt_of_not_ge h).le
      simp [affineExtend,h,max_eq_right h',min_eq_right h']
  refine ⟨?_,?_⟩
  · have h₁ : Continuous (fun x => f (max 0 x) i) :=
      hc.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
    have h₂ : Continuous (fun x : ℝ => β * min x 0) :=
      continuous_const.mul (continuous_id.min continuous_const)
    apply Continuous.congr (h₁.add h₂)
    intro x
    exact (he x).symm
  · intro x
    rw [he,max_eq_left HC]
    have hm : max 0 x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)
    have hn : |min x 0| ≤ |x| := by
      by_cases h : x ≤ 0
      · simp [min_eq_left h]
      · simp [min_eq_right (lt_of_not_ge h).le]
    calc
      _ ≤ |f (max 0 x) i| + |β * min x 0| := abs_add_le _ _
      _ ≤ C*(1+|x|) + |β| * |x| := by
        rw [abs_mul]
        exact add_le_add ((hC _ (le_max_left _ _)).trans (mul_le_mul_of_nonneg_left (by linarith) HC))
          (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
      _ ≤ (C+|β|)*(1+|x|) := by nlinarith [abs_nonneg β]

private theorem convolutionGrowth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) (g : ℝ → ℝ) (hg : Continuous g)
    (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, |g y| ≤ C*(1+|y|)) :
    (∀ x, Integrable (fun z => g (x+z)) μ) ∧
    Continuous (fun x => ∫ z,g (x+z) ∂μ) ∧
    ∀ x ≥ 0, |∫ z,g (x+z) ∂μ| ≤ (C*(1+∫ z,|z| ∂μ))*(1+x) := by
  have hz : Integrable (fun z : ℝ => |z|) μ := hμ.abs
  let A (x z : ℝ) := C*(1+|x|+|z|)
  have hAi (x : ℝ) : Integrable (A x) μ :=
    ((integrable_const (1+|x|)).add hz).const_mul C
  have hbound (x z : ℝ) : |g (x+z)| ≤ A x z :=
    (hG _).trans (mul_le_mul_of_nonneg_left (by linarith [abs_add_le x z]) hC)
  have hm (x : ℝ) : Continuous (fun z => g (x+z)) := hg.comp (continuous_const.add continuous_id)
  have hi (x : ℝ) : Integrable (fun z => g (x+z)) μ :=
    (hAi x).mono' (hm x).aestronglyMeasurable (ae_of_all _ (fun z => by simpa [Real.norm_eq_abs] using hbound x z))
  refine ⟨hi,?_,?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_integral_filter_of_dominated_convergence (fun z => C*(2+|x|+|z|))
    · exact Eventually.of_forall (fun u => (hm u).aestronglyMeasurable)
    · have hn : ∀ᶠ u in 𝓝 x, u ∈ Metric.ball x 1 :=
        Metric.ball_mem_nhds x zero_lt_one
      filter_upwards [hn] with u hu
      have H : |u-x| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hu
      have hu' : |u| ≤ 1+|x| := by
        have h := abs_add_le (u-x) x
        rw [sub_add_cancel] at h
        linarith
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact (hbound u z).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    · exact ((integrable_const (2+|x|)).add hz).const_mul C
    · exact ae_of_all _ fun z => (hg.comp (continuous_id.add continuous_const)).continuousAt
  · intro x hx
    have H := norm_integral_le_of_norm_le (f := fun z => g (x+z)) (hAi x) (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using hbound x z)
    rw [Real.norm_eq_abs] at H
    refine H.trans ?_
    have hZ : 0 ≤ ∫ z,|z| ∂μ := integral_nonneg (fun z => abs_nonneg z)
    unfold A
    rw [integral_const_mul,integral_add (integrable_const _) hz,integral_const,probReal_univ,one_smul,abs_of_nonneg hx]
    nlinarith [mul_nonneg hC (mul_nonneg hx hZ)]

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  (∀ f : ℝ → E → ℝ, Bspace f → Bspace (hat S β f)) ∧
    ∀ f h : ℝ → E → ℝ, Bspace f → Bspace h → supDist f h < ⊤ →
      supDist (hat S β f) (hat S β h) ≤ supDist f h := by
  classical
  have hrate (i : E) : 0 < exitRate S i := (hS.1.2.2.1 i).2.2.2.1
  have hpos (i j : E) (hij : j ≠ i) : 0 ≤ S.rate i j / exitRate S i :=
    div_nonneg (((hS.1.2.2.1 i).2.2.2.2 j hij.symm).1) (hrate i).le
  have hsum (i : E) :
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), S.rate i j / exitRate S i = 1 := by
    rw [← Finset.sum_div]
    exact div_self (hrate i).ne'
  let Q (f : ℝ → E → ℝ) (i j : E) (x : ℝ) := ∫ z, affineExtend β f (x+z) j ∂S.jumpLaw i j
  have hc (f : ℝ → E → ℝ) (hf : Bspace f) (i j : E) (hij : j ≠ i) :
      (∀ x, Integrable (fun z => affineExtend β f (x+z) j) (S.jumpLaw i j)) ∧
      Continuous (Q f i j) ∧ ∃ C, ∀ x ≥ 0, |Q f i j x| ≤ C*(1+x) := by
    letI : IsProbabilityMeasure (S.jumpLaw i j) := ((hS.1.2.2.1 i).2.2.2.2 j hij.symm).2
    obtain ⟨C,hC⟩ := (hf j).2
    obtain ⟨H,B⟩ := affineGrowth f j β (hf j).1 C hC
    have H' := convolutionGrowth (S.jumpLaw i j) (hS.2.2 i j hij.symm)
      (fun x => affineExtend β f x j) H (max C 0 + |β|) (by positivity) B
    exact ⟨H'.1,H'.2.1,_,H'.2.2⟩
  refine ⟨?_,?_⟩
  · intro f hf i
    let I := Finset.univ.filter (fun j : E => j ≠ i)
    have hne (j : E) (hj : j ∈ I) : j ≠ i := (Finset.mem_filter.mp hj).2
    have H (j : E) (hj : j ∈ I) := hc f hf i j (hne j hj)
    let C (j : E) := if hj : j ∈ I then Classical.choose ((H j hj).2.2) else 0
    have hC (j : E) (hj : j ∈ I) (x : ℝ) (hx : 0 ≤ x) :
        |Q f i j x| ≤ C j*(1+x) := by
      simpa only [C,dif_pos hj] using Classical.choose_spec ((H j hj).2.2) x hx
    refine ⟨?_,∑ j ∈ I, (S.rate i j / exitRate S i)*C j,?_⟩
    · have hcont : Continuous (fun x => ∑ j ∈ I, (S.rate i j / exitRate S i)*Q f i j x) :=
        continuous_finset_sum _ (fun j hj => continuous_const.mul (H j hj).2.1)
      exact hcont.continuousOn
    · intro x hx
      change |∑ j ∈ I, (S.rate i j / exitRate S i)*Q f i j x| ≤ _
      calc
        _ ≤ ∑ j ∈ I, |(S.rate i j / exitRate S i)*Q f i j x| := by
          simpa only [Real.norm_eq_abs] using norm_sum_le I (fun j => (S.rate i j / exitRate S i)*Q f i j x)
        _ ≤ ∑ j ∈ I, ((S.rate i j / exitRate S i)*C j)*(1+x) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul,abs_of_nonneg (hpos i j (hne j hj)),mul_assoc]
          exact mul_le_mul_of_nonneg_left (hC j hj x hx) (hpos i j (hne j hj))
        _ = _ := by rw [Finset.sum_mul]
  · intro f h hf hh hd
    let d := (supDist f h).toReal
    have hD (x : ℝ) (hx : 0 ≤ x) (j : E) : |f x j-h x j| ≤ d := by
      apply (ENNReal.ofReal_le_iff_le_toReal hd.ne).mp
      calc
        _ = (if 0 ≤ x then ENNReal.ofReal |f x j-h x j| else 0) := by simp [hx]
        _ ≤ supDist f h := le_iSup_of_le x (le_iSup (fun i : E => if 0 ≤ x then
          ENNReal.ofReal |f x i-h x i| else 0) j)
    have hA (x : ℝ) (j : E) : |affineExtend β f x j - affineExtend β h x j| ≤ d := by
      by_cases hx : x ≤ 0
      · simpa [affineExtend,hx,add_sub_add_left_eq_sub] using hD 0 le_rfl j
      · simpa [affineExtend,hx] using hD x (lt_of_not_ge hx).le j
    have hQ (x : ℝ) (i j : E) (hij : j ≠ i) : |Q f i j x - Q h i j x| ≤ d := by
      letI : IsProbabilityMeasure (S.jumpLaw i j) := ((hS.1.2.2.1 i).2.2.2.2 j hij.symm).2
      unfold Q
      rw [← integral_sub ((hc f hf i j hij).1 x) ((hc h hh i j hij).1 x)]
      have H := norm_integral_le_of_norm_le
        (f := fun z => affineExtend β f (x+z) j-affineExtend β h (x+z) j)
        (integrable_const d : Integrable (fun _ : ℝ => d) (S.jumpLaw i j))
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hA (x+z) j)
      simpa only [Real.norm_eq_abs,integral_const,probReal_univ,one_smul] using H
    unfold supDist
    apply iSup_le
    intro x
    apply iSup_le
    intro i
    by_cases hx : 0 ≤ x
    · simp only [if_pos hx]
      apply (ENNReal.ofReal_le_iff_le_toReal hd.ne).2
      change |(∑ j ∈ Finset.univ.filter (fun j => j ≠ i), S.rate i j / exitRate S i * Q f i j x) -
        (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), S.rate i j / exitRate S i * Q h i j x)| ≤ d
      rw [← Finset.sum_sub_distrib]
      simp only [← mul_sub]
      calc
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), |(S.rate i j / exitRate S i)*(Q f i j x - Q h i j x)| := by
          simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ.filter (fun j : E => j ≠ i))
            (fun j => (S.rate i j / exitRate S i)*(Q f i j x-Q h i j x))
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (S.rate i j / exitRate S i)*d := by
          apply Finset.sum_le_sum
          intro j hj
          have hji := (Finset.mem_filter.mp hj).2
          rw [abs_mul,abs_of_nonneg (hpos i j hji)]
          exact mul_le_mul_of_nonneg_left (hQ x i j hji) (hpos i j hji)
        _ = d := by rw [← Finset.sum_mul,hsum,one_mul]
    · simp [hx]
