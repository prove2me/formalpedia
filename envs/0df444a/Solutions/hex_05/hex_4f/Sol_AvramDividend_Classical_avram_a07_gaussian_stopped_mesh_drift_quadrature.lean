-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_gaussian_stopped_mesh_drift_quadrature
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:47:26.378135+00:00
-- url     : https://prove2.me/submissions/e2bf0f62-6323-497d-b543-90394d1ec241

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_de.hex_b2.Thm_AvramDividend_Classical_avram_a07_finite_measure_strict_grid_quadrature_convergence
import Theorems.hex_21.hex_59.Thm_AvramDividend_Classical_avram_p3_g2_original_prepayment_riskProcess_joint_measurable
import Theorems.hex_bc.hex_08.Thm_AvramDividend_Classical_avram_gbB269_original_postpayment_reserve_joint_time_sample_measurable
import Theorems.hex_d1.hex_2a.Thm_AvramDividend_Classical_avram_wave6_06_original_rightcont_stopping_nnreal_real_measurable
import Theorems.hex_e0.hex_89.Thm_AvramDividend_Classical_avram_gbB30_zero_nu_original_generator_exact
import Theorems.hex_b4.hex_62.Thm_AvramDividend_Classical_avram_ubv_top11_original_zero_nu_global_continuous_ae
import Theorems.hex_11.hex_b4.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_has_leftLimits
import Theorems.hex_b1.hex_c6.Thm_AvramDividend_Classical_avram_bv_source14_original_dividend_rightLimit_leftLim_eq_pre
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
open Filter
open scoped Topology

open ProbabilityTheory
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0)
    (q : ℝ) (v : ℝ → ℝ) (a b l u : ℝ) (hal : a < l) (hub : u < b)
    (hv : ContDiffOn ℝ 2 v (Ioo a b))
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ρ : Ω → ℝ≥0) (T : ℝ≥0)
    (hStop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hBound : ∀ ω, ρ ω ≤ T)
    (hInitial : ∀ ω, x - rightLimit D 0 ω ∈ Icc l u)
    (hActive : ∀ ω t, 0 < t → t < ρ ω →
      riskProcess X x D t ω ∈ Icc l u ∧
      (riskProcess X x D t ω - (rightLimit D t ω - D t ω)) ∈ Icc l u)
    (hTerminal : ∀ᵐ ω ∂P, 0 < ρ ω → riskProcess X x D (ρ ω) ω ∈ Icc l u) :
  let pre : ℝ≥0 → Ω → ℝ := riskProcess X x D
  let jump : ℝ≥0 → Ω → ℝ := fun t ω => rightLimit D t ω - D t ω
  let post : ℝ≥0 → Ω → ℝ := fun t ω => pre t ω - jump t ω
  let toll : Ω → ℝ → ℝ := fun ω s =>
    if jump s.toNNReal ω = 0 then deriv v (pre s.toNNReal ω)
    else (v (pre s.toNNReal ω) - v (post s.toNNReal ω)) / jump s.toNNReal ω
  let paid : Ω → ℝ → ℝ := fun ω s => Real.exp (-(q * s)) * toll ω s
  let finish : Ω → ℝ := fun ω =>
    if ρ ω = 0 then post (ρ ω) ω else pre (ρ ω) ω
  let driftTerm : Ω → ℝ → ℝ := fun ω s =>
    Real.exp (-(q * s)) * (X.generator v (pre s.toNNReal ω) - q * v (pre s.toNNReal ω))
  let clamp : ℝ → ℝ := fun y => max l (min u y)
  let R : ℝ≥0 → Ω → ℝ := fun t ω => X.X t ω - (t : ℝ) * X.c
  let step : ℕ → ℝ≥0 := fun j => T / ((j + 1 : ℕ) : ℝ≥0)
  let left : ℕ → ℕ → ℝ≥0 := fun j i => (i : ℝ≥0) * step j
  let weight : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    if ρ ω ≤ left j i then 0 else
      Real.exp (-(q * (left j i : ℝ))) * deriv v (clamp (post (left j i) ω))
  let S : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j + 1),
    weight j i ω * (R (left j i + step j) ω - R (left j i) ω)
  let residual : Ω → ℝ := fun ω =>
    (Real.exp (-(q * (ρ ω : ℝ))) * v (finish ω) +
      (∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid ω s ∂(dividendMeasure D ω))) -
        v (post 0 ω) - (∫ s in Ico (0 : ℝ) (ρ ω : ℝ), driftTerm ω s)
  let g : ℕ → ℕ → Ω → ℝ≥0 := fun j i ω => min (left j i) (ρ ω)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => if t = ρ ω then finish ω else post t ω
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
  let Z : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    Y (g j i ω) ω + X.X (g j (i+1) ω) ω - X.X (g j i ω) ω
  let Pay : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    E (g j (i+1) ω) * (v (Z j i ω) - v (Y (g j (i+1) ω) ω))
  let Drift : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    E (g j i ω) * (X.generator v (Y (g j i ω) ω) - q * v (Y (g j i ω) ω)) *
      ((g j (i+1) ω : ℝ) - (g j i ω : ℝ))
  let Driver : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    (E (g j (i+1) ω) * v (Z j i ω) - E (g j i ω) * v (Y (g j i ω) ω))
  TendstoInMeasure P Drift atTop (fun ω => ∫ s in Ico (0 : ℝ) (ρ ω : ℝ), driftTerm ω s) := by 
  classical
  intro pre jump post toll paid finish driftTerm clamp R step left weight S residual
  intro g Y E Z Pay Drift Driver
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero
    (μ := P) (s := Set.univ) (by simp)
  have hlu : l ≤ u := (hInitial ω₀).1.trans (hInitial ω₀).2
  have hband : Icc l u ⊆ Ioo a b :=
    fun y hy => ⟨hal.trans_le hy.1, hy.2.trans_lt hub⟩
  have hclamp (y : ℝ) : clamp y ∈ Icc l u :=
    ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  have hclamp_eq (y : ℝ) (hy : y ∈ Icc l u) : clamp y = y := by
    simp [clamp, min_eq_right hy.2, max_eq_right hy.1]
  have hc₁ := hv.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hc₂ : ContinuousOn (iteratedDeriv 2 v) (Ioo a b) := by
    have hWithin : ContinuousOn (iteratedDerivWithin 2 v (Ioo a b)) (Ioo a b) :=
      hv.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn
    apply hWithin.congr
    intro y hy
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  let A : ℝ → ℝ := fun y =>
    X.σ^2/2 * iteratedDeriv 2 v y + X.c * deriv v y - q * v y
  have hA : ContinuousOn A (Ioo a b) :=
    ((continuousOn_const.mul hc₂).add (continuousOn_const.mul hc₁)).sub
      (continuousOn_const.mul hv.continuousOn)
  let F : ℝ → ℝ := fun y => A (clamp y)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hA.continuousAt (isOpen_Ioo.mem_nhds (hband (hclamp y)))).comp
      ((continuous_const.max (continuous_const.min continuous_id)).continuousAt)
  have hFeq (y : ℝ) (hy : y ∈ Icc l u) :
      F y = X.generator v y - q*v y := by
    rw [(avram_gbB30_zero_nu_original_generator_exact X hν v y).2]
    simp [F, A, hclamp_eq y hy]
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hband)
  let B := Real.exp (|q| * (T : ℝ)) * max K 0
  have hB (t : ℝ≥0) (ht : t ≤ T) (y : ℝ) : |E t * F y| ≤ B := by
    have he : E t ≤ Real.exp (|q| * (T : ℝ)) := by
      dsimp [E]
      apply Real.exp_le_exp.mpr
      calc
        -(q*(t : ℝ)) = (-q)*(t : ℝ) := by ring
        _ ≤ |q| * (t : ℝ) := mul_le_mul_of_nonneg_right
          (neg_le_abs q) (NNReal.coe_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr ht) (abs_nonneg _)
    have hFbound : |F y| ≤ max K 0 :=
      (by simpa [F, Real.norm_eq_abs] using hK _ (hclamp y) :
        |F y| ≤ K).trans (le_max_left _ _)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul he hFbound (abs_nonneg _) (Real.exp_pos _).le
  have hgMono (j : ℕ) (ω : Ω) : Monotone (fun i => g j i ω) := by
    intro i k hik
    exact min_le_min_right _ (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hik) ((by positivity)))
  have hg0 (j : ℕ) (ω : Ω) : g j 0 ω = 0 := by simp [g, left]
  have hg1 (j : ℕ) (ω : Ω) : g j (j+1) ω = ρ ω := by
    have hn : (((j+1 : ℕ) : ℝ≥0)) ≠ 0 := by positivity
    have hleft : left j (j+1) = T := by
      dsimp [left, step]
      rw [mul_comm, div_mul_cancel₀ _ hn]
    simp [g, hleft, min_eq_right (hBound ω)]
  have hnext (j i : ℕ) : left j (i+1) = left j i + step j := by
    dsimp [left]
    push_cast
    ring
  have hgLe (j i : ℕ) (ω : Ω) : g j i ω ≤ ρ ω := min_le_right _ _
  have hwidth (j i : ℕ) (ω : Ω) :
      (g j (i+1) ω : ℝ) - (g j i ω : ℝ) ≤ (step j : ℝ) := by
    by_cases hh : left j i ≤ ρ ω
    · have hnextle : g j (i+1) ω ≤ left j i + step j := by
        rw [← hnext]
        exact min_le_left _ _
      have hreal : (g j (i+1) ω : ℝ) ≤ (left j i : ℝ) + (step j : ℝ) := by
        exact_mod_cast hnextle
      rw [show g j i ω = left j i from min_eq_left hh]
      linarith
    · have hcur : g j i ω = ρ ω := min_eq_right (le_of_not_ge hh)
      have hreal : (g j (i+1) ω : ℝ) ≤ (ρ ω : ℝ) :=
        NNReal.coe_le_coe.mpr (hgLe j (i+1) ω)
      rw [hcur]
      linarith [NNReal.coe_nonneg (step j)]
  have hstep0 : Tendsto (fun j => (step j : ℝ)) atTop (𝓝 0) := by
    simpa [step, NNReal.coe_div, NNReal.coe_natCast, Function.comp_def, Nat.cast_add] using
      ((tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp
        (tendsto_add_atTop_nat 1))
  have hpost0 (ω : Ω) : post 0 ω ∈ Icc l u := by
    simpa [post, pre, jump, riskProcess, X.X_zero, hD.1] using hInitial ω
  have hpostActive (ω : Ω) (t : ℝ≥0) (ht : t < ρ ω) :
      post t ω ∈ Icc l u := by
    by_cases h : t = 0
    · simpa [h] using hpost0 ω
    · exact (hActive ω t (bot_lt_iff_ne_bot.mpr h) ht).2
  let coeff : ℕ → ℕ → Ω → ℝ := fun j i ω => E (g j i ω) * F (Y (g j i ω) ω)
  let Drift₀ : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    coeff j i ω * ((g j (i+1) ω : ℝ) - (g j i ω : ℝ))
  have hEq (j : ℕ) (ω : Ω) : Drift₀ j ω = Drift j ω := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : g j i ω = ρ ω
    · have hh : g j (i+1) ω = ρ ω :=
        le_antisymm (hgLe j (i+1) ω) (h ▸ hgMono j ω (Nat.le_succ i))
      simp [coeff, h, hh]
    · have ht : g j i ω < ρ ω := lt_of_le_of_ne (hgLe j i ω) h
      have hy : Y (g j i ω) ω ∈ Icc l u := by
        simpa [Y, h] using hpostActive ω (g j i ω) ht
      simp only [coeff, hFeq _ hy]
  have hp : Measurable (fun z : ℝ≥0 × Ω => pre z.1 z.2) :=
    avram_p3_g2_original_prepayment_riskProcess_joint_measurable X x D hD
  have hz : Measurable (fun z : ℝ≥0 × Ω => post z.1 z.2) := by
    convert avram_gbB269_original_postpayment_reserve_joint_time_sample_measurable X x D hD using 1
    funext z
    dsimp [post, pre, jump, riskProcess]
    ring
  have hρr := avram_wave6_06_original_rightcont_stopping_nnreal_real_measurable ρ hStop
  have hρ : Measurable ρ := by
    convert hρr.real_toNNReal using 1
    funext ω
    simp
  have hf : Measurable finish := Measurable.ite (hρ (measurableSet_singleton 0))
    (hz.comp (hρ.prodMk measurable_id)) (hp.comp (hρ.prodMk measurable_id))
  have hgm (j i : ℕ) : Measurable (g j i) := measurable_const.min hρ
  have hYm (j i : ℕ) : Measurable (fun ω => Y (g j i ω) ω) :=
    Measurable.ite (measurableSet_eq_fun (hgm j i) hρ) hf
      (hz.comp ((hgm j i).prodMk measurable_id))
  have hcm (j i : ℕ) : Measurable (coeff j i) :=
    (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_coe_nnreal_real.comp (hgm j i))).neg)).mul
      (hF.measurable.comp (hYm j i))
  have hm (j : ℕ) : AEStronglyMeasurable (Drift j) P := by
    have hh : Measurable (Drift₀ j) := by
      apply Finset.measurable_sum
      intro i hi
      exact (hcm j i).mul
        ((measurable_coe_nnreal_real.comp (hgm j (i+1))).sub
          (measurable_coe_nnreal_real.comp (hgm j i)))
    exact hh.aestronglyMeasurable.congr (Eventually.of_forall (hEq j))
  apply tendstoInMeasure_of_tendsto_ae hm
  filter_upwards [avram_ubv_top11_original_zero_nu_global_continuous_ae X hν]
    with ω hcont
  let G : ℕ → ℕ → ℝ := fun j i => (g j i ω : ℝ)
  let f : ℝ → ℝ := driftTerm ω
  have hLocal (t : ℝ) (ht : t ∈ Ioo 0 (ρ ω : ℝ)) (i : ℕ → ℕ)
      (hi : ∀ j, i j ∈ Finset.range (j+1) ∧ t ∈ Ioc (G j (i j)) (G j (i j+1))) :
      Tendsto (fun j => coeff j (i j) ω) atTop (𝓝 (f t)) := by
    let s := t.toNNReal
    let k : ℕ → ℝ≥0 := fun j => g j (i j) ω
    have hs : (s : ℝ) = t := Real.coe_toNNReal t ht.1.le
    have hst : s < ρ ω := NNReal.coe_lt_coe.mp (by simpa only [hs] using ht.2)
    have hspos : 0 < s := Real.toNNReal_pos.mpr ht.1
    have hReal : Tendsto (fun j => (k j : ℝ)) atTop (𝓝 t) := by
      have htlow : Tendsto (fun j => t - (step j : ℝ)) atTop (𝓝 t) := by
        simpa using (tendsto_const_nhds.sub hstep0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le htlow tendsto_const_nhds
        (fun j => ?_) (fun j => (hi j).2.1.le)
      have hw := hwidth j (i j) ω
      have hr := (hi j).2.2
      change t ≤ (g j (i j+1) ω : ℝ) at hr
      dsimp [k]
      linarith
    have hk : Tendsto k atTop (𝓝 s) :=
      NNReal.tendsto_coe.mp (by simpa [hs] using hReal)
    have hkle (j : ℕ) : k j < s := by
      apply NNReal.coe_lt_coe.mp
      rw [hs]
      exact (hi j).2.1
    have hkWithin : Tendsto k atTop (𝓝[<] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hk, Eventually.of_forall hkle⟩
    have hDlim := tendsto_leftLim_of_tendsto
      (dividendStrategy_rightLimit_has_leftLimits D hD ω s hspos)
    rw [avram_bv_source14_original_dividend_rightLimit_leftLim_eq_pre D hD ω s hspos]
      at hDlim
    have hDseq := hDlim.comp hkWithin
    have hXseq := hcont.continuousAt.tendsto.comp hk
    have hYseq : Tendsto (fun j => Y (k j) ω) atTop (𝓝 (pre s ω)) := by
      have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add hXseq).sub hDseq
      have hh' : Tendsto (fun j => x + X.X (k j) ω - rightLimit D (k j) ω)
          atTop (𝓝 (pre s ω)) := by simpa [pre, riskProcess] using hh
      exact hh'.congr (fun j => by
        have hneq : k j ≠ ρ ω := ne_of_lt ((hkle j).trans hst)
        simp [Y, hneq, post, pre, jump, riskProcess] <;> ring)
    have hE : Continuous E :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)
    have hlim := (hE.continuousAt.tendsto.comp hk).mul
      (hF.continuousAt.tendsto.comp hYseq)
    have hy : pre s ω ∈ Icc l u := (hActive ω s hspos hst).1
    simpa [coeff, k, f, driftTerm, E, hFeq _ hy, hs] using hlim
  have hconv := avram_a07_finite_measure_strict_grid_quadrature_convergence
    volume (ρ ω : ℝ) (by simp [Real.volume_Ioo]) G
    (fun j i k hik => NNReal.coe_le_coe.mpr (hgMono j ω hik))
    (fun j => by simp [G, hg0]) (fun j => by simp [G, hg1])
    (fun j i => coeff j i ω) f B
    (Eventually.of_forall fun j i hi => hB _ ((hgLe j i ω).trans (hBound ω)) _)
    hLocal
  have hmass (j i : ℕ) :
      (volume (Ioc (G j i) (G j (i+1)) ∩ Ioo 0 (ρ ω : ℝ))).toReal =
        G j (i+1) - G j i := by
    have hnull : ∀ᵐ t : ℝ ∂volume, t ≠ (ρ ω : ℝ) := by
      rw [ae_iff]
      simpa
    have hs : (Ioc (G j i) (G j (i+1)) ∩ Ioo 0 (ρ ω : ℝ) : Set ℝ) =ᵐ[volume]
        Ioc (G j i) (G j (i+1)) := by
      filter_upwards [hnull] with t ht
      apply propext
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, ⟨lt_of_le_of_lt (NNReal.coe_nonneg _) h.1, lt_of_le_of_ne (h.2.trans (NNReal.coe_le_coe.mpr (hgLe j (i+1) ω))) ht⟩⟩
    rw [measure_congr hs, Real.volume_Ioc, ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hgMono j ω (Nat.le_succ i)))
  rw [integral_Ico_eq_integral_Ioo]
  exact hconv.congr (fun j => by
    rw [← hEq j ω]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hmass])
