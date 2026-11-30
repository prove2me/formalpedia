-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_distance_uniform_as_of_glivenko_cantelli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:35:34.997127+00:00
-- url     : https://prove2.me/submissions/9bfd02cd-7f22-46ef-93e7-18c4e52707a0

import Mathlib
import Theorems.hex_58.hex_b7.Thm_FoundationsML_MultiClass_levy_distance_uniform_rademacher_bound
import Theorems.hex_92.hex_a2.Thm_FoundationsML_MultiClass_rademacher_average_le_two_uniform_deviation_add

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace KPT7AAux

lemma map_restrict_fin {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => P).map (fun ω : ℕ → S => fun i : Fin n => ω i) =
      Measure.pi fun _ : Fin n => P := by
  have hm : Measurable (fun ω : ℕ → S => fun i : Fin n => ω i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  refine (Measure.pi_eq fun t ht => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  let t' : ℕ → Set S := fun k => if h : k < n then t ⟨k, h⟩ else Set.univ
  have hpre : (fun ω : ℕ → S => fun i : Fin n => ω i) ⁻¹' Set.univ.pi t =
      Set.pi (Finset.range n : Set ℕ) t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_pi, Finset.coe_range, Set.mem_Iio, t']
    constructor
    · intro h k hk; rw [dif_pos hk]; exact h ⟨k, hk⟩ (Set.mem_univ _)
    · intro h i _; have := h i i.2; rwa [dif_pos i.2] at this
  have ht' : ∀ k ∈ Finset.range n, MeasurableSet (t' k) := by
    intro k _; simp only [t']; split_ifs with h
    · exact ht _
    · exact MeasurableSet.univ
  have hI := Measure.infinitePi_pi (μ := fun _ : ℕ => P) ht'
  rw [hpre, hI, Finset.prod_range (fun k => P (t' k))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [t', i.2]

end KPT7AAux

open KPT7AAux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hM : 0 < M) (hFb : ∀ j x, |F j x| ≤ M)
    (hGC : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι,
        |(1 / (n : ℝ)) * ∑ i : Fin n, F j (ω i) - ∫ x, F j x ∂P|) atTop (𝓝 0)) :
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)) atTop (𝓝 0) := by
  classical
  intro Lev
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  let r : (n : ℕ) → (ℕ → S) → (Fin n → S) := fun n ω i => ω i
  have hr_m : ∀ n, Measurable (r n) := fun n =>
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hmap : ∀ n, μ.map (r n) = Measure.pi fun _ : Fin n => P := fun n => map_restrict_fin P n
  have hPF : ∀ j, |∫ x, F j x ∂P| ≤ M := by
    intro j
    have := norm_integral_le_of_norm_le_const (μ := P) (f := F j) (C := M)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFb j x)
    simpa [Real.norm_eq_abs] using this
  -- deviation and its expectation
  let Δ : (n : ℕ) → (Fin n → S) → ℝ := fun n X =>
    ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P|
  have hΔm : ∀ n, Measurable (Δ n) := by
    intro n
    refine Measurable.iSup fun j => ?_
    refine ((measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).sub measurable_const).abs
    exact (hFm j).comp (measurable_pi_apply i)
  have hΔb : ∀ n X, |Δ n X| ≤ 2 * M := by
    intro n X
    have hb : ∀ j, |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P| ≤ 2 * M := by
      intro j
      have h1 : |(1 / (n : ℝ)) * ∑ i, F j (X i)| ≤ M := by
        rw [abs_mul]
        rcases Nat.eq_zero_or_pos n with h0 | hn
        · subst h0; simp; exact hM.le
        have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
        rw [abs_of_pos (one_div_pos.2 hn')]
        calc 1 / (n : ℝ) * |∑ i, F j (X i)| ≤ 1 / (n : ℝ) * ∑ _i : Fin n, M :=
              mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
                (sum_le_sum fun i _ => hFb j _)) (by positivity)
          _ = M := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      rw [abs_le] at h1 ⊢; have := abs_le.1 (hPF j); constructor <;> linarith
    have hbdd : BddAbove (Set.range fun j : ι =>
        |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P|) :=
      ⟨2 * M, by rintro _ ⟨k, rfl⟩; exact hb k⟩
    rw [abs_of_nonneg (Real.iSup_nonneg fun j => abs_nonneg _)]
    exact ciSup_le hb
  have he : Tendsto (fun n => ∫ X, Δ n X ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
    have hdct : Tendsto (fun n => ∫ ω, Δ n (r n ω) ∂μ) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 2 * M)
        (fun n => ((hΔm n).comp (hr_m n)).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hΔb n _) hGC
    simp only [integral_zero] at hdct
    refine hdct.congr fun n => ?_
    rw [← hmap n, integral_map (hr_m n).aemeasurable (hΔm n).aestronglyMeasurable]
  -- Rademacher averages
  let a : ℕ → ℝ := fun n => ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
  have ha0 : ∀ n, 0 ≤ a n := fun n => integral_nonneg fun X =>
    mul_nonneg (by positivity) (sum_nonneg fun σ _ => Real.iSup_nonneg fun j => abs_nonneg _)
  have hsqrt_lim : Tendsto (fun n : ℕ => M / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : Tendsto a atTop (𝓝 0) := by
    have hup : Tendsto (fun n => 2 * ∫ X, Δ n X ∂(Measure.pi fun _ : Fin n => P) + M / Real.sqrt n)
        atTop (𝓝 0) := by
      have := (he.const_mul 2).add hsqrt_lim; simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall ha0) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact FoundationsML.MultiClass.rademacher_average_le_two_uniform_deviation_add P F hFm M hFb n hn
  -- thresholds
  let tt : ℕ → ℝ := fun n => Real.sqrt (Real.log (n + 1))
  let b : ℕ → ℝ := fun n => 2 * Real.sqrt (a n + M / Real.sqrt n) + tt n / Real.sqrt n
  have hlogdiv : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, pow_one, one_mul]; ring_nf
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * Real.sqrt (a n + M / Real.sqrt n)) atTop (𝓝 0) := by
      have hs : Tendsto (fun n => a n + M / Real.sqrt n) atTop (𝓝 0) := by
        simpa using ha.add hsqrt_lim
      have := ((Real.continuous_sqrt.tendsto 0).comp hs).const_mul 2
      simpa using this
    have h2 : Tendsto (fun n : ℕ => tt n / Real.sqrt n) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hlogdiv
      simp only [Real.sqrt_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, tt]
      rw [Real.sqrt_div' _ (Nat.cast_nonneg n)]
    simpa using h1.add h2
  -- the bad events
  let Bad : ℕ → Set (ℕ → S) := fun n => {ω | 0 < n ∧ b n ≤ ⨆ j : ι, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)}
  have hBad : ∀ n, μ (Bad n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have : Bad 0 = ∅ := by ext ω; simp [Bad]
      rw [this, measure_empty]; exact zero_le'
    have hlog : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    have htt : 0 < tt n := Real.sqrt_pos.2 hlog
    have hK := FoundationsML.MultiClass.levy_distance_uniform_rademacher_bound P F hFm M hM hFb n hn
      (tt n) htt
    dsimp only at hK
    have hsub : Bad n ⊆ r n ⁻¹' {X : Fin n → S | 2 * Real.sqrt (a n + M / Real.sqrt n) +
        tt n / Real.sqrt n ≤ ⨆ j : ι, sInf {ε : ℝ | 0 < ε ∧ ∀ y,
          (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ) ≤
            (P {x | F j x ≤ y + ε}).toReal + ε ∧
          (P {x | F j x ≤ y}).toReal ≤
            (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y + ε).card : ℝ) + ε}} := by
      intro ω hω; exact hω.2
    have hexp : Real.exp (-2 * tt n ^ 2) = 1 / ((n : ℝ) + 1) ^ 2 := by
      simp only [tt]
      rw [Real.sq_sqrt hlog.le, show -2 * Real.log ((n : ℝ) + 1) =
        Real.log ((((n : ℝ) + 1) ^ 2)⁻¹) by rw [Real.log_inv, Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity), one_div]
    calc μ (Bad n) ≤ μ (r n ⁻¹' _) := measure_mono hsub
      _ ≤ μ.map (r n) _ := Measure.le_map_apply (hr_m n).aemeasurable _
      _ = _ := by rw [hmap n]
      _ ≤ _ := hK
      _ = _ := by rw [hexp]
  have hsum : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h
  have hfin : ∑' n, μ (Bad n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hBad)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun n => Real.iSup_nonneg fun j => Real.sInf_nonneg fun x hx => hx.1.le) ?_
  filter_upwards [hω, eventually_gt_atTop 0] with n hn hn0
  by_contra hlt
  exact hn ⟨hn0, le_of_not_ge hlt⟩
