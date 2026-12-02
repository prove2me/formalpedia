-- Prove2me | solution 1 for PureDPQR.lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:14:45.173593+00:00
-- url     : https://prove2.me/submissions/872d3108-cac5-40e1-963e-38b7f0347fc3

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory
namespace PureDPQR

/-- **Lemma 20** (A bounded martingale estimate), p.22 (PDF p.23).

Z. Zou, *Pure Differentially Private Query Release via Laplace Input Smoothing*, arXiv:2611.04721
(held version, sha256 69b70d59…).

"Let (F_t)_{t=0}^T be a filtration, and let M_t be F_t-measurable with E[M_t | F_{t−1}] = 0 and
|M_t| ≤ b almost surely, where b > 0. For 0 < θ < 1, with probability at least 1 − θ,
∑_{t=1}^T M_t ≤ b √(2T log(1/θ))."

**Formalization Note.** The filtration is indexed by `ℕ`; only `ℱ 0, …, ℱ T` are used (a finite
filtration extends by `ℱ t = ℱ T` for `t > T`). The hypotheses are imposed for
`t ∈ {1, …, T}`. `E[M_t | F_{t−1}]` is Mathlib's conditional expectation `μ[M t | ℱ (t − 1)]`; the
increments are bounded and measurable, hence integrable, so it is the genuine conditional
expectation. Probabilities are `ℝ≥0∞`-valued. -/
theorem _root_.solution {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (T : ℕ) (M : ℕ → Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (M t))
    (hmart : ∀ t ∈ Finset.Icc 1 T, μ[M t | ℱ (t - 1)] =ᵐ[μ] 0)
    (hbdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, |M t ω| ≤ b)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ENNReal.ofReal (1 - θ) ≤
      μ {ω | ∑ t ∈ Finset.Icc 1 T, M t ω ≤ b * Real.sqrt (2 * (T : ℝ) * Real.log (1 / θ))}  := by
  classical
  have twopt : ∀ (p c t : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ c →
      (1 - p) * Real.exp (t * (-p * c)) + p * Real.exp (t * ((1 - p) * c)) ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
    intro p c t hp0 hp1 hc
    let ν : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac (-p * c) + ENNReal.ofReal p • Measure.dirac ((1 - p) * c)
    haveI : IsProbabilityMeasure ν := by
      constructor
      simp only [ν, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hp0]
      simp
    have hint : ∀ g : ℝ → ℝ, ∫ x, g x ∂ν = (1 - p) * g (-p * c) + p * g ((1 - p) * c) := by
      intro g
      simp only [ν]
      rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      · simp [ENNReal.toReal_ofReal, hp0, show 0 ≤ 1 - p by linarith, smul_eq_mul]
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
    have hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (-p * c) ((1 - p) * c) := by
      simp only [ν]
      rw [ae_add_measure_iff]
      constructor
      · apply Measure.ae_smul_measure
        rw [ae_dirac_iff (by exact measurableSet_Icc)]
        constructor <;> nlinarith
      · apply Measure.ae_smul_measure
        rw [ae_dirac_iff (by exact measurableSet_Icc)]
        constructor <;> nlinarith
    have hmean : ∫ x, (fun x : ℝ => x) x ∂ν = 0 := by
      rw [hint (fun x => x)]; ring
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := fun x : ℝ => x) (μ := ν)
      measurable_id.aemeasurable hsupp (by simpa using hmean)
    have := hsg.mgf_le t
    unfold ProbabilityTheory.mgf at this
    rw [hint (fun x => Real.exp (t * x))] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    have e : (((‖(1 - p) * c - -p * c‖₊ / 2) ^ 2 : NNReal) : ℝ) = (c / 2) ^ 2 := by
      have h1 : (1 - p) * c - -p * c = c := by ring
      rw [h1]
      push_cast
      rw [Real.norm_of_nonneg hc]
    rw [e]; ring
  have lin : ∀ (l x t c : ℝ), 0 ≤ c → l ≤ x → x ≤ l + c →
      Real.exp (t * x) ≤ (Real.exp (t * l) - (Real.exp (t * (l + c)) - Real.exp (t * l)) / c * l)
        + (Real.exp (t * (l + c)) - Real.exp (t * l)) / c * x := by
    intro l x t c hc hl hu
    rcases hc.eq_or_lt with h0 | hpos
    · subst h0
      have : x = l := le_antisymm (by linarith) hl
      subst this
      simp
    · have hla0 : 0 ≤ (l + c - x) / c := div_nonneg (by linarith) hc
      have hla1 : 0 ≤ 1 - (l + c - x) / c := by
        rw [sub_nonneg, div_le_one hpos]; linarith
      have := convexOn_exp.2 (Set.mem_univ (t * l)) (Set.mem_univ (t * (l + c))) hla0 hla1 (by ring : (l + c - x) / c + (1 - (l + c - x) / c) = 1)
      simp only [smul_eq_mul] at this
      have e1 : (l + c - x) / c * (t * l) + (1 - (l + c - x) / c) * (t * (l + c)) = t * x := by
        field_simp; ring
      rw [e1] at this
      refine this.trans (le_of_eq ?_)
      field_simp; ring
  have core : ∀ (m : MeasurableSpace Ω) (hm : m ≤ m0) (V Zf : Ω → ℝ) (c : ℝ),
      Integrable V μ → Measurable[m] Zf → 0 ≤ c → μ[V | m] =ᵐ[μ] 0 → (∀ᵐ ω ∂μ, Zf ω ≤ V ω) →
      (∀ᵐ ω ∂μ, V ω ≤ Zf ω + c) →
      (∀ᵐ ω ∂μ, |V ω| ≤ c) ∧ ∀ t : ℝ, μ[fun ω => Real.exp (t * V ω) | m] ≤ᵐ[μ] fun _ => Real.exp (t ^ 2 * c ^ 2 / 8) := by
    intro m hm V Zf c hVi hZm hc hcond hlow hup
    letI : MeasurableSpace Ω := m0
    haveI : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
    have hZm' : Measurable Zf := hZm.mono hm le_rfl
    have hZi : Integrable Zf μ := by
      refine ((hVi.abs).add (integrable_const c)).mono' hZm'.aestronglyMeasurable ?_
      filter_upwards [hlow, hup] with ω h1 h2
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_le]
      constructor <;> linarith [abs_nonneg (V ω), neg_abs_le (V ω), le_abs_self (V ω)]
    have hW : Integrable (fun ω => Zf ω + c) μ := hZi.add (integrable_const c)
    have hZc : μ[Zf | m] = Zf := condExp_of_stronglyMeasurable hm hZm.stronglyMeasurable hZi
    have hWc : μ[fun ω => Zf ω + c | m] = fun ω => Zf ω + c :=
      condExp_of_stronglyMeasurable hm (hZm.stronglyMeasurable.add stronglyMeasurable_const) hW
    have h1 : ∀ᵐ ω ∂μ, Zf ω ≤ 0 := by
      have := condExp_mono (m := m) hZi hVi hlow
      filter_upwards [this, hcond] with ω h1 h2
      rw [hZc] at h1
      simpa [h2] using h1
    have h2 : ∀ᵐ ω ∂μ, 0 ≤ Zf ω + c := by
      have := condExp_mono (m := m) hVi hW hup
      filter_upwards [this, hcond] with ω h1 h2
      rw [hWc] at h1
      simpa [h2] using h1
    have hVb0 : ∀ᵐ ω ∂μ, |V ω| ≤ c := by
      filter_upwards [h1, h2, hlow, hup] with ω a b a1 b1
      rw [abs_le]; constructor <;> linarith
    refine ⟨hVb0, fun t => ?_⟩
    set β : Ω → ℝ := fun ω => (Real.exp (t * (Zf ω + c)) - Real.exp (t * Zf ω)) / c with hβ
    set α : Ω → ℝ := fun ω => Real.exp (t * Zf ω) - β ω * Zf ω with hα
    have hZb : ∀ᵐ ω ∂μ, |Zf ω| ≤ c := by
      filter_upwards [h1, h2] with ω a b
      rw [abs_le]; constructor <;> linarith
    have hE : ∀ x : ℝ, |x| ≤ c → Real.exp (t * x) ≤ Real.exp (|t| * c) := by
      intro x hx
      apply Real.exp_le_exp.2
      calc t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := abs_mul _ _
        _ ≤ |t| * c := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have hβm : Measurable β := by
      simp only [hβ]
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul (hZm'.add_const c))).sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul hZm'))).div_const c
    have hαm : Measurable α := by
      simp only [hα]
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul hZm')).sub (hβm.mul hZm')
    have hβm' : Measurable[m] β := by
      simp only [hβ]
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul (hZm.add_const c))).sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul hZm))).div_const c
    have hαm' : Measurable[m] α := by
      simp only [hα]
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul hZm)).sub (hβm'.mul hZm)
    set E : ℝ := Real.exp (|t| * c) with hEdef
    have hE0 : 0 < E := Real.exp_pos _
    have hβb : ∀ᵐ ω ∂μ, ‖β ω‖ ≤ 2 * E * c⁻¹ := by
      filter_upwards [hZb, h1, h2] with ω hb hneg hpos
      simp only [hβ, Real.norm_eq_abs]
      rcases hc.eq_or_lt with h0 | hcpos
      · subst h0; simp
      · rw [abs_div, abs_of_pos hcpos, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hc)
        have e1 := hE (Zf ω + c) (by rw [abs_of_nonneg hpos]; linarith)
        have e2 := hE (Zf ω) hb
        have p1 := Real.exp_pos (t * (Zf ω + c))
        have p2 := Real.exp_pos (t * Zf ω)
        rw [abs_le]; constructor <;> linarith
    have hαb : ∀ᵐ ω ∂μ, ‖α ω‖ ≤ 3 * E := by
      filter_upwards [hZb, hβb] with ω hb hbb
      simp only [hα, Real.norm_eq_abs]
      have e2 := hE (Zf ω) hb
      have p2 := Real.exp_pos (t * Zf ω)
      have hbb' : |β ω| ≤ 2 * E * c⁻¹ := by simpa using hbb
      have h3 : |β ω * Zf ω| ≤ 2 * E := by
        rw [abs_mul]
        calc |β ω| * |Zf ω| ≤ (2 * E * c⁻¹) * c := mul_le_mul hbb' hb (abs_nonneg _) (by positivity)
          _ ≤ 2 * E := by
              rcases hc.eq_or_lt with h0 | hcpos
              · subst h0; simp; positivity
              · rw [mul_assoc, inv_mul_cancel₀ hcpos.ne', mul_one]
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 h3]
    have hαint : Integrable α μ := Integrable.of_bound hαm.aestronglyMeasurable (3 * E) hαb
    have hβVint : Integrable (fun ω => β ω * V ω) μ := hVi.bdd_mul hβm.aestronglyMeasurable hβb
    have hVb : ∀ᵐ ω ∂μ, |V ω| ≤ c := hVb0
    have hexpint : Integrable (fun ω => Real.exp (t * V ω)) μ := by
      refine Integrable.of_bound ?_ E ?_
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hVi.aestronglyMeasurable
      · filter_upwards [hVb] with ω hb
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hE _ hb
    have hsumint : Integrable (fun ω => α ω + β ω * V ω) μ := hαint.add hβVint
    have hpt : ∀ᵐ ω ∂μ, Real.exp (t * V ω) ≤ α ω + β ω * V ω := by
      filter_upwards [hlow, hup] with ω a b
      exact lin (Zf ω) (V ω) t c hc a b
    have step1 := condExp_mono (m := m) hexpint hsumint hpt
    have step2 : μ[fun ω => α ω + β ω * V ω | m] =ᵐ[μ] fun ω => α ω := by
      have e1 := condExp_add (m := m) hαint hβVint
      have e2 : μ[α | m] = α := condExp_of_stronglyMeasurable hm hαm'.stronglyMeasurable hαint
      have e3 := condExp_mul_of_stronglyMeasurable_left (m := m) hβm'.stronglyMeasurable (g := V) hβVint hVi
      filter_upwards [e1, e3, hcond] with ω a b hc0
      simp only [Pi.add_apply] at a
      rw [e2] at a
      simp only [Pi.mul_apply] at b
      simp only [Pi.zero_apply] at hc0
      show μ[fun ω => α ω + β ω * V ω | m] ω = α ω
      have b' : μ[fun ω => β ω * V ω | m] ω = 0 := by
        rw [show (fun ω => β ω * V ω) = β * V from rfl, b, hc0]; simp
      rw [show (fun ω => α ω + β ω * V ω) = α + (fun ω => β ω * V ω) from rfl, a, b']
      simp
    have step3 : ∀ᵐ ω ∂μ, α ω ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
      filter_upwards [hZb, h1, h2] with ω hb hneg hpos
      rcases hc.eq_or_lt with h0 | hcpos
      · subst h0
        have : Zf ω = 0 := by rw [abs_le] at hb; linarith [hb.1, hb.2]
        simp [hα, hβ, this]
      · have hp0 : 0 ≤ -Zf ω / c := div_nonneg (by linarith) hc
        have hp1 : -Zf ω / c ≤ 1 := by rw [div_le_one hcpos]; linarith
        have := twopt (-Zf ω / c) c t hp0 hp1 hc
        refine le_trans (le_of_eq ?_) this
        simp only [hα, hβ]
        have e1 : -(-Zf ω / c) * c = Zf ω := by field_simp
        have e2 : (1 - -Zf ω / c) * c = Zf ω + c := by field_simp; ring
        rw [e1, e2]
        field_simp
        ring
    exact (step1.trans step2.le).trans (step3.mono fun ω h => h)
  have tail : ∀ (G : ℕ → MeasurableSpace Ω) (V Z : ℕ → Ω → ℝ) (c : ℕ → ℝ) (n : ℕ),
      (∀ i, G i ≤ m0) →
      (∀ i < n, Integrable (V i) μ) → (∀ i < n, Measurable[G i] (Z i)) → (∀ i < n, 0 ≤ c i) →
      (∀ i < n, μ[V i | G i] =ᵐ[μ] 0) → (∀ i < n, ∀ᵐ ω ∂μ, Z i ω ≤ V i ω) →
      (∀ i < n, ∀ᵐ ω ∂μ, V i ω ≤ Z i ω + c i) → (∀ i < n, ∀ j < i, Measurable[G i] (V j)) →
      ∀ ε : ℝ, 0 < ε → μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, V i ω}
        ≤ Real.exp (-2 * ε ^ 2 / ∑ i ∈ Finset.range n, c i ^ 2) := by
    intro G V Z c n hG hVi hZm hc hcond hlow hup hpast ε hε
    letI : MeasurableSpace Ω := m0
    have hVb : ∀ i < n, ∀ᵐ ω ∂μ, |V i ω| ≤ c i := fun i hi =>
      (core (G i) (hG i) (V i) (Z i) (c i) (hVi i hi) (hZm i hi) (hc i hi) (hcond i hi) (hlow i hi) (hup i hi)).1
    have hSb : ∀ k ≤ n, ∀ᵐ ω ∂μ, |∑ i ∈ Finset.range k, V i ω| ≤ ∑ i ∈ Finset.range k, c i := by
      intro k hk
      have : ∀ᵐ ω ∂μ, ∀ i, i < k → |V i ω| ≤ c i := by
        rw [ae_all_iff]; intro i
        by_cases hik : i < k
        · filter_upwards [hVb i (lt_of_lt_of_le hik hk)] with ω h _
          exact h
        · exact Filter.Eventually.of_forall (fun ω h => absurd h hik)
      filter_upwards [this] with ω h
      calc |∑ i ∈ Finset.range k, V i ω| ≤ ∑ i ∈ Finset.range k, |V i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range k, c i := Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.1 hi))
    have hint : ∀ k ≤ n, ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) μ := by
      intro k hk lam
      refine Integrable.of_bound (C := Real.exp (|lam| * ∑ i ∈ Finset.range k, c i)) ?_ ?_
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum _ (fun i hi => (hVi i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)).aestronglyMeasurable))
      · filter_upwards [hSb k hk] with ω h
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.2
        calc lam * ∑ i ∈ Finset.range k, V i ω ≤ |lam * ∑ i ∈ Finset.range k, V i ω| := le_abs_self _
          _ = |lam| * |∑ i ∈ Finset.range k, V i ω| := abs_mul _ _
          _ ≤ |lam| * ∑ i ∈ Finset.range k, c i := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have hmgf : ∀ k ≤ n, ∀ lam : ℝ, ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) ∂μ
        ≤ Real.exp (lam ^ 2 * (∑ i ∈ Finset.range k, c i ^ 2) / 8) := by
      intro k
      induction k with
      | zero => intro _ lam; simp
      | succ k ih =>
        intro hk lam
        have hkn : k < n := hk
        have ihk := ih hkn.le lam
        have hSm : Measurable[G k] (fun ω => ∑ i ∈ Finset.range k, V i ω) := by
          have := Finset.measurable_sum (Finset.range k) (fun i hi => hpast k hkn i (Finset.mem_range.1 hi))
          convert this using 1
        have hgm : StronglyMeasurable[G k] (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) :=
          (Real.continuous_exp.measurable.comp (measurable_const.mul hSm)).stronglyMeasurable
        haveI : IsFiniteMeasure (μ.trim (hG k)) := isFiniteMeasure_trim (hG k)
        have hh : Integrable (fun ω => Real.exp (lam * V k ω)) μ := by
          refine Integrable.of_bound (C := Real.exp (|lam| * c k)) ?_ ?_
          · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
              (hVi k hkn).aestronglyMeasurable
          · filter_upwards [hVb k hkn] with ω h
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            apply Real.exp_le_exp.2
            calc lam * V k ω ≤ |lam * V k ω| := le_abs_self _
              _ = |lam| * |V k ω| := abs_mul _ _
              _ ≤ |lam| * c k := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        have hg : Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) μ := hint k hkn.le lam
        have hgh : Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) * Real.exp (lam * V k ω)) μ := by
          have := hint (k + 1) hk lam
          refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
          simp only [Finset.sum_range_succ, mul_add, Real.exp_add]
        have hcexp := (core (G k) (hG k) (V k) (Z k) (c k) (hVi k hkn) (hZm k hkn) (hc k hkn) (hcond k hkn)
          (hlow k hkn) (hup k hkn)).2 lam
        set g : Ω → ℝ := fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) with hgdef
        set h : Ω → ℝ := fun ω => Real.exp (lam * V k ω) with hhdef
        have e1 : ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range (k + 1), V i ω) ∂μ = ∫ ω, g ω * h ω ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only [hgdef, hhdef, Finset.sum_range_succ, mul_add, Real.exp_add]
        have e2 := integral_condExp (μ := μ) (m := G k) (hG k) (f := g * h)
        have e3 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := G k) hgm (g := h) hgh hh
        set K : ℝ := Real.exp (lam ^ 2 * c k ^ 2 / 8) with hK
        have hcint : Integrable (μ[g * h | G k]) μ := integrable_condExp
        have hrhs : Integrable (g * μ[h | G k]) μ := hcint.congr e3
        have hKint : Integrable (fun ω => g ω * K) μ := hg.mul_const K
        have hle : (g * μ[h | G k]) ≤ᵐ[μ] fun ω => g ω * K := by
          filter_upwards [hcexp] with ω hω
          exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
        calc ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range (k + 1), V i ω) ∂μ
            = ∫ ω, g ω * h ω ∂μ := e1
          _ = ∫ ω, (μ[g * h | G k]) ω ∂μ := by rw [e2]; rfl
          _ = ∫ ω, (g * μ[h | G k]) ω ∂μ := integral_congr_ae e3
          _ ≤ ∫ ω, g ω * K ∂μ := integral_mono_ae hrhs hKint hle
          _ = (∫ ω, g ω ∂μ) * K := integral_mul_const _ _
          _ ≤ Real.exp (lam ^ 2 * (∑ i ∈ Finset.range k, c i ^ 2) / 8) * K :=
              mul_le_mul_of_nonneg_right ihk (Real.exp_pos _).le
          _ = Real.exp (lam ^ 2 * (∑ i ∈ Finset.range (k + 1), c i ^ 2) / 8) := by
              rw [hK, ← Real.exp_add, Finset.sum_range_succ]
              congr 1
              ring
    have hCnn : 0 ≤ ∑ i ∈ Finset.range n, c i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rcases hCnn.eq_or_lt with h0 | hCpos
    · rw [← h0]
      simp only [div_zero, Real.exp_zero]
      exact measureReal_le_one
    · set C : ℝ := ∑ i ∈ Finset.range n, c i ^ 2 with hCdef
      set lam : ℝ := 4 * ε / C with hlam
      have hlam0 : 0 ≤ lam := by positivity
      have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ i ∈ Finset.range n, V i ω)
        ε hlam0 (hint n le_rfl lam)
      calc μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, V i ω}
          ≤ Real.exp (-lam * ε) * ProbabilityTheory.mgf (fun ω => ∑ i ∈ Finset.range n, V i ω) μ lam := hch
        _ ≤ Real.exp (-lam * ε) * Real.exp (lam ^ 2 * C / 8) :=
            mul_le_mul_of_nonneg_left (by simpa [ProbabilityTheory.mgf, hCdef] using hmgf n le_rfl lam) (Real.exp_pos _).le
        _ = Real.exp (-2 * ε ^ 2 / C) := by
            rw [← Real.exp_add]
            congr 1
            rw [hlam]
            field_simp
            ring
  have hshift : ∀ (f : ℕ → ℝ) (T : ℕ), ∑ t ∈ Finset.Icc 1 T, f t = ∑ i ∈ Finset.range T, f (i + 1) := by
    intro f T
    induction T with
    | zero => simp
    | succ T ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · subst hT0
    have : ({ω | ∑ t ∈ Finset.Icc 1 0, M t ω ≤ b * Real.sqrt (2 * ((0 : ℕ) : ℝ) * Real.log (1 / θ))} : Set Ω) = Set.univ := by
      ext ω; simp
    rw [this]
    simp only [measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  set V : ℕ → Ω → ℝ := fun i ω => M (i + 1) ω with hV
  set ε0 : ℝ := b * Real.sqrt (2 * (T : ℝ) * Real.log (1 / θ)) with hε0
  have hTpos' : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hlog : 0 < Real.log (1 / θ) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hθ).2 hθ1)
  have hε0pos : 0 < ε0 := by
    simp only [hε0]
    exact mul_pos hb (Real.sqrt_pos.2 (by positivity))
  have hmem : ∀ i < T, i + 1 ∈ Finset.Icc 1 T := fun i hi => by simp; omega
  have hVi : ∀ i < T, Integrable (V i) μ := by
    intro i hi
    refine Integrable.of_bound ((hmeas (i + 1) (hmem i hi)).mono (ℱ.le _)).aestronglyMeasurable b ?_
    filter_upwards [hbdd (i + 1) (hmem i hi)] with ω h
    simpa [hV] using h
  have hZm : ∀ i < T, Measurable[ℱ i] (fun _ : Ω => -b) := fun i _ => measurable_const
  have hcond : ∀ i < T, μ[V i | ℱ i] =ᵐ[μ] 0 := by
    intro i hi
    have := hmart (i + 1) (hmem i hi)
    simpa [hV] using this
  have hlow : ∀ i < T, ∀ᵐ ω ∂μ, -b ≤ V i ω := by
    intro i hi
    filter_upwards [hbdd (i + 1) (hmem i hi)] with ω h
    exact (abs_le.1 h).1
  have hup : ∀ i < T, ∀ᵐ ω ∂μ, V i ω ≤ -b + 2 * b := by
    intro i hi
    filter_upwards [hbdd (i + 1) (hmem i hi)] with ω h
    have := (abs_le.1 h).2
    simp only [hV]
    linarith
  have hpast : ∀ i < T, ∀ j < i, Measurable[ℱ i] (V j) := by
    intro i hi j hj
    exact (hmeas (j + 1) (hmem j (by omega))).measurable.mono (ℱ.mono (by omega)) le_rfl
  have h := tail (fun i => ℱ i) V (fun _ _ => -b) (fun _ => 2 * b) T (fun i => ℱ.le i) hVi hZm
    (fun _ _ => by positivity) hcond hlow hup hpast ε0 hε0pos
  have hC : ∑ i ∈ Finset.range T, (2 * b) ^ 2 = T * (2 * b) ^ 2 := by simp
  have hε02 : ε0 ^ 2 = b ^ 2 * (2 * T * Real.log (1 / θ)) := by
    simp only [hε0]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hbound : Real.exp (-2 * ε0 ^ 2 / ∑ i ∈ Finset.range T, (2 * b) ^ 2) = θ := by
    rw [hC, hε02]
    have : -2 * (b ^ 2 * (2 * (T : ℝ) * Real.log (1 / θ))) / ((T : ℝ) * (2 * b) ^ 2) = -Real.log (1 / θ) := by
      field_simp
    rw [this, Real.exp_neg, Real.exp_log (one_div_pos.2 hθ), one_div, inv_inv]
  rw [hbound] at h
  set S : Set Ω := {ω | ∑ t ∈ Finset.Icc 1 T, M t ω ≤ ε0} with hS
  have hMm : ∀ t ∈ Finset.Icc 1 T, Measurable (M t) := fun t ht => ((hmeas t ht).mono (ℱ.le t)).measurable
  have hmeasS : MeasurableSet S := by
    have : Measurable (fun ω => ∑ t ∈ Finset.Icc 1 T, M t ω) := by
      have := Finset.measurable_sum (Finset.Icc 1 T) hMm
      convert this using 1
    exact measurableSet_le this measurable_const
  have hset : Sᶜ ⊆ {ω | ε0 ≤ ∑ i ∈ Finset.range T, V i ω} := by
    intro ω hω
    simp only [hS, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
    rw [hshift (fun t => M t ω) T] at hω
    simp only [Set.mem_setOf_eq, hV]
    exact hω.le
  have h1 : μ.real Sᶜ ≤ θ := (measureReal_mono hset).trans h
  have h2 : μ.real S = 1 - μ.real Sᶜ := by
    rw [probReal_compl_eq_one_sub hmeasS]; ring
  calc ENNReal.ofReal (1 - θ) ≤ ENNReal.ofReal (μ.real S) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = μ S := ENNReal.ofReal_toReal (measure_ne_top _ _)


end PureDPQR

