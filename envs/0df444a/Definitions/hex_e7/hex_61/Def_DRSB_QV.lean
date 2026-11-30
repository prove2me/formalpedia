-- Prove2me | Definitions.hex_e7.hex_61.Def_DRSB_QV
-- name    : DRSB_QV
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:42:25.169814+00:00
-- url     : https://prove2.me/theorems/e7610de2-57d7-5430-82c4-8e2cb34d5b95
-- title:
--   Almost-sure convergence of dyadic quadratic variation
-- statement:
--   For $X=x_0+M-\int_0^\cdot b$ with bounded $b$, the dyadic sums of squared increments of $X$ over $[s,t]$ converge almost surely to $\int_s^t a_u\,du$.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_b4.hex_40.Def_DRSB_SICore
import Definitions.hex_4c.hex_a2.Def_DRSB_SILin
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DRS
namespace MD
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
noncomputable def dyQV (D : MD T 𝓕 Q) (X : Set.Icc (0 : ℝ) T → Ω → ℝ) (s t : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ n),
    (X (D.pr (s + (i + 1) * (t - s) / 2 ^ n)) ω - X (D.pr (s + i * (t - s) / 2 ^ n)) ω) ^ 2
section qvaux
lemma qv_a_meas (D : MD T 𝓕 Q) (ω : Ω) : Measurable (fun x : ℝ => D.a (D.pr x) ω) := by
  have h1 : Measurable[Subtype.instMeasurableSpace.prod (𝓕 D.tT)]
      (fun p : Set.Iic D.tT × Ω => D.a p.1 p.2) := (D.a_prog D.tT).measurable
  have h3 : Measurable (fun x : Set.Iic D.tT => D.a x ω) :=
    h1.comp (@measurable_prodMk_right _ _ _ (𝓕 D.tT) ω)
  have hg : Measurable (fun x : ℝ => (⟨D.pr x, by
      show (D.pr x : ℝ) ≤ T
      exact (D.pr x).2.2⟩ : Set.Iic D.tT)) :=
    (continuous_projIcc.measurable).subtype_mk
  exact h3.comp hg
lemma qv_a_ii (D : MD T 𝓕 Q) (ω : Ω) (p q : ℝ) :
    IntervalIntegrable (fun x : ℝ => D.a (D.pr x) ω) volume p q := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := D.S) (by simp) ?_ ?_
  · exact (qv_a_meas D ω).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (D.a_nonneg _ _)]
    exact D.a_le _ _
lemma qv_A_sub (D : MD T 𝓕 Q) (ω : Ω) (p q : ℝ) (hpq : p ≤ q) :
    0 ≤ D.A q ω - D.A p ω ∧ D.A q ω - D.A p ω ≤ D.S * (q - p) := by
  have hsub : D.A q ω - D.A p ω = ∫ x in p..q, D.a (D.pr x) ω := by
    unfold A
    rw [intervalIntegral.integral_interval_sub_left (qv_a_ii D ω 0 q) (qv_a_ii D ω 0 p)]
  rw [hsub]
  constructor
  · exact intervalIntegral.integral_nonneg hpq fun x _ => D.a_nonneg _ _
  · have := intervalIntegral.integral_mono_on hpq (qv_a_ii D ω p q)
      (intervalIntegrable_const (c := D.S)) (fun x _ => D.a_le (D.pr x) ω)
    simpa [mul_comm] using this
lemma qv_A_zero (D : MD T 𝓕 Q) (ω : Ω) : D.A 0 ω = 0 := by simp [A]
lemma qv_A_sm (D : MD T 𝓕 Q) (u : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable[𝓕 u] (fun ω => D.A u ω) := by
  have h1 := D.mart.stronglyMeasurable u
  have h2 := D.mart2.stronglyMeasurable u
  have : (fun ω => D.A u ω) = fun ω => D.M u ω ^ 2 - (D.M u ω ^ 2 -
      ∫ s in (0 : ℝ)..(u : ℝ), D.a (Set.projIcc 0 T D.hT.le s) ω) := by
    funext ω; simp only [A, pr]; ring_nf
  rw [this]
  exact (h1.pow 2).sub h2
lemma qv_A_bd (D : MD T 𝓕 Q) (u : ℝ) (hu : 0 ≤ u) (ω : Ω) :
    0 ≤ D.A u ω ∧ D.A u ω ≤ D.S * u := by
  have := qv_A_sub D ω 0 u hu
  rw [qv_A_zero, sub_zero, sub_zero] at this
  exact this
lemma qv_A_int [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u : Set.Icc (0 : ℝ) T) :
    Integrable (fun ω => D.A u ω) Q := by
  refine Integrable.of_bound ((qv_A_sm D u).mono (𝓕.le u)).aestronglyMeasurable (D.S * u) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  have := qv_A_bd D u u.2.1 ω
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2
lemma qv_Msq_int [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u : Set.Icc (0 : ℝ) T) :
    Integrable (fun ω => D.M u ω ^ 2) Q := by
  have h := (D.mart2.integrable u).add (qv_A_int D u)
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply, A, pr]; ring_nf
lemma qv_M_L2 [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u : Set.Icc (0 : ℝ) T) :
    MemLp (D.M u) 2 Q :=
  (memLp_two_iff_integrable_sq
    ((D.mart.stronglyMeasurable u).mono (𝓕.le u)).aestronglyMeasurable).2 (qv_Msq_int D u)
lemma qv_condY [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u v : Set.Icc (0 : ℝ) T)
    (huv : u ≤ v) :
    Q[fun ω => (D.M v ω - D.M u ω) ^ 2 - (D.A v ω - D.A u ω) | 𝓕 u] =ᵐ[Q] 0 := by
  set N : Set.Icc (0 : ℝ) T → Ω → ℝ := fun t ω => D.M t ω ^ 2 -
    ∫ s in (0 : ℝ)..(t : ℝ), D.a (Set.projIcc 0 T D.hT.le s) ω with hN
  have hNm : Martingale N 𝓕 Q := D.mart2
  have hY : (fun ω => (D.M v ω - D.M u ω) ^ 2 - (D.A v ω - D.A u ω)) =
      (N v - N u) - (2 : ℝ) • (D.M u * (D.M v - D.M u)) := by
    funext ω; simp only [hN, A, pr, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring_nf
  have i1 : Integrable (N v - N u) Q := (hNm.integrable v).sub (hNm.integrable u)
  have iM : Integrable (D.M v - D.M u) Q := (D.mart.integrable v).sub (D.mart.integrable u)
  have i2 : Integrable (D.M u * (D.M v - D.M u)) Q :=
    (qv_M_L2 D u).integrable_mul ((qv_M_L2 D v).sub (qv_M_L2 D u))
  rw [hY]
  have e1 := condExp_sub i1 (i2.smul (2 : ℝ)) (𝓕 u)
  have e2 := condExp_sub (hNm.integrable v) (hNm.integrable u) (𝓕 u)
  rw [condExp_of_stronglyMeasurable (𝓕.le u) (hNm.stronglyMeasurable u) (hNm.integrable u)]
    at e2
  have e3 := condExp_smul (μ := Q) (2 : ℝ) (D.M u * (D.M v - D.M u)) (𝓕 u)
  have e4 := condExp_mul_of_stronglyMeasurable_left (D.mart.stronglyMeasurable u) i2 iM
  have e5 := condExp_sub (D.mart.integrable v) (D.mart.integrable u) (𝓕 u)
  rw [condExp_of_stronglyMeasurable (𝓕.le u) (D.mart.stronglyMeasurable u)
    (D.mart.integrable u)] at e5
  filter_upwards [e1, e2, e3, e4, e5, hNm.condExp_ae_eq huv, D.mart.condExp_ae_eq huv]
    with ω h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, h6, Pi.smul_apply, h4, Pi.mul_apply, h5,
    Pi.sub_apply, h7]
  simp
lemma qv_x4_le (x : ℝ) : x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp _ (abs_nonneg x) 4
  have h4 : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [h4] at h
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; linarith [Real.exp_pos (-x)]
    · rw [h1]; linarith [Real.exp_pos x]
  linarith
lemma qv_M_meas (D : MD T 𝓕 Q) (u : Set.Icc (0 : ℝ) T) : Measurable (D.M u) :=
  ((D.mart.stronglyMeasurable u).mono (𝓕.le u)).measurable
lemma qv_S_nonneg [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) : 0 ≤ D.S := by
  obtain ⟨ω, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := Q) (s := Set.univ) (by simp)
  exact (D.a_nonneg D.t0 ω).trans (D.a_le D.t0 ω)
lemma qv_exp_lint [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u v : Set.Icc (0 : ℝ) T)
    (huv : u ≤ v) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (D.M v ω - D.M u ω))) ∂Q
      ≤ ENNReal.ofReal (Real.exp (c ^ 2 / 2 * (D.S * ((v : ℝ) - u)))) := by
  have hl := D.lexp u v huv (fun _ => c) stronglyMeasurable_const |c| (fun _ => le_rfl)
    Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ] at hl
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (D.M v ω - D.M u ω))) ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (D.M v ω - D.M u ω) - c ^ 2 / 2 *
          (D.A v ω - D.A u ω))) * ENNReal.ofReal (Real.exp (c ^ 2 / 2 * (D.S * ((v : ℝ) - u))))
          ∂Q := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h1 := (qv_A_sub D ω u v huv).2
        have h2 : 0 ≤ c ^ 2 / 2 := by positivity
        nlinarith
    _ = ENNReal.ofReal (Real.exp (c ^ 2 / 2 * (D.S * ((v : ℝ) - u)))) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hl, one_mul]
lemma qv_exp_int [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u v : Set.Icc (0 : ℝ) T)
    (huv : u ≤ v) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * (D.M v ω - D.M u ω))) Q ∧
    ∫ ω, Real.exp (c * (D.M v ω - D.M u ω)) ∂Q ≤ Real.exp (c ^ 2 / 2 * (D.S * ((v : ℝ) - u))) := by
  have hm : Measurable (fun ω => Real.exp (c * (D.M v ω - D.M u ω))) :=
    (measurable_const.mul ((qv_M_meas D v).sub (qv_M_meas D u))).exp
  have hnn : 0 ≤ᵐ[Q] fun ω => Real.exp (c * (D.M v ω - D.M u ω)) :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  have hl := qv_exp_lint D u v huv c
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hl
lemma qv_mom4 [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u v : Set.Icc (0 : ℝ) T)
    (huv : u ≤ v) :
    Integrable (fun ω => (D.M v ω - D.M u ω) ^ 4) Q ∧
    ∫ ω, (D.M v ω - D.M u ω) ^ 4 ∂Q ≤ 48 * Real.exp 1 * ((D.S + 1) * ((v : ℝ) - u)) ^ 2 := by
  have hS := qv_S_nonneg D
  rcases eq_or_lt_of_le (show (u : ℝ) ≤ v from huv) with h | h
  · have : u = v := Subtype.ext h
    subst this
    simp
  set w := (D.S + 1) * ((v : ℝ) - u) with hw
  have wpos : 0 < w := mul_pos (by linarith) (by linarith)
  set c0 := 1 / Real.sqrt w with hc0
  have hc2 : c0 ^ 2 = 1 / w := by
    rw [hc0, div_pow, Real.sq_sqrt wpos.le, one_pow]
  have hc4 : c0 ^ 4 = 1 / w ^ 2 := by
    rw [show c0 ^ 4 = (c0 ^ 2) ^ 2 by ring, hc2]; ring_nf
  have hpt : ∀ ω, (D.M v ω - D.M u ω) ^ 4 ≤ 24 * w ^ 2 *
      (Real.exp (c0 * (D.M v ω - D.M u ω)) + Real.exp ((-c0) * (D.M v ω - D.M u ω))) := by
    intro ω
    have h1 := qv_x4_le (c0 * (D.M v ω - D.M u ω))
    have h2 : (c0 * (D.M v ω - D.M u ω)) ^ 4 = (D.M v ω - D.M u ω) ^ 4 / w ^ 2 := by
      rw [mul_pow, hc4]; ring
    have hw2 : 0 < w ^ 2 := by positivity
    rw [h2, div_le_iff₀ hw2] at h1
    rw [neg_mul]
    linarith
  obtain ⟨i1, b1⟩ := qv_exp_int D u v huv c0
  obtain ⟨i2, b2⟩ := qv_exp_int D u v huv (-c0)
  have idom := (i1.add i2).const_mul (24 * w ^ 2)
  have hm : AEStronglyMeasurable (fun ω => (D.M v ω - D.M u ω) ^ 4) Q :=
    (((qv_M_meas D v).sub (qv_M_meas D u)).pow_const 4).aestronglyMeasurable
  have hint : Integrable (fun ω => (D.M v ω - D.M u ω) ^ 4) Q := by
    refine idom.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt ω
  refine ⟨hint, ?_⟩
  have hb : c0 ^ 2 / 2 * (D.S * ((v : ℝ) - u)) ≤ 1 := by
    rw [hc2]
    have : D.S * ((v : ℝ) - u) ≤ w := by rw [hw]; nlinarith
    rw [div_div, one_div_mul_eq_div, div_le_one (by positivity)]
    linarith
  have hb' : (-c0) ^ 2 / 2 * (D.S * ((v : ℝ) - u)) ≤ 1 := by rw [neg_sq]; exact hb
  calc ∫ ω, (D.M v ω - D.M u ω) ^ 4 ∂Q
      ≤ ∫ ω, 24 * w ^ 2 * (Real.exp (c0 * (D.M v ω - D.M u ω)) +
          Real.exp ((-c0) * (D.M v ω - D.M u ω))) ∂Q :=
        integral_mono hint idom hpt
    _ = 24 * w ^ 2 * (∫ ω, Real.exp (c0 * (D.M v ω - D.M u ω)) ∂Q +
          ∫ ω, Real.exp ((-c0) * (D.M v ω - D.M u ω)) ∂Q) := by
        rw [integral_const_mul, integral_add i1 i2]
    _ ≤ 24 * w ^ 2 * (Real.exp 1 + Real.exp 1) := by
        gcongr
        · exact b1.trans (Real.exp_le_exp.2 hb)
        · exact b2.trans (Real.exp_le_exp.2 hb')
    _ = 48 * Real.exp 1 * w ^ 2 := by ring
noncomputable def qvY (D : MD T 𝓕 Q) (u v : Set.Icc (0 : ℝ) T) (ω : Ω) : ℝ :=
  (D.M v ω - D.M u ω) ^ 2 - (D.A v ω - D.A u ω)
lemma qv_Y_sm (D : MD T 𝓕 Q) (u v : Set.Icc (0 : ℝ) T) (huv : u ≤ v) :
    StronglyMeasurable[𝓕 v] (qvY D u v) := by
  have hMv := D.mart.stronglyMeasurable v
  have hMu := (D.mart.stronglyMeasurable u).mono (𝓕.mono huv)
  have hAv := qv_A_sm D v
  have hAu := (qv_A_sm D u).mono (𝓕.mono huv)
  exact ((hMv.sub hMu).pow 2).sub (hAv.sub hAu)
lemma qv_Y_L2 [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u v : Set.Icc (0 : ℝ) T)
    (huv : u ≤ v) :
    MemLp (qvY D u v) 2 Q ∧
    ∫ ω, qvY D u v ω ^ 2 ∂Q ≤ (96 * Real.exp 1 + 2) * ((D.S + 1) * ((v : ℝ) - u)) ^ 2 := by
  obtain ⟨i4, b4⟩ := qv_mom4 D u v huv
  have hS := qv_S_nonneg D
  have hvu : 0 ≤ (v : ℝ) - u := sub_nonneg.2 huv
  set da := D.S * ((v : ℝ) - u) with hda
  have hpt : ∀ ω, qvY D u v ω ^ 2 ≤ 2 * (D.M v ω - D.M u ω) ^ 4 + 2 * da ^ 2 := by
    intro ω
    have h := qv_A_sub D ω u v huv
    unfold qvY
    nlinarith [sq_nonneg ((D.M v ω - D.M u ω) ^ 2 + (D.A v ω - D.A u ω))]
  have hm : AEStronglyMeasurable (qvY D u v) Q :=
    ((qv_Y_sm D u v huv).mono (𝓕.le v)).aestronglyMeasurable
  have idom : Integrable (fun ω => 2 * (D.M v ω - D.M u ω) ^ 4 + 2 * da ^ 2) Q :=
    (i4.const_mul 2).add (integrable_const _)
  have hsq : Integrable (fun ω => qvY D u v ω ^ 2) Q := by
    refine idom.mono' (hm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt ω
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hsq, ?_⟩
  have hda_le : da ≤ (D.S + 1) * ((v : ℝ) - u) := by rw [hda]; nlinarith
  have hda0 : 0 ≤ da := by rw [hda]; positivity
  calc ∫ ω, qvY D u v ω ^ 2 ∂Q ≤ ∫ ω, (2 * (D.M v ω - D.M u ω) ^ 4 + 2 * da ^ 2) ∂Q :=
        integral_mono hsq idom hpt
    _ = 2 * ∫ ω, (D.M v ω - D.M u ω) ^ 4 ∂Q + 2 * da ^ 2 := by
        rw [integral_add (i4.const_mul 2) (integrable_const _), integral_const_mul]
        simp
    _ ≤ (96 * Real.exp 1 + 2) * ((D.S + 1) * ((v : ℝ) - u)) ^ 2 := by
        have : da ^ 2 ≤ ((D.S + 1) * ((v : ℝ) - u)) ^ 2 := pow_le_pow_left₀ hda0 hda_le 2
        nlinarith
lemma qv_condY' [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (u v : Set.Icc (0 : ℝ) T)
    (huv : u ≤ v) : Q[qvY D u v | 𝓕 u] =ᵐ[Q] 0 :=
  qv_condY D u v huv
lemma qv_orth [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (a b c e : Set.Icc (0 : ℝ) T)
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) :
    ∫ ω, qvY D a b ω * qvY D c e ω ∂Q = 0 := by
  have hm : StronglyMeasurable[𝓕 c] (qvY D a b) := (qv_Y_sm D a b hab).mono (𝓕.mono hbc)
  have hint : Integrable (qvY D a b * qvY D c e) Q :=
    (qv_Y_L2 D a b hab).1.integrable_mul (qv_Y_L2 D c e hce).1
  have hY : Integrable (qvY D c e) Q := (qv_Y_L2 D c e hce).1.integrable one_le_two
  have e1 := condExp_mul_of_stronglyMeasurable_left hm hint hY
  have e2 := qv_condY' D c e hce
  show ∫ ω, (qvY D a b * qvY D c e) ω ∂Q = 0
  calc ∫ ω, (qvY D a b * qvY D c e) ω ∂Q
      = ∫ ω, (Q[qvY D a b * qvY D c e | 𝓕 c]) ω ∂Q := (integral_condExp (𝓕.le c)).symm
    _ = ∫ ω, (qvY D a b * Q[qvY D c e | 𝓕 c]) ω ∂Q := integral_congr_ae e1
    _ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [e2] with ω h
        simp [Pi.mul_apply, h]
lemma qv_sum_sq [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (v : ℕ → Set.Icc (0 : ℝ) T)
    (hv : Monotone v) (m : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range m, qvY D (v i) (v (i + 1)) ω) ^ 2 ∂Q
      = ∑ i ∈ Finset.range m, ∫ ω, qvY D (v i) (v (i + 1)) ω ^ 2 ∂Q := by
  have hL2 : ∀ i, MemLp (qvY D (v i) (v (i + 1))) 2 Q := fun i =>
    (qv_Y_L2 D (v i) (v (i + 1)) (hv (Nat.le_succ i))).1
  have hexp : ∀ ω, (∑ i ∈ Finset.range m, qvY D (v i) (v (i + 1)) ω) ^ 2 =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        qvY D (v i) (v (i + 1)) ω * qvY D (v j) (v (j + 1)) ω := by
    intro ω; rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  have hi : ∀ i j, Integrable (fun ω => qvY D (v i) (v (i + 1)) ω * qvY D (v j) (v (j + 1)) ω) Q :=
    fun i j => (hL2 i).integrable_mul (hL2 j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_eq_single i]
  · simp only [sq]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · have : (fun ω => qvY D (v i) (v (i + 1)) ω * qvY D (v j) (v (j + 1)) ω) =
          fun ω => qvY D (v j) (v (j + 1)) ω * qvY D (v i) (v (i + 1)) ω := by
        funext ω; ring
      rw [this]
      exact qv_orth D _ _ _ _ (hv (Nat.le_succ j)) (hv h) (hv (Nat.le_succ i))
    · exact qv_orth D _ _ _ _ (hv (Nat.le_succ i)) (hv h) (hv (Nat.le_succ j))
  · intro h; exact absurd hi' h
omit mΩ in
lemma qv_b_ii (b : ℝ → Ω → ℝ) (Bb : ℝ) (hb : ∀ s ω, |b s ω| ≤ Bb)
    (hbm : ∀ ω, Measurable (fun s => b s ω)) (ω : Ω) (p q : ℝ) :
    IntervalIntegrable (fun x : ℝ => b x ω) volume p q := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := Bb) (by simp) ?_ ?_
  · exact (hbm ω).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    exact hb x ω
lemma qv_term_bd (x y c r : ℝ) (hr : 0 < r) (hy : |y| ≤ c) :
    |(x - y) ^ 2 - x ^ 2| ≤ r * x ^ 2 + c ^ 2 / r + c ^ 2 := by
  have hy2 : y ^ 2 ≤ c ^ 2 := by
    have := sq_abs y
    nlinarith [abs_nonneg y]
  have h2 : 2 * |x| * |y| ≤ r * x ^ 2 + y ^ 2 / r := by
    rw [← sub_nonneg]
    have : r * x ^ 2 + y ^ 2 / r - 2 * |x| * |y| = (r * |x| - |y|) ^ 2 / r := by
      field_simp
      rw [← sq_abs x, ← sq_abs y]
      ring
    rw [this]; positivity
  have h3 : y ^ 2 / r ≤ c ^ 2 / r := div_le_div_of_nonneg_right hy2 hr.le
  have : (x - y) ^ 2 - x ^ 2 = y ^ 2 - 2 * x * y := by ring
  rw [this]
  calc |y ^ 2 - 2 * x * y| ≤ |y ^ 2| + |2 * x * y| := abs_sub _ _
    _ = y ^ 2 + 2 * |x| * |y| := by rw [abs_of_nonneg (sq_nonneg y), abs_mul, abs_mul]; norm_num
    _ ≤ r * x ^ 2 + c ^ 2 / r + c ^ 2 := by linarith
end qvaux
theorem dyQV_tendsto [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (X : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (b : ℝ → Ω → ℝ) (Bb : ℝ) (hb : ∀ s ω, |b s ω| ≤ Bb)
    (hbm : ∀ ω, Measurable (fun s => b s ω)) (x0 : Ω → ℝ)
    (hX : ∀ t ω, X t ω = x0 ω + D.M t ω - ∫ u in (0 : ℝ)..(t : ℝ), b u ω)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∀ᵐ ω ∂Q, Tendsto (fun n => D.dyQV X s t n ω) atTop (𝓝 (D.A t ω - D.A s ω)) := by
  classical
  rcases eq_or_lt_of_le hst with hst' | hst'
  · subst hst'
    refine Filter.Eventually.of_forall fun ω => ?_
    have h0 : ∀ n, D.dyQV X s s n ω = 0 := fun n => by simp [dyQV]
    simp only [h0, sub_self]
    exact tendsto_const_nhds
  have hts : 0 < t - s := sub_pos.2 hst'
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ → Set.Icc (0 : ℝ) T,
      ∀ n i, u n i = D.pr (s + (i : ℝ) * (t - s) / 2 ^ n) := ⟨_, fun _ _ => rfl⟩
  have hcoe : ∀ n i, i ≤ 2 ^ n →
      ((u n i : Set.Icc (0 : ℝ) T) : ℝ) = s + (i : ℝ) * (t - s) / 2 ^ n := by
    intro n i hi
    have hle : (i : ℝ) * (t - s) / 2 ^ n ≤ t - s := by
      rw [div_le_iff₀ (by positivity)]
      have : (i : ℝ) ≤ 2 ^ n := by exact_mod_cast hi
      nlinarith
    have h0 : 0 ≤ (i : ℝ) * (t - s) / 2 ^ n := by positivity
    rw [hu]
    unfold pr
    rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  have hmono : ∀ n, Monotone (u n) := by
    intro n i j hij
    rw [hu, hu]
    apply Set.monotone_projIcc
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    have : (i : ℝ) * (t - s) / 2 ^ n ≤ (j : ℝ) * (t - s) / 2 ^ n := by gcongr
    linarith
  have hdiff : ∀ n i, i < 2 ^ n →
      ((u n (i + 1) : Set.Icc (0 : ℝ) T) : ℝ) - (u n i : ℝ) = (t - s) / 2 ^ n := by
    intro n i hi
    rw [hcoe n (i + 1) hi, hcoe n i hi.le]
    push_cast; ring
  have hcT : ∀ n, ((u n (2 ^ n) : Set.Icc (0 : ℝ) T) : ℝ) = t := by
    intro n
    rw [hcoe n _ le_rfl]
    push_cast
    field_simp
    ring
  have hc0 : ∀ n, ((u n 0 : Set.Icc (0 : ℝ) T) : ℝ) = s := by
    intro n; rw [hcoe n 0 (Nat.zero_le _)]; simp
  set Z : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (2 ^ n), qvY D (u n i) (u n (i + 1)) ω
    with hZdef
  set K : ℝ := (96 * Real.exp 1 + 2) * (D.S + 1) ^ 2 * (t - s) ^ 2 with hK
  have hYm : ∀ n i, Measurable (qvY D (u n i) (u n (i + 1))) := fun n i =>
    ((qv_Y_sm D _ _ (hmono n (Nat.le_succ i))).mono (𝓕.le _)).measurable
  have hZm : ∀ n, Measurable (Z n) := fun n => Finset.measurable_sum _ fun i _ => hYm n i
  have hZL2 : ∀ n, Integrable (fun ω => Z n ω ^ 2) Q := by
    intro n
    have : MemLp (Z n) 2 Q := by
      have := memLp_finsetSum' (Finset.range (2 ^ n))
        (fun i _ => (qv_Y_L2 D (u n i) (u n (i + 1)) (hmono n (Nat.le_succ i))).1)
      convert this using 1
      funext ω; simp [hZdef]
    exact (memLp_two_iff_integrable_sq (hZm n).aestronglyMeasurable).1 this
  have hZbd : ∀ n, ∫ ω, Z n ω ^ 2 ∂Q ≤ K * (1 / 2) ^ n := by
    intro n
    have := qv_sum_sq D (u n) (hmono n) (2 ^ n)
    simp only [hZdef]
    rw [this]
    calc ∑ i ∈ Finset.range (2 ^ n), ∫ ω, qvY D (u n i) (u n (i + 1)) ω ^ 2 ∂Q
        ≤ ∑ i ∈ Finset.range (2 ^ n),
            (96 * Real.exp 1 + 2) * ((D.S + 1) * ((t - s) / 2 ^ n)) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← hdiff n i (Finset.mem_range.1 hi)]
          exact (qv_Y_L2 D _ _ (hmono n (Nat.le_succ i))).2
      _ = K * (1 / 2) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hK, one_div_pow]
          push_cast
          field_simp
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hlin : ∫⁻ ω, ∑' n, ENNReal.ofReal (Z n ω ^ 2) ∂Q ≠ ⊤ := by
    rw [lintegral_tsum (fun n => ((hZm n).pow_const 2).ennreal_ofReal.aemeasurable)]
    have hsum : Summable (fun n : ℕ => K * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_two).mul_left K
    refine ne_of_lt (lt_of_le_of_lt (b := ∑' n : ℕ, ENNReal.ofReal (K * (1 / 2) ^ n)) ?_ ?_)
    · refine ENNReal.tsum_le_tsum fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hZL2 n)
        (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hZbd n)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
      exact ENNReal.ofReal_lt_top
  have hae := ae_lt_top (Measurable.ennreal_tsum fun n => ((hZm n).pow_const 2).ennreal_ofReal)
    hlin
  filter_upwards [hae] with ω hω
  have hZ : Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h2 : Tendsto (fun n => Z n ω ^ 2) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
    have h3 := h2.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h3
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using h3
  set a : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (2 ^ n), (D.M (u n (i + 1)) ω - D.M (u n i) ω) ^ 2
    with hadef
  have ha_eq : ∀ n, a n = Z n ω + (D.A t ω - D.A s ω) := by
    intro n
    simp only [hadef, hZdef, qvY]
    rw [Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun i => D.A (u n i) ω), hcT, hc0]
    ring
  have ha : Tendsto a atTop (𝓝 (D.A t ω - D.A s ω)) := by
    have := hZ.add_const (D.A t ω - D.A s ω)
    rw [zero_add] at this
    exact this.congr fun n => (ha_eq n).symm
  set r : ℕ → ℝ := fun n => Real.sqrt ((t - s) / 2 ^ n) with hrdef
  have hrpos : ∀ n, 0 < r n := fun n => Real.sqrt_pos.2 (by positivity)
  have hr2 : ∀ n, r n ^ 2 = (t - s) / 2 ^ n := fun n => Real.sq_sqrt (by positivity)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (t - s) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (t - s)
      simpa using this
    have h2 := h1.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun n => ?_
    simp only [hrdef]
    congr 1
    rw [one_div_pow, mul_one_div]
  have hdy : ∀ n, D.dyQV X s t n ω =
      ∑ i ∈ Finset.range (2 ^ n), (X (u n (i + 1)) ω - X (u n i) ω) ^ 2 := by
    intro n
    unfold dyQV
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu, hu, Nat.cast_succ]
  have hbound : ∀ n, ‖D.dyQV X s t n ω - a n‖ ≤
      r n * a n + Bb ^ 2 * (t - s) * (r n + r n ^ 2) := by
    intro n
    rw [hdy n, Real.norm_eq_abs]
    simp only [hadef]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.range (2 ^ n),
        |(X (u n (i + 1)) ω - X (u n i) ω) ^ 2 - (D.M (u n (i + 1)) ω - D.M (u n i) ω) ^ 2|
          ≤ r n * (D.M (u n (i + 1)) ω - D.M (u n i) ω) ^ 2 + (Bb * r n ^ 2) ^ 2 / r n
            + (Bb * r n ^ 2) ^ 2 := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      set y := (∫ v in (0 : ℝ)..((u n (i + 1) : Set.Icc (0 : ℝ) T) : ℝ), b v ω)
        - ∫ v in (0 : ℝ)..((u n i : Set.Icc (0 : ℝ) T) : ℝ), b v ω with hy
      have hX' : X (u n (i + 1)) ω - X (u n i) ω
          = (D.M (u n (i + 1)) ω - D.M (u n i) ω) - y := by
        rw [hX, hX, hy]; ring
      have hyb : |y| ≤ Bb * r n ^ 2 := by
        rw [hy, intervalIntegral.integral_interval_sub_left (qv_b_ii b Bb hb hbm ω _ _)
          (qv_b_ii b Bb hb hbm ω _ _)]
        have := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := ((u n i : Set.Icc (0 : ℝ) T) : ℝ))
          (b := ((u n (i + 1) : Set.Icc (0 : ℝ) T) : ℝ)) (C := Bb) (f := fun v => b v ω)
          (fun x _ => by rw [Real.norm_eq_abs]; exact hb x ω)
        rw [Real.norm_eq_abs, hdiff n i hi'] at this
        rw [abs_of_pos (show (0 : ℝ) < (t - s) / 2 ^ n by positivity), ← hr2] at this
        exact this
      rw [hX']
      exact qv_term_bd _ y _ (r n) (hrpos n) hyb
    calc |∑ i ∈ Finset.range (2 ^ n), ((X (u n (i + 1)) ω - X (u n i) ω) ^ 2 -
            (D.M (u n (i + 1)) ω - D.M (u n i) ω) ^ 2)|
        ≤ ∑ i ∈ Finset.range (2 ^ n), |(X (u n (i + 1)) ω - X (u n i) ω) ^ 2 -
            (D.M (u n (i + 1)) ω - D.M (u n i) ω) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (2 ^ n), (r n * (D.M (u n (i + 1)) ω - D.M (u n i) ω) ^ 2
            + (Bb * r n ^ 2) ^ 2 / r n + (Bb * r n ^ 2) ^ 2) := Finset.sum_le_sum hterm
      _ = r n * a n + Bb ^ 2 * (t - s) * (r n + r n ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
          have h2n : (2 : ℝ) ^ n * r n ^ 2 = t - s := by
            rw [hr2]; field_simp
          have hrn := (hrpos n).ne'
          simp only [hadef]
          push_cast
          field_simp
          rw [← h2n]
          ring
  have hlim : Tendsto (fun n => r n * a n + Bb ^ 2 * (t - s) * (r n + r n ^ 2)) atTop (𝓝 0) := by
    have := (hr.mul ha).add ((hr.add (hr.pow 2)).const_mul (Bb ^ 2 * (t - s)))
    simpa using this
  have hd := squeeze_zero_norm hbound hlim
  have := ha.add hd
  simp only [add_sub_cancel, add_zero] at this
  exact this
end MD
end DRS


