-- Prove2me | Definitions.hex_f4.hex_9f.Def_DRSB_UpperFOC
-- name    : DRSB_UpperFOC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:49:49.827197+00:00
-- url     : https://prove2.me/theorems/f49f0cae-7fdf-4e68-a94b-811796219385
-- title:
--   Local first-order incentive condition
-- statement:
--   Moments of the consumer's disutility under admissible pairs, and the local first-order condition: reducing the effort on a dyadic cell by the factor $1+\theta\ell k$, $\theta\downarrow0$, cannot improve the consumer's criterion, so $\mathbb E[D\,\ell(\Delta I^w-2r\int_{\rm cell}kc_1)]\le0$.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_78.hex_a0.Def_DRSB_UpDefs
import Definitions.hex_87.hex_c1.Def_DRSB_Girsanov
import Definitions.hex_94.hex_23.Def_DRSB_Pointwise
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.SecondBest
namespace DRX
variable {N d : ℕ}
theorem foc_ii {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have key : ∀ a b : ℝ, a ≤ b → IntervalIntegrable f volume a b := by
    intro a b hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hf.aestronglyMeasurable
      (M := B) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
  rcases le_total a b with h | h
  · exact key a b h
  · exact (key b a h).symm
theorem foc_young {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) (hfm : AEMeasurable f μ) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hf : ∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂μ < ⊤) (hg : ∫⁻ ω, ENNReal.ofReal (g ω) ^ q ∂μ < ⊤) :
    ∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂μ < ⊤ := by
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  have hpt : ∀ ω, ENNReal.ofReal (f ω * g ω)
      ≤ ENNReal.ofReal (f ω) ^ p + ENNReal.ofReal (g ω) ^ q := by
    intro ω
    have h1 := Real.young_inequality_of_nonneg (hf0 ω) (hg0 ω) hpq
    have ha : f ω ^ p / p ≤ f ω ^ p :=
      div_le_self (Real.rpow_nonneg (hf0 ω) _) hp1.le
    have hb : g ω ^ q / q ≤ g ω ^ q :=
      div_le_self (Real.rpow_nonneg (hg0 ω) _) hq1.le
    rw [ENNReal.ofReal_rpow_of_nonneg (hf0 ω) (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (hg0 ω) (by linarith),
      ← ENNReal.ofReal_add (Real.rpow_nonneg (hf0 ω) _) (Real.rpow_nonneg (hg0 ω) _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal (f ω) ^ p + ENNReal.ofReal (g ω) ^ q) ∂μ := lintegral_mono hpt
    _ = ∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂μ + ∫⁻ ω, ENNReal.ofReal (g ω) ^ q ∂μ :=
        lintegral_add_left' (hfm.ennreal_ofReal.pow_const p) _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hf, hg⟩
theorem foc_tau_prog (P : Params N d) :
    IsStronglyProgressive (canonFilt P.T) (fun (s : Set.Icc (0 : ℝ) P.T) (_ : PathSpace P.T) =>
      P.T - (s : ℝ)) := by
  intro i
  refine Measurable.stronglyMeasurable ?_
  exact measurable_const.sub
    (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst))
theorem foc_c1_le (P : Params N d) (a : Fin N → ℝ) (ha : a ∈ EffA P) :
    0 ≤ c1 P a ∧ c1 P a ≤ (1 / 2) * ∑ i, P.μ i * P.Amax ^ 2 := by
  unfold c1
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (P.hμ i).le)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    have h := ha i
    have hμ := P.hμ i
    rw [div_le_iff₀ hμ]
    nlinarith [h.1, h.2]
theorem foc_c2_le (P : Params N d) (b : Fin d → ℝ) (hb : b ∈ EffB P) :
    0 ≤ c2 P b ∧ c2 P b ≤ ∑ j, P.σ j ^ 2 / P.lam j * (P.ε⁻¹ - 1) := by
  unfold c2
  have hl : ∀ j, 0 ≤ P.σ j ^ 2 / P.lam j := fun j => div_nonneg (sq_nonneg _) (P.hlam j).le
  constructor
  · refine Finset.sum_nonneg fun j _ => mul_nonneg (hl j) ?_
    have h := hb j
    have hpos : 0 < b j := lt_of_lt_of_le P.hε h.1
    rw [sub_nonneg]
    exact one_le_inv₀ hpos |>.2 h.2
  · refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hl j)
    have h := hb j
    have hpos : 0 < b j := lt_of_lt_of_le P.hε h.1
    have := inv_anti₀ P.hε h.1
    linarith
noncomputable def foc_Cc (P : Params N d) : ℝ :=
  (1 / 2) * ∑ i, P.μ i * P.Amax ^ 2 + (1 / 2) * ∑ j, P.σ j ^ 2 / P.lam j * (P.ε⁻¹ - 1)
theorem foc_cost_mem (P : Params N d) (ν : Control P) (t ω) :
    0 ≤ costRate P ν t ω ∧ costRate P ν t ω ≤ foc_Cc P := by
  unfold costRate foc_Cc
  have h1 := foc_c1_le P _ (ν.α_mem t ω)
  have h2 := foc_c2_le P _ (ν.β_mem t ω)
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
theorem foc_measurable_c1 (P : Params N d) : Measurable (c1 P) := by
  unfold c1
  fun_prop
theorem foc_measurable_c2 (P : Params N d) : Measurable (c2 P) := by
  unfold c2
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.mul ((measurable_pi_apply j).inv.sub measurable_const)
theorem foc_cost_prog (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T) (costRate P ν) := by
  intro i
  have ha := (ν.α_prog i).measurable
  have hb := (ν.β_prog i).measurable
  refine Measurable.stronglyMeasurable ?_
  unfold costRate
  exact ((foc_measurable_c1 P).comp ha).add
    (measurable_const.mul ((foc_measurable_c2 P).comp hb))
theorem foc_cont_path (P : Params N d) (ω : PathSpace P.T) :
    Continuous (fun s : ℝ => ω (clampT P s)) :=
  ω.continuous.comp (continuous_projIcc (h := P.hT.le))
theorem foc_t0_le_tT (P : Params N d) {ν : Control P} {Q : Measure (PathSpace P.T)}
    (hadm : IsAdmissible P ν Q) : (mdOf P ν Q hadm).t0 ≤ (mdOf P ν Q hadm).tT := by
  change (0 : ℝ) ≤ P.T
  exact P.hT.le
theorem foc_expX_lt_top (P : Params N d) {ν : Control P} {Q : Measure (PathSpace P.T)}
    (hadm : IsAdmissible P ν Q) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∫ s in (0 : ℝ)..P.T, ω (clampT P s))) ∂Q < ⊤ := by
  have := hadm.1
  obtain ⟨J, hJ, hJT⟩ := DRS.MD.SI_tau (mdOf P ν Q hadm)
  have hJ0 := DRS.MD.SI_zero (mdOf P ν Q hadm) hJ
  have hM0 := ae_M0 P hadm
  have hB : ∀ (s : Set.Icc (0 : ℝ) P.T) (ω : PathSpace P.T), |P.T - (s : ℝ)| ≤ P.T := by
    intro s ω
    rw [abs_le]
    constructor <;> linarith [s.2.1, s.2.2, P.hT]
  have hexp := DRS.MD.SI_expbound (mdOf P ν Q hadm) (foc_tau_prog P) P.T hB hJ
    (mdOf P ν Q hadm).t0 (mdOf P ν Q hadm).tT (foc_t0_le_tT P hadm) c Set.univ
    MeasurableSet.univ
  rw [Measure.restrict_univ] at hexp
  set E0 : ℝ := P.T * |P.X0| + P.T * (muBar P * P.Amax) * P.T with hE0
  have hEb : ∀ ω : PathSpace P.T,
      |∫ s in (0 : ℝ)..P.T, (P.T - s) * eP P ν (clampT P s) ω| ≤ P.T * (muBar P * P.Amax) * P.T := by
    intro ω
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := P.T)
      (C := P.T * (muBar P * P.Amax))
      (f := fun s => (P.T - s) * eP P ν (clampT P s) ω) (by
        intro x hx
        rw [Set.uIoc_of_le P.hT.le] at hx
        have he := eP_mem P ν (clampT P x) ω
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hx.2] : (0:ℝ) ≤ P.T - x),
          abs_of_nonneg he.1]
        exact mul_le_mul (by linarith [hx.1]) he.2 he.1 P.hT.le)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos P.hT] at this
    exact this
  have hpt : ∀ᵐ ω ∂Q, ENNReal.ofReal (Real.exp (c * ∫ s in (0 : ℝ)..P.T, ω (clampT P s)))
      ≤ ENNReal.ofReal (Real.exp (|c| * E0)) *
        ENNReal.ofReal (Real.exp (c * (J (mdOf P ν Q hadm).tT ω - J (mdOf P ν Q hadm).t0 ω))) := by
    filter_upwards [hJT, hJ0, hM0] with ω h1 h2 h3
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [int_X_eq P ν hadm ω, h1, h2, h3]
    simp only [Pi.zero_apply, sub_zero, mul_zero, add_zero]
    have hE := hEb ω
    have hX := abs_mul_abs_self P.X0
    have key : |P.T * P.X0 - ∫ s in (0 : ℝ)..P.T, (P.T - s) * eP P ν (clampT P s) ω| ≤ E0 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos P.hT, hE0]
      linarith
    have := neg_abs_le (P.T * P.X0 - ∫ s in (0 : ℝ)..P.T, (P.T - s) * eP P ν (clampT P s) ω)
    have h4 : c * (P.T * P.X0 - ∫ s in (0 : ℝ)..P.T, (P.T - s) * eP P ν (clampT P s) ω)
        ≤ |c| * E0 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left key (abs_nonneg c)
    have h5 : ∫ s in (0 : ℝ)..P.T, ((mdOf P ν Q hadm).M ((mdOf P ν Q hadm).pr s) ω - 0)
        = ∫ s in (0 : ℝ)..P.T, ((mdOf P ν Q hadm).M ((mdOf P ν Q hadm).pr s) ω - (mdOf P ν Q hadm).M (mdOf P ν Q hadm).t0 ω) := by
      rw [h3]
    nlinarith [h4]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (|c| * E0)) *
        ENNReal.ofReal (Real.exp (c * (J (mdOf P ν Q hadm).tT ω - J (mdOf P ν Q hadm).t0 ω))) ∂Q :=
        lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal (Real.exp (|c| * E0)) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (J (mdOf P ν Q hadm).tT ω - J (mdOf P ν Q hadm).t0 ω))) ∂Q :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt hexp (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
noncomputable def foc_Y (P : Params N d) (ν : Control P) (ω : PathSpace P.T) : ℝ :=
  ∫ s in (0 : ℝ)..P.T, (P.κ * ω (clampT P s) - costRate P ν (clampT P s) ω)
theorem foc_cost_ii (P : Params N d) (ν : Control P) (ω : PathSpace P.T) (a b : ℝ) :
    IntervalIntegrable (fun s => costRate P ν (clampT P s) ω) volume a b :=
  foc_ii (measurable_section P (foc_cost_prog P ν) ω) (foc_Cc P) (fun x => by
    have h := foc_cost_mem P ν (clampT P x) ω
    rw [abs_le]; constructor <;> linarith [h.1, h.2]) a b
theorem foc_Y_eq (P : Params N d) (ν : Control P) (ω : PathSpace P.T) :
    foc_Y P ν ω = P.κ * (∫ s in (0 : ℝ)..P.T, ω (clampT P s))
      - ∫ s in (0 : ℝ)..P.T, costRate P ν (clampT P s) ω := by
  unfold foc_Y
  rw [intervalIntegral.integral_sub
    (((foc_cont_path P ω).intervalIntegrable 0 P.T).const_mul P.κ) (foc_cost_ii P ν ω 0 P.T),
    intervalIntegral.integral_const_mul]
theorem foc_cost_int_abs (P : Params N d) (ν : Control P) (ω : PathSpace P.T) :
    |∫ s in (0 : ℝ)..P.T, costRate P ν (clampT P s) ω| ≤ foc_Cc P * P.T := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := P.T)
    (C := foc_Cc P) (f := fun s => costRate P ν (clampT P s) ω) (by
      intro x _
      have h := foc_cost_mem P ν (clampT P x) ω
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2])
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos P.hT] at this
  exact this
theorem foc_expY_lt_top (P : Params N d) {ν : Control P} {Q : Measure (PathSpace P.T)}
    (hadm : IsAdmissible P ν Q) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * foc_Y P ν ω)) ∂Q < ⊤ := by
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (c * foc_Y P ν ω))
      ≤ ENNReal.ofReal (Real.exp (|c| * (foc_Cc P * P.T))) *
        ENNReal.ofReal (Real.exp ((c * P.κ) * ∫ s in (0 : ℝ)..P.T, ω (clampT P s))) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [foc_Y_eq]
    have h1 := foc_cost_int_abs P ν ω
    have h2 : -(c * ∫ s in (0 : ℝ)..P.T, costRate P ν (clampT P s) ω) ≤ |c| * (foc_Cc P * P.T) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    nlinarith [h2]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (|c| * (foc_Cc P * P.T))) *
        ENNReal.ofReal (Real.exp ((c * P.κ) * ∫ s in (0 : ℝ)..P.T, ω (clampT P s))) ∂Q :=
        lintegral_mono hpt
    _ ≤ ENNReal.ofReal (Real.exp (|c| * (foc_Cc P * P.T))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((c * P.κ) * ∫ s in (0 : ℝ)..P.T, ω (clampT P s))) ∂Q :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (foc_expX_lt_top P hadm _)
theorem foc_exp_rpow (x p : ℝ) (hp : 0 ≤ p) :
    ENNReal.ofReal (Real.exp x) ^ p = ENNReal.ofReal (Real.exp (x * p)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp, ← Real.exp_mul]
theorem foc_exp_le (x : ℝ) : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  by_cases hx : |x| ≤ 1
  · have h := Real.abs_exp_sub_one_sub_id_le hx
    have h1 : x ^ 2 ≤ x ^ 2 * Real.exp |x| :=
      le_mul_of_one_le_right (sq_nonneg x) (Real.one_le_exp (abs_nonneg x))
    have h2 := le_abs_self (Real.exp x - 1 - x)
    linarith
  · rw [not_le] at hx
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx ⊢
      have hx2 : 1 ≤ x ^ 2 := by nlinarith
      have := Real.exp_pos x
      nlinarith
    · rw [abs_of_neg h0] at hx
      have h3 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h0.le
      have h4 : 0 ≤ x ^ 2 * Real.exp |x| := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      have h5 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
      nlinarith
theorem foc_exp_quad (θ a b Bb : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hb : |b| ≤ Bb) :
    Real.exp (θ * a + θ ^ 2 * b)
      ≤ 1 + θ * a + θ ^ 2 * (Bb + 2 * (a ^ 2 + Bb ^ 2) * Real.exp (|a| + Bb)) := by
  set x := θ * a + θ ^ 2 * b with hx
  have h := foc_exp_le x
  have hBb : 0 ≤ Bb := (abs_nonneg b).trans hb
  have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
  have hb2 : b ^ 2 ≤ Bb ^ 2 := by
    have := sq_abs b; nlinarith [abs_nonneg b]
  have hx2 : x ^ 2 ≤ 2 * θ ^ 2 * (a ^ 2 + Bb ^ 2) := by
    have h1 : x ^ 2 ≤ 2 * (θ * a) ^ 2 + 2 * (θ ^ 2 * b) ^ 2 := by
      rw [hx]; nlinarith [sq_nonneg (θ * a - θ ^ 2 * b)]
    have h2 : (θ ^ 2 * b) ^ 2 ≤ θ ^ 2 * Bb ^ 2 := by
      have : (θ ^ 2 * b) ^ 2 = θ ^ 2 * (θ ^ 2 * b ^ 2) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg θ)
      nlinarith [sq_nonneg b, sq_nonneg θ]
    nlinarith
  have hxa : |x| ≤ |a| + Bb := by
    rw [hx]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg (sq_nonneg θ)]
    have : θ * |a| ≤ |a| := by nlinarith [abs_nonneg a]
    have : θ ^ 2 * |b| ≤ Bb := by nlinarith [abs_nonneg b]
    linarith
  have he : Real.exp |x| ≤ Real.exp (|a| + Bb) := Real.exp_le_exp.2 hxa
  have h3 : x ^ 2 * Real.exp |x| ≤ 2 * θ ^ 2 * (a ^ 2 + Bb ^ 2) * Real.exp (|a| + Bb) :=
    mul_le_mul hx2 he (Real.exp_pos _).le (by positivity)
  have h4 : θ ^ 2 * b ≤ θ ^ 2 * Bb :=
    mul_le_mul_of_nonneg_left ((le_abs_self b).trans hb) (sq_nonneg θ)
  nlinarith
theorem foc_cell_int (P : Params N d) (t1 t2 : Set.Icc (0 : ℝ) P.T) (h12 : t1 ≤ t2)
    (F : Set.Icc (0 : ℝ) P.T → ℝ) :
    ∫ s in (0 : ℝ)..P.T, (if t1 < clampT P s ∧ clampT P s ≤ t2 then F (clampT P s) else 0)
      = ∫ s in (t1 : ℝ)..(t2 : ℝ), F (clampT P s) := by
  have h12' : (t1 : ℝ) ≤ t2 := h12
  rw [intervalIntegral.integral_of_le P.hT.le, intervalIntegral.integral_of_le h12']
  have hcongr : Set.EqOn
      (fun s => if t1 < clampT P s ∧ clampT P s ≤ t2 then F (clampT P s) else 0)
      ((Set.Ioc (t1 : ℝ) t2).indicator (fun s => F (clampT P s))) (Set.Ioc 0 P.T) := by
    intro s hs
    have hc : clampT P s = ⟨s, hs.1.le, hs.2⟩ := Set.projIcc_of_mem _ ⟨hs.1.le, hs.2⟩
    simp only [Set.indicator, Set.mem_Ioc, hc]
    rfl
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  congr 2
  exact Set.inter_eq_left.2 (Set.Ioc_subset_Ioc t1.2.1 t2.2.2)
theorem foc_cell_prog (P : Params N d) (t1 t2 : Set.Icc (0 : ℝ) P.T)
    {F : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ}
    (hF : IsStronglyProgressive (canonFilt P.T) F) {ℓ : PathSpace P.T → ℝ}
    (hℓ : StronglyMeasurable[canonFilt P.T t1] ℓ) :
    IsStronglyProgressive (canonFilt P.T)
      (fun t ω => if t1 < t ∧ t ≤ t2 then ℓ ω * F t ω else 0) := by
  intro i
  by_cases hi : t1 < i
  · have hℓ' : StronglyMeasurable[Subtype.instMeasurableSpace.prod (canonFilt P.T i)]
        (fun p : Set.Iic i × PathSpace P.T => ℓ p.2) :=
      (hℓ.mono ((canonFilt P.T).mono hi.le)).comp_measurable measurable_snd
    refine StronglyMeasurable.ite ?_ (hℓ'.mul (hF i)) stronglyMeasurable_const
    exact (measurableSet_Ioc (a := t1) (b := t2)).preimage
      (measurable_subtype_coe.comp measurable_fst)
  · have : (fun p : Set.Iic i × PathSpace P.T =>
        if t1 < (p.1 : Set.Icc (0 : ℝ) P.T) ∧ (p.1 : Set.Icc (0 : ℝ) P.T) ≤ t2
        then ℓ p.2 * F p.1 p.2 else 0) = fun _ => 0 := by
      funext p
      have : ¬ t1 < (p.1 : Set.Icc (0 : ℝ) P.T) := fun h => hi (lt_of_lt_of_le h p.1.2)
      simp [this]
    simp only at this ⊢
    rw [this]
    exact stronglyMeasurable_const
noncomputable def foc_kP (P : Params N d) (ν : Control P) (t : Set.Icc (0 : ℝ) P.T)
    (ω : PathSpace P.T) : ℝ :=
  kfun P t (eP P ν t ω) (uP P ν t ω)
theorem foc_kP_prog (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T) (foc_kP P ν) := by
  intro i
  refine Measurable.stronglyMeasurable ?_
  have h1 : Measurable[Subtype.instMeasurableSpace.prod (canonFilt P.T i)]
      (fun p : Set.Iic i × PathSpace P.T => ((p.1 : Set.Icc (0 : ℝ) P.T) : ℝ)) :=
    measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)
  exact (measurable_kfun P).comp (h1.prodMk (((eP_prog P ν) i).measurable.prodMk
    ((uP_prog P ν) i).measurable))
noncomputable def foc_K (P : Params N d) : ℝ := (P.r + P.p) / muBar P * ∑ j, P.σ j ^ 2
theorem foc_muBar_nonneg (P : Params N d) : 0 ≤ muBar P :=
  Finset.sum_nonneg fun i _ => (P.hμ i).le
theorem foc_K_nonneg (P : Params N d) : 0 ≤ foc_K P :=
  mul_nonneg (div_nonneg (by linarith [P.hr, P.hp]) (foc_muBar_nonneg P))
    (Finset.sum_nonneg fun j _ => sq_nonneg _)
theorem foc_kP_abs (P : Params N d) (ν : Control P) (t ω) : |foc_kP P ν t ω| ≤ foc_K P := by
  have hu := uP_mem P ν t ω
  have he := eP_mem P ν t ω
  refine (kfun_abs_le P t _ _ t.2.2 he.1 hu.1).trans ?_
  exact mul_le_mul_of_nonneg_left hu.2
    (div_nonneg (by linarith [P.hr, P.hp]) (foc_muBar_nonneg P))
theorem foc_kP_nonpos (P : Params N d) (ν : Control P) (t ω) : foc_kP P ν t ω ≤ 0 :=
  kfun_nonpos P _ _ _ (uP_mem P ν t ω).1
theorem foc_kP_mul (P : Params N d) (ν : Control P) (t ω) :
    foc_kP P ν t ω * eP P ν t ω = wP P ν t ω * uP P ν t ω :=
  kfun_mul P _ _ _
noncomputable def foc_kkP (P : Params N d) (ν : Control P) (t : Set.Icc (0 : ℝ) P.T)
    (ω : PathSpace P.T) : ℝ :=
  foc_kP P ν t ω * kcP P ν t ω
theorem foc_kkP_prog (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T) (foc_kkP P ν) :=
  fun i => ((foc_kP_prog P ν) i).mul ((kcP_prog P ν) i)
noncomputable def foc_wwP (P : Params N d) (ν : Control P) (t : Set.Icc (0 : ℝ) P.T)
    (ω : PathSpace P.T) : ℝ :=
  wP P ν t ω ^ 2 * uP P ν t ω
theorem foc_wwP_prog (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T) (foc_wwP P ν) :=
  fun i => (((wP_prog P ν) i).pow 2).mul ((uP_prog P ν) i)
noncomputable def foc_ctrl (P : Params N d) (ν : Control P)
    (g : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ) (θ : ℝ)
    (hg : IsStronglyProgressive (canonFilt P.T) g)
    (hfac : ∀ t ω, 0 ≤ 1 + θ * g t ω ∧ 1 + θ * g t ω ≤ 1) : Control P where
  α t ω := (1 + θ * g t ω) • ν.α t ω
  β := ν.β
  α_mem t ω i := by
    have h := ν.α_mem t ω i
    have hf := hfac t ω
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · exact mul_nonneg hf.1 h.1
    · exact (mul_le_of_le_one_left h.1 hf.2).trans h.2
  β_mem := ν.β_mem
  α_prog i := ((stronglyMeasurable_const.add
    (stronglyMeasurable_const.mul (hg i))).smul (ν.α_prog i))
  β_prog := ν.β_prog
theorem foc_ctrl_sum (P : Params N d) (ν : Control P) (g θ hg hfac) (t ω) :
    ∑ i, (foc_ctrl P ν g θ hg hfac).α t ω i = (1 + θ * g t ω) * eP P ν t ω := by
  simp only [foc_ctrl, Pi.smul_apply, smul_eq_mul, eP, Finset.mul_sum]
theorem foc_ctrl_cost (P : Params N d) (ν : Control P) (g θ hg hfac) (t ω) :
    costRate P (foc_ctrl P ν g θ hg hfac) t ω
      = costRate P ν t ω + (2 * θ * g t ω + θ ^ 2 * g t ω ^ 2) * c1 P (ν.α t ω) := by
  simp only [costRate, foc_ctrl, c1, Pi.smul_apply, smul_eq_mul]
  have : ∀ i, ((1 + θ * g t ω) * ν.α t ω i) ^ 2 / P.μ i
      = (1 + θ * g t ω) ^ 2 * (ν.α t ω i ^ 2 / P.μ i) := fun i => by ring
  simp_rw [this, ← Finset.mul_sum]
  ring
theorem foc_exp_abs_lint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hXm : Measurable X) (hX : ∀ c, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂μ < ⊤)
    (c : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |X ω|)) ∂μ < ⊤ := by
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (c * |X ω|))
      ≤ ENNReal.ofReal (Real.exp (c * X ω)) + ENNReal.ofReal (Real.exp ((-c) * X ω)) := by
    intro ω
    rcases le_total 0 (X ω) with h | h
    · rw [abs_of_nonneg h]; exact le_self_add
    · rw [abs_of_nonpos h, show c * -X ω = (-c) * X ω by ring]; exact le_add_self
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (c * X ω)) + ENNReal.ofReal (Real.exp ((-c) * X ω))) ∂μ :=
        lintegral_mono hpt
    _ = _ := lintegral_add_left' (Real.measurable_exp.comp (measurable_const.mul hXm)).ennreal_ofReal.aemeasurable _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hX c, hX (-c)⟩
theorem foc_int_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D F X : Ω → ℝ}
    (hD0 : ∀ ω, 0 ≤ D ω) (hDm : Measurable D) {m : ℝ} (hm : 1 < m)
    (hDm' : ∫⁻ ω, ENNReal.ofReal (D ω) ^ m ∂μ < ⊤)
    (hFm : AEStronglyMeasurable F μ) (hXm : Measurable X)
    (hX : ∀ c, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂μ < ⊤)
    (C c : ℝ) (hC : 0 ≤ C) (hF : ∀ ω, |F ω| ≤ C * Real.exp (c * |X ω|)) :
    Integrable (fun ω => D ω * F ω) μ := by
  refine ⟨hDm.aestronglyMeasurable.mul hFm, ?_⟩
  set q := m / (m - 1) with hq
  have hpq : m.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hm).2 rfl
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hg : ∫⁻ ω, ENNReal.ofReal (C * Real.exp (c * |X ω|)) ^ q ∂μ < ⊤ := by
    have hpt : ∀ ω, ENNReal.ofReal (C * Real.exp (c * |X ω|)) ^ q
        = ENNReal.ofReal (C ^ q) * ENNReal.ofReal (Real.exp ((c * q) * |X ω|)) := by
      intro ω
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (Real.exp_pos _).le) hq0,
        Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul,
        ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
      congr 3
      ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (foc_exp_abs_lint hXm hX _)
  have hy := foc_young hD0 (fun ω => mul_nonneg hC (Real.exp_pos _).le) hDm.aemeasurable hpq hDm' hg
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hy
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hD0 ω)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hF ω) (hD0 ω))
theorem foc_sec_ii (P : Params N d) {f : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ}
    (hf : IsStronglyProgressive (canonFilt P.T) f) (B : ℝ) (hB : ∀ t ω, |f t ω| ≤ B)
    (ω : PathSpace P.T) (a b : ℝ) :
    IntervalIntegrable (fun s => f (clampT P s) ω) volume a b :=
  foc_ii (measurable_section P hf ω) B (fun _ => hB _ _) a b
theorem foc_qv_eq (P : Params N d) {ν : Control P} {Q : Measure (PathSpace P.T)}
    (h : IsAdmissible P ν Q) (t1 t2 : Set.Icc (0 : ℝ) P.T) (h12 : t1 ≤ t2)
    (ℓ : PathSpace P.T → ℝ) (θ : ℝ) (ω : PathSpace P.T) :
    (mdOf P ν Q h).qv (fun s ω => -θ * (if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0))
        0 P.T ω
      = θ ^ 2 * ℓ ω ^ 2 * ∫ s in (t1 : ℝ)..(t2 : ℝ), foc_wwP P ν (clampT P s) ω := by
  have hpt : ∀ s : ℝ,
      (-θ * (if t1 < clampT P s ∧ clampT P s ≤ t2 then ℓ ω * wP P ν (clampT P s) ω else 0)) ^ 2
        * uP P ν (clampT P s) ω
      = if t1 < clampT P s ∧ clampT P s ≤ t2 then
          θ ^ 2 * ℓ ω ^ 2 * foc_wwP P ν (clampT P s) ω else 0 := by
    intro s
    split_ifs
    · simp only [foc_wwP]; ring
    · ring
  show (∫ s in (0 : ℝ)..P.T,
      (-θ * (if t1 < clampT P s ∧ clampT P s ≤ t2 then ℓ ω * wP P ν (clampT P s) ω else 0)) ^ 2
        * uP P ν (clampT P s) ω) = _
  simp_rw [hpt]
  rw [foc_cell_int P t1 t2 h12 (fun t => θ ^ 2 * ℓ ω ^ 2 * foc_wwP P ν t ω),
    intervalIntegral.integral_const_mul]
theorem foc_drift_eq (P : Params N d) {ν : Control P} {Q : Measure (PathSpace P.T)}
    (h : IsAdmissible P ν Q) (t1 t2 : Set.Icc (0 : ℝ) P.T) (ℓ : PathSpace P.T → ℝ)
    (hℓ : StronglyMeasurable[canonFilt P.T t1] ℓ) (L : ℝ) (hL : ∀ ω, |ℓ ω| ≤ L) (θ : ℝ)
    (hg : IsStronglyProgressive (canonFilt P.T)
      (fun t ω => if t1 < t ∧ t ≤ t2 then ℓ ω * foc_kP P ν t ω else 0))
    (hfac : ∀ t ω, 0 ≤ 1 + θ * (fun t ω => if t1 < t ∧ t ≤ t2 then ℓ ω * foc_kP P ν t ω
      else 0) t ω ∧ 1 + θ * (fun t ω => if t1 < t ∧ t ≤ t2 then ℓ ω * foc_kP P ν t ω else 0) t ω ≤ 1) :
    (fun t ω => driftCompensated P (foc_ctrl P ν _ θ hg hfac) t ω)
      = fun t ω => (mdOf P ν Q h).M t ω - ∫ s in (0 : ℝ)..(t : ℝ),
          (fun s ω => -θ * (if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0))
            ((mdOf P ν Q h).pr s) ω * (mdOf P ν Q h).a ((mdOf P ν Q h).pr s) ω := by
  funext t ω
  have hφ : IsStronglyProgressive (canonFilt P.T)
      (fun s ω => -θ * (if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0) * uP P ν s ω) :=
    fun i => (stronglyMeasurable_const.mul (foc_cell_prog P t1 t2 (wP_prog P ν) hℓ i)).mul
      ((uP_prog P ν) i)
  have hφB : ∀ s ω, |-θ * (if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0) * uP P ν s ω|
      ≤ |θ| * (L * Wb P) * ∑ j, P.σ j ^ 2 := by
    intro s ω
    rw [abs_mul, abs_mul, abs_neg]
    have hu := uP_mem P ν s ω
    have hw : |(if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0)| ≤ L * Wb P := by
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul (hL ω) (wP_abs_le P ν s ω) (abs_nonneg _) ((abs_nonneg _).trans (hL ω))
      · rw [abs_zero]
        exact mul_nonneg ((abs_nonneg _).trans (hL ω)) ((abs_nonneg _).trans (wP_abs_le P ν s ω))
    rw [abs_of_nonneg hu.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw (abs_nonneg θ)) hu.2 hu.1
      (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hw))
  have hpt : ∀ s : ℝ, ∑ i, (foc_ctrl P ν _ θ hg hfac).α (clampT P s) ω i
      = eP P ν (clampT P s) ω
        - -θ * (if t1 < clampT P s ∧ clampT P s ≤ t2 then ℓ ω * wP P ν (clampT P s) ω else 0)
          * uP P ν (clampT P s) ω := by
    intro s
    rw [foc_ctrl_sum]
    split_ifs
    · have := foc_kP_mul P ν (clampT P s) ω
      linear_combination θ * ℓ ω * this
    · ring
  show ω t - P.X0 + (∫ s in (0 : ℝ)..(t : ℝ), ∑ i, (foc_ctrl P ν _ θ hg hfac).α (clampT P s) ω i)
    = (ω t - P.X0 + ∫ s in (0 : ℝ)..(t : ℝ), eP P ν (clampT P s) ω) - ∫ s in (0 : ℝ)..(t : ℝ),
        -θ * (if t1 < clampT P s ∧ clampT P s ≤ t2 then ℓ ω * wP P ν (clampT P s) ω else 0)
          * uP P ν (clampT P s) ω
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub
    (foc_sec_ii P (eP_prog P ν) (muBar P * P.Amax) (fun t ω => by
      have := eP_mem P ν t ω; rw [abs_le]; constructor <;> linarith) ω 0 t)
    (foc_sec_ii P hφ _ hφB ω 0 t)]
  ring
noncomputable def foc_cI (P : Params N d) (f : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ)
    (t1 t2 : Set.Icc (0 : ℝ) P.T) (ω : PathSpace P.T) : ℝ :=
  ∫ s in (t1 : ℝ)..(t2 : ℝ), f (clampT P s) ω
theorem foc_kkP_abs (P : Params N d) (Ck : ℝ) (hCk : ∀ (ν : Control P) t ω, |kcP P ν t ω| ≤ Ck)
    (ν : Control P) (t ω) : |foc_kkP P ν t ω| ≤ foc_K P * Ck := by
  unfold foc_kkP
  rw [abs_mul]
  exact mul_le_mul (foc_kP_abs P ν t ω) (hCk ν t ω) (abs_nonneg _) (foc_K_nonneg P)
theorem foc_cost_diff (P : Params N d) (ν : Control P) (t1 t2 : Set.Icc (0 : ℝ) P.T)
    (h12 : t1 ≤ t2) (ℓ : PathSpace P.T → ℝ) (θ : ℝ)
    (hg : IsStronglyProgressive (canonFilt P.T)
      (fun t ω => if t1 < t ∧ t ≤ t2 then ℓ ω * foc_kP P ν t ω else 0))
    (hfac : ∀ t ω, 0 ≤ 1 + θ * (fun t ω => if t1 < t ∧ t ≤ t2 then ℓ ω * foc_kP P ν t ω
      else 0) t ω ∧ 1 + θ * (fun t ω => if t1 < t ∧ t ≤ t2 then ℓ ω * foc_kP P ν t ω else 0) t ω ≤ 1)
    (ω : PathSpace P.T) :
    (∫ s in (0 : ℝ)..P.T, costRate P (foc_ctrl P ν _ θ hg hfac) (clampT P s) ω)
      = (∫ s in (0 : ℝ)..P.T, costRate P ν (clampT P s) ω)
        + (2 * θ * ℓ ω * foc_cI P (kcP P ν) t1 t2 ω
          + θ ^ 2 * ℓ ω ^ 2 * foc_cI P (foc_kkP P ν) t1 t2 ω) := by
  obtain ⟨Ck, hCk0, hCk⟩ := kcP_abs_le P
  have hd : (∫ s in (0 : ℝ)..P.T, costRate P (foc_ctrl P ν _ θ hg hfac) (clampT P s) ω)
      - (∫ s in (0 : ℝ)..P.T, costRate P ν (clampT P s) ω)
      = 2 * θ * ℓ ω * foc_cI P (kcP P ν) t1 t2 ω
          + θ ^ 2 * ℓ ω ^ 2 * foc_cI P (foc_kkP P ν) t1 t2 ω := by
    rw [← intervalIntegral.integral_sub (foc_cost_ii P _ ω 0 P.T) (foc_cost_ii P ν ω 0 P.T)]
    have hpt : ∀ s : ℝ, costRate P (foc_ctrl P ν _ θ hg hfac) (clampT P s) ω
        - costRate P ν (clampT P s) ω
        = if t1 < clampT P s ∧ clampT P s ≤ t2 then
            2 * θ * ℓ ω * kcP P ν (clampT P s) ω
              + θ ^ 2 * ℓ ω ^ 2 * foc_kkP P ν (clampT P s) ω else 0 := by
      intro s
      rw [foc_ctrl_cost]
      split_ifs
      · simp only [foc_kkP, kcP, foc_kP]; ring
      · ring
    simp_rw [hpt]
    rw [foc_cell_int P t1 t2 h12 (fun t => 2 * θ * ℓ ω * kcP P ν t ω
        + θ ^ 2 * ℓ ω ^ 2 * foc_kkP P ν t ω)]
    unfold foc_cI
    rw [intervalIntegral.integral_add
      ((foc_sec_ii P (kcP_prog P ν) Ck (hCk ν) ω _ _).const_mul _)
      ((foc_sec_ii P (foc_kkP_prog P ν) _ (foc_kkP_abs P Ck hCk ν) ω _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith
theorem foc_grid_mono (P : Params N d) {ν : Control P} {Q : Measure (PathSpace P.T)}
    (h : IsAdmissible P ν Q) (n j : ℕ) :
    (mdOf P ν Q h).grid n j ≤ (mdOf P ν Q h).grid n (j + 1) := by
  unfold DRS.MD.grid DRS.MD.pr
  apply Set.monotone_projIcc
  have hT := P.hT
  push_cast
  gcongr
  linarith
theorem foc_ic (P : Params N d) {ξ : PathSpace P.T → ℝ} {ν : Control P}
    {Q : Measure (PathSpace P.T)} [IsProbabilityMeasure Q] (hopt : IsOptimalResponse P ξ ν Q)
    {I : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ}
    (hI : (mdOf P ν Q hopt.1).IsSI (wP P ν) I) (n j : ℕ) (ℓ : PathSpace P.T → ℝ)
    (hℓ : StronglyMeasurable[canonFilt P.T ((mdOf P ν Q hopt.1).grid n j)] ℓ) (L : ℝ)
    (hℓ0 : ∀ ω, 0 ≤ ℓ ω) (hL : ∀ ω, ℓ ω ≤ L) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ : θ * (L * foc_K P) ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Dn P ξ ν ω) ∂Q ≤
      ∫⁻ ω, ENNReal.ofReal (Dn P ξ ν ω * Real.exp (
        θ * (ℓ ω * (-(I ((mdOf P ν Q hopt.1).grid n (j + 1)) ω - I ((mdOf P ν Q hopt.1).grid n j) ω)
          + 2 * P.r * foc_cI P (kcP P ν) ((mdOf P ν Q hopt.1).grid n j)
              ((mdOf P ν Q hopt.1).grid n (j + 1)) ω))
        + θ ^ 2 * (ℓ ω ^ 2 * (-(1 / 2) * foc_cI P (foc_wwP P ν) ((mdOf P ν Q hopt.1).grid n j)
              ((mdOf P ν Q hopt.1).grid n (j + 1)) ω
          + P.r * foc_cI P (foc_kkP P ν) ((mdOf P ν Q hopt.1).grid n j)
              ((mdOf P ν Q hopt.1).grid n (j + 1)) ω)))) ∂Q := by
  have hadm := hopt.1
  have h12 := foc_grid_mono P hadm n j
  set t1 := (mdOf P ν Q hadm).grid n j with ht1
  set t2 := (mdOf P ν Q hadm).grid n (j + 1) with ht2
  have hLabs : ∀ ω, |ℓ ω| ≤ L := fun ω => by rw [abs_of_nonneg (hℓ0 ω)]; exact hL ω
  have hL0 : 0 ≤ L := (hℓ0 0).trans (hL 0)
  have hK0 := foc_K_nonneg P
  have hg : IsStronglyProgressive (canonFilt P.T)
      (fun t ω => if t1 < t ∧ t ≤ t2 then ℓ ω * foc_kP P ν t ω else 0) :=
    foc_cell_prog P t1 t2 (foc_kP_prog P ν) hℓ
  have hfac : ∀ t ω, 0 ≤ 1 + θ * (fun t ω => if t1 < t ∧ t ≤ t2 then ℓ ω * foc_kP P ν t ω
      else 0) t ω ∧ 1 + θ * (fun t ω => if t1 < t ∧ t ≤ t2 then ℓ ω * foc_kP P ν t ω else 0) t ω
        ≤ 1 := by
    intro t ω
    simp only
    split_ifs
    · have hk := foc_kP_abs P ν t ω
      have hk0 := foc_kP_nonpos P ν t ω
      have hl := hℓ0 ω
      have hl2 := hL ω
      have h1 : -(L * foc_K P) ≤ ℓ ω * foc_kP P ν t ω := by
        have := neg_abs_le (foc_kP P ν t ω)
        nlinarith
      have h2 : ℓ ω * foc_kP P ν t ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl hk0
      constructor <;> nlinarith
    · simp
  obtain ⟨J, hJ, hJT⟩ := DRS.MD.SI_local (mdOf P ν Q hadm) (wP_prog P ν) (Wb P)
    (wP_abs_le P ν) hI n j ℓ hℓ L hLabs
  have hJθ := DRS.MD.SI_smul (mdOf P ν Q hadm) (-θ) hJ
  have hφ : IsStronglyProgressive (canonFilt P.T)
      (fun s ω => -θ * (if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0)) :=
    fun i => stronglyMeasurable_const.mul (foc_cell_prog P t1 t2 (wP_prog P ν) hℓ i)
  have hwb : ∀ s ω, |(if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0)| ≤ L * Wb P := by
    intro s ω
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hLabs ω) (wP_abs_le P ν s ω) (abs_nonneg _) hL0
    · rw [abs_zero]
      exact mul_nonneg hL0 ((abs_nonneg _).trans (wP_abs_le P ν s ω))
  have hφB : ∀ s ω, |-θ * (if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0)|
      ≤ |θ| * (L * Wb P) := by
    intro s ω
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hwb s ω) (abs_nonneg θ)
  obtain ⟨hprob, hm1, hm2⟩ := DRS.MD.girsanov (mdOf P ν Q hadm) hφ _ hφB hJθ
  have hdc := foc_drift_eq P hadm t1 t2 ℓ hℓ L hLabs θ hg hfac
  set Q' := Q.withDensity fun ω => ENNReal.ofReal (Real.exp ((fun t ω => -θ * J t ω)
    (mdOf P ν Q hadm).tT ω - (mdOf P ν Q hadm).qv
      (fun s ω => -θ * (if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0)) 0 P.T ω / 2))
    with hQ'
  have hadmθ : IsAdmissible P (foc_ctrl P ν _ θ hg hfac) Q' := by
    refine ⟨hprob, (withDensity_absolutelyContinuous _ _).ae_le hadm.2.1, ?_, ?_⟩
    · rw [hdc]; exact hm1
    · have e : (fun t ω => driftCompensated P (foc_ctrl P ν _ θ hg hfac) t ω ^ 2
          - qvIntegral P (foc_ctrl P ν _ θ hg hfac) (t : ℝ) ω)
          = fun t ω => (fun t ω => driftCompensated P (foc_ctrl P ν _ θ hg hfac) t ω) t ω ^ 2
            - (mdOf P ν Q hadm).A t ω := rfl
      rw [e, hdc]
      exact hm2
  have hJA : JA P ξ (foc_ctrl P ν _ θ hg hfac) Q' ≤ JA P ξ ν Q := by
    rw [hopt.2]
    exact le_iSup_of_le (foc_ctrl P ν _ θ hg hfac) (le_iSup_of_le Q' (le_iSup_of_le hadmθ le_rfl))
  unfold JA at hJA
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hJA
  have hS0 : 0 ≤ ∑ j, P.σ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hZm : Measurable fun ω => ENNReal.ofReal (Real.exp ((fun t ω => -θ * J t ω)
      (mdOf P ν Q hadm).tT ω - (mdOf P ν Q hadm).qv
        (fun s ω => -θ * (if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0)) 0 P.T ω / 2)) := by
    have h1 : Measurable (J (mdOf P ν Q hadm).tT) :=
      (hJ.1 (mdOf P ν Q hadm).tT).measurable.mono ((canonFilt P.T).le _) le_rfl
    have h2 : Measurable (fun ω => (mdOf P ν Q hadm).qv
        (fun s ω => -θ * (if t1 < s ∧ s ≤ t2 then ℓ ω * wP P ν s ω else 0)) 0 P.T ω) :=
      measurable_timeIntegral P
        (f := fun t ω => (-θ * (if t1 < t ∧ t ≤ t2 then ℓ ω * wP P ν t ω else 0)) ^ 2
          * uP P ν t ω)
        (fun i => ((hφ i).pow 2).mul ((uP_prog P ν) i)) ((|θ| * (L * Wb P)) ^ 2 * ∑ j, P.σ j ^ 2)
        (fun t ω => by
          have hu := uP_mem P ν t ω
          rw [abs_mul, abs_pow, abs_of_nonneg hu.1]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hφB t ω) 2) hu.2 hu.1 (sq_nonneg _))
        0 P.T
    exact (Real.measurable_exp.comp ((measurable_const.mul h1).sub (h2.div_const 2))).ennreal_ofReal
  refine le_trans hJA (le_trans (lintegral_withDensity_le_lintegral_mul Q hZm _)
    (le_of_eq (lintegral_congr_ae ?_)))
  filter_upwards [hJT] with ω hω
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  unfold Dn
  rw [← Real.exp_add]
  congr 2
  rw [hω, foc_qv_eq P hadm t1 t2 h12 ℓ θ ω]
  have hY := foc_Y_eq P (foc_ctrl P ν _ θ hg hfac) ω
  have hY0 := foc_Y_eq P ν ω
  unfold foc_Y at hY hY0
  rw [hY, hY0, foc_cost_diff P ν t1 t2 h12 ℓ θ hg hfac ω]
  unfold foc_cI
  ring
theorem foc_cI_abs (P : Params N d) {f : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ} (C : ℝ)
    (hB : ∀ t ω, |f t ω| ≤ C) (t1 t2 : Set.Icc (0 : ℝ) P.T) (ω : PathSpace P.T) :
    |foc_cI P f t1 t2 ω| ≤ C * P.T := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hB t1 ω)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t1 : ℝ)) (b := (t2 : ℝ))
    (C := C) (f := fun s => f (clampT P s) ω) (fun x _ => by rw [Real.norm_eq_abs]; exact hB _ _)
  rw [Real.norm_eq_abs] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [abs_le]
  constructor <;> linarith [t1.2.1, t1.2.2, t2.2.1, t2.2.2]
theorem foc_measurable_cI (P : Params N d) {f : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ}
    (hf : IsStronglyProgressive (canonFilt P.T) f) (C : ℝ) (hB : ∀ t ω, |f t ω| ≤ C)
    (t1 t2 : Set.Icc (0 : ℝ) P.T) : Measurable (foc_cI P f t1 t2) :=
  measurable_timeIntegral P hf C hB _ _
theorem foc_abs_le_exp (x A : ℝ) (hA : 0 ≤ A) : |x| + A ≤ (1 + A) * Real.exp |x| := by
  have h1 := Real.add_one_le_exp |x|
  have h2 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  nlinarith
theorem foc_sq_le_exp (x : ℝ) : x ^ 2 ≤ 2 * Real.exp |x| := by
  have := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  nlinarith [abs_nonneg x]
theorem foc_R_bound (a Bb X L A0 : ℝ) (hBb0 : 0 ≤ Bb)
    (haa : |a| ≤ L * (|X| + A0)) :
    |Bb + 2 * (a ^ 2 + Bb ^ 2) * Real.exp (|a| + Bb)|
      ≤ ((Bb + (4 + 2 * Bb ^ 2) * Real.exp Bb) * Real.exp (2 * (L * A0)))
        * Real.exp ((2 * L) * |X|) := by
  have hE1 : 1 ≤ Real.exp |a| := Real.one_le_exp (abs_nonneg _)
  have hE0 : 0 ≤ Real.exp |a| := (Real.exp_pos _).le
  have heB : 1 ≤ Real.exp Bb := Real.one_le_exp hBb0
  have hsq := foc_sq_le_exp a
  set E := Real.exp |a| with hE
  set eB := Real.exp Bb with heBdef
  have hR0 : 0 ≤ Bb + 2 * (a ^ 2 + Bb ^ 2) * Real.exp (|a| + Bb) := by positivity
  rw [abs_of_nonneg hR0, Real.exp_add, ← hE, ← heBdef]
  have s1 : (a ^ 2 + Bb ^ 2) * E ≤ (2 + Bb ^ 2) * (E * E) := by
    have h1 : a ^ 2 * E ≤ 2 * E * E := mul_le_mul_of_nonneg_right hsq hE0
    have h2 : Bb ^ 2 * E ≤ Bb ^ 2 * (E * E) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hE0 hE1) (sq_nonneg Bb)
    nlinarith
  have s2 : 2 * (a ^ 2 + Bb ^ 2) * (E * eB) ≤ (4 + 2 * Bb ^ 2) * eB * (E * E) := by
    have := mul_le_mul_of_nonneg_left s1 (by positivity : (0:ℝ) ≤ 2 * eB)
    nlinarith
  have s3 : Bb ≤ Bb * (E * E) := le_mul_of_one_le_right hBb0 (by nlinarith)
  have h1 : Bb + 2 * (a ^ 2 + Bb ^ 2) * (E * eB) ≤ (Bb + (4 + 2 * Bb ^ 2) * eB) * (E * E) := by
    nlinarith
  have h2 : E * E ≤ Real.exp (2 * (L * A0)) * Real.exp ((2 * L) * |X|) := by
    rw [hE, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  calc _ ≤ (Bb + (4 + 2 * Bb ^ 2) * eB) * (E * E) := h1
    _ ≤ (Bb + (4 + 2 * Bb ^ 2) * eB) * (Real.exp (2 * (L * A0)) * Real.exp ((2 * L) * |X|)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring
theorem foc_R_meas {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ} (ha : Measurable a) (Bb : ℝ) :
    Measurable (fun ω => Bb + 2 * (a ω ^ 2 + Bb ^ 2) * Real.exp (|a ω| + Bb)) :=
  measurable_const.add ((measurable_const.mul ((ha.pow_const 2).add measurable_const)).mul
    (Real.measurable_exp.comp (ha.abs.add measurable_const)))
theorem foc_deriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D a b : Ω → ℝ}
    (Bb θ0 : ℝ) (hθ0 : 0 < θ0) (hθ01 : θ0 ≤ 1) (hD0 : ∀ ω, 0 ≤ D ω)
    (hbb : ∀ ω, |b ω| ≤ Bb) (hint0 : Integrable D μ)
    (hinta : Integrable (fun ω => D ω * a ω) μ)
    (hintR : Integrable (fun ω => D ω * (Bb + 2 * (a ω ^ 2 + Bb ^ 2) * Real.exp (|a ω| + Bb))) μ)
    (hIC : ∀ θ, 0 < θ → θ ≤ θ0 → ∫⁻ ω, ENNReal.ofReal (D ω) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (D ω * Real.exp (θ * a ω + θ ^ 2 * b ω)) ∂μ) :
    0 ≤ ∫ ω, D ω * a ω ∂μ := by
  set R : Ω → ℝ := fun ω => Bb + 2 * (a ω ^ 2 + Bb ^ 2) * Real.exp (|a ω| + Bb) with hR
  have key : ∀ θ, 0 < θ → θ ≤ θ0 →
      0 ≤ (∫ ω, D ω * a ω ∂μ) + θ * ∫ ω, D ω * R ω ∂μ := by
    intro θ hθ hθle
    have hθ1 : θ ≤ 1 := hθle.trans hθ01
    have hpt : ∀ ω, D ω * Real.exp (θ * a ω + θ ^ 2 * b ω)
        ≤ D ω * (1 + θ * a ω + θ ^ 2 * R ω) := fun ω =>
      mul_le_mul_of_nonneg_left (foc_exp_quad θ (a ω) (b ω) Bb hθ.le hθ1 (hbb ω)) (hD0 ω)
    have hnn : ∀ ω, 0 ≤ D ω * (1 + θ * a ω + θ ^ 2 * R ω) := fun ω =>
      le_trans (mul_nonneg (hD0 ω) (Real.exp_pos _).le) (hpt ω)
    have hsum : Integrable (fun ω => D ω + θ * (D ω * a ω) + θ ^ 2 * (D ω * R ω)) μ :=
      (hint0.add (hinta.const_mul θ)).add (hintR.const_mul (θ ^ 2))
    have hfeq : (fun ω => D ω * (1 + θ * a ω + θ ^ 2 * R ω))
        = fun ω => D ω + θ * (D ω * a ω) + θ ^ 2 * (D ω * R ω) := by
      funext ω; ring
    have hintS : Integrable (fun ω => D ω * (1 + θ * a ω + θ ^ 2 * R ω)) μ := by
      rw [hfeq]; exact hsum
    have h2 : ∫⁻ ω, ENNReal.ofReal (D ω) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (D ω * (1 + θ * a ω + θ ^ 2 * R ω)) ∂μ :=
      (hIC θ hθ hθle).trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω))
    rw [← ofReal_integral_eq_lintegral_ofReal hint0 (ae_of_all _ hD0),
      ← ofReal_integral_eq_lintegral_ofReal hintS (ae_of_all _ hnn),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn), hfeq] at h2
    have e1 : ∫ ω, (D ω + θ * (D ω * a ω) + θ ^ 2 * (D ω * R ω)) ∂μ
        = (∫ ω, D ω ∂μ) + θ * (∫ ω, D ω * a ω ∂μ) + θ ^ 2 * ∫ ω, D ω * R ω ∂μ := by
      rw [integral_add (f := fun ω => D ω + θ * (D ω * a ω))
          (g := fun ω => θ ^ 2 * (D ω * R ω)) (hint0.add (hinta.const_mul θ))
          (hintR.const_mul _),
        integral_add (f := D) (g := fun ω => θ * (D ω * a ω)) hint0 (hinta.const_mul θ),
        integral_const_mul, integral_const_mul]
    rw [e1] at h2
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_pos_of_neg hθ hneg
    nlinarith
  by_contra hA
  rw [not_le] at hA
  set A := ∫ ω, D ω * a ω ∂μ
  set B := ∫ ω, D ω * R ω ∂μ
  set θ := min θ0 (-A / (2 * (|B| + 1))) with hθ
  have hpos : 0 < 2 * (|B| + 1) := by positivity
  have hθp : 0 < θ := lt_min hθ0 (div_pos (by linarith) hpos)
  have h1 := key θ hθp (min_le_left _ _)
  have h2 : θ * (2 * (|B| + 1)) ≤ -A := by
    have := min_le_right θ0 (-A / (2 * (|B| + 1)))
    rw [← hθ, le_div_iff₀ hpos] at this
    exact this
  have h3 : θ * B ≤ θ * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hθp.le
  nlinarith
theorem dn_lp (P : Params N d) {ξ : PathSpace P.T → ℝ} (hξ : IsContract P ξ) {ν : Control P}
    {Q : Measure (PathSpace P.T)} (hadm : IsAdmissible P ν Q) :
    ∃ m : ℝ, 1 < m ∧ ∫⁻ ω, ENNReal.ofReal (Dn P ξ ν ω) ^ m ∂Q < ⊤ := by
  obtain ⟨hξmeas, m, hm1, hfin⟩ := hξ
  have hξm : ∫⁻ ω, ENNReal.ofReal (Real.exp (-P.r * m * ξ ω)) ∂Q < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt le_self_add hfin)
    exact le_iSup_of_le ν (le_iSup_of_le Q (le_iSup_of_le hadm le_rfl))
  have hξm' : Measurable ξ := hξmeas.mono ((canonFilt P.T).le _) le_rfl
  set m' : ℝ := (1 + m) / 2 with hm'
  have hm'0 : 0 < m' := by rw [hm']; linarith
  set p : ℝ := m / m' with hp
  have hp1 : 1 < p := by rw [hp, lt_div_iff₀ hm'0, hm']; linarith
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hq0 : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  refine ⟨m', by rw [hm']; linarith, ?_⟩
  have heq : ∀ ω, ENNReal.ofReal (Dn P ξ ν ω) ^ m'
      = ENNReal.ofReal (Real.exp (-P.r * m' * ξ ω) * Real.exp (-P.r * m' * foc_Y P ν ω)) := by
    intro ω
    unfold Dn
    rw [foc_exp_rpow _ _ hm'0.le, ← Real.exp_add]
    unfold foc_Y
    congr 2
    ring
  simp_rw [heq]
  refine foc_young (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (Real.measurable_exp.comp (measurable_const.mul hξm')).aemeasurable hpq ?_ ?_
  · have : ∀ ω, ENNReal.ofReal (Real.exp (-P.r * m' * ξ ω)) ^ p
        = ENNReal.ofReal (Real.exp (-P.r * m * ξ ω)) := by
      intro ω
      rw [foc_exp_rpow _ _ (by linarith)]
      congr 2
      rw [hp]
      field_simp
    simp_rw [this]
    exact hξm
  · have : ∀ ω, ENNReal.ofReal (Real.exp (-P.r * m' * foc_Y P ν ω)) ^ (p / (p - 1))
        = ENNReal.ofReal (Real.exp ((-P.r * m' * (p / (p - 1))) * foc_Y P ν ω)) := by
      intro ω
      rw [foc_exp_rpow _ _ hq0]
      congr 2
      ring
    simp_rw [this]
    exact foc_expY_lt_top P hadm _
theorem foc (P : Params N d) {ξ : PathSpace P.T → ℝ} (hξ : IsContract P ξ) {ν : Control P}
    {Q : Measure (PathSpace P.T)} [IsProbabilityMeasure Q] (hopt : IsOptimalResponse P ξ ν Q)
    {I : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ}
    (hI : (mdOf P ν Q hopt.1).IsSI (wP P ν) I) (n j : ℕ) (ℓ : PathSpace P.T → ℝ)
    (hℓ : StronglyMeasurable[canonFilt P.T ((mdOf P ν Q hopt.1).grid n j)] ℓ) (L : ℝ)
    (hℓ0 : ∀ ω, 0 ≤ ℓ ω) (hL : ∀ ω, ℓ ω ≤ L) :
    Integrable (fun ω => Dn P ξ ν ω * ℓ ω *
      (I ((mdOf P ν Q hopt.1).grid n (j + 1)) ω - I ((mdOf P ν Q hopt.1).grid n j) ω
        - 2 * P.r * ∫ s in ((mdOf P ν Q hopt.1).grid n j : ℝ)..((mdOf P ν Q hopt.1).grid n (j + 1) : ℝ),
            kcP P ν (clampT P s) ω)) Q ∧
    ∫ ω, Dn P ξ ν ω * ℓ ω *
      (I ((mdOf P ν Q hopt.1).grid n (j + 1)) ω - I ((mdOf P ν Q hopt.1).grid n j) ω
        - 2 * P.r * ∫ s in ((mdOf P ν Q hopt.1).grid n j : ℝ)..((mdOf P ν Q hopt.1).grid n (j + 1) : ℝ),
            kcP P ν (clampT P s) ω) ∂Q ≤ 0 := by
  have hadm := hopt.1
  obtain ⟨m, hm1, hDlp⟩ := dn_lp P hξ hadm
  have hDm : Measurable (Dn P ξ ν) := measurable_Dn P hξ.1 ν
  have hD0 : ∀ ω, 0 ≤ Dn P ξ ν ω := fun ω => (Real.exp_pos _).le
  have h12 := foc_grid_mono P hadm n j
  have hIC := foc_ic P hopt hI n j ℓ hℓ L hℓ0 hL
  have hL0 : 0 ≤ L := (hℓ0 0).trans (hL 0)
  have hK0 := foc_K_nonneg P
  have hr := P.hr
  have hT := P.hT
  have hℓm : Measurable ℓ := hℓ.measurable.mono ((canonFilt P.T).le _) le_rfl
  have hXm : Measurable (fun ω => I ((mdOf P ν Q hadm).grid n (j + 1)) ω
      - I ((mdOf P ν Q hadm).grid n j) ω) :=
    ((hI.1 _).measurable.mono ((canonFilt P.T).le _) le_rfl).sub
      ((hI.1 _).measurable.mono ((canonFilt P.T).le _) le_rfl)
  have hXe : ∀ c, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (I ((mdOf P ν Q hadm).grid n (j + 1)) ω
      - I ((mdOf P ν Q hadm).grid n j) ω))) ∂Q < ⊤ := by
    intro c
    have := DRS.MD.SI_expbound (mdOf P ν Q hadm) (wP_prog P ν) (Wb P) (wP_abs_le P ν) hI
      _ _ h12 c Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    exact lt_of_le_of_lt this (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  obtain ⟨Ck, hCk0, hCk⟩ := kcP_abs_le P
  have hSS : 0 ≤ ∑ j, P.σ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hwwb : ∀ t ω, |foc_wwP P ν t ω| ≤ Wb P ^ 2 * (∑ j, P.σ j ^ 2) := by
    intro t ω
    have hu := uP_mem P ν t ω
    unfold foc_wwP
    rw [abs_mul, abs_pow, abs_of_nonneg hu.1]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (wP_abs_le P ν t ω) 2) hu.2 hu.1
      (sq_nonneg _)
  have hKcb := foc_cI_abs P Ck (hCk ν) ((mdOf P ν Q hadm).grid n j)
    ((mdOf P ν Q hadm).grid n (j + 1))
  have hKc2b := foc_cI_abs P (foc_K P * Ck) (foc_kkP_abs P Ck hCk ν)
    ((mdOf P ν Q hadm).grid n j) ((mdOf P ν Q hadm).grid n (j + 1))
  have hQwb := foc_cI_abs P _ hwwb ((mdOf P ν Q hadm).grid n j)
    ((mdOf P ν Q hadm).grid n (j + 1))
  have hKcm := foc_measurable_cI P (kcP_prog P ν) Ck (hCk ν) ((mdOf P ν Q hadm).grid n j)
    ((mdOf P ν Q hadm).grid n (j + 1))
  have hBb0 : 0 ≤ L ^ 2 * ((1 / 2) * (Wb P ^ 2 * (∑ j, P.σ j ^ 2) * P.T)
      + P.r * (foc_K P * Ck * P.T)) := by
    have : 0 ≤ Wb P ^ 2 * (∑ j, P.σ j ^ 2) := (abs_nonneg _).trans (hwwb ⟨0, le_rfl, P.hT.le⟩ 0)
    positivity
  have hbb : ∀ ω, |ℓ ω ^ 2 * (-(1 / 2) * foc_cI P (foc_wwP P ν) ((mdOf P ν Q hopt.1).grid n j)
              ((mdOf P ν Q hopt.1).grid n (j + 1)) ω
          + P.r * foc_cI P (foc_kkP P ν) ((mdOf P ν Q hopt.1).grid n j)
              ((mdOf P ν Q hopt.1).grid n (j + 1)) ω)|
      ≤ L ^ 2 * ((1 / 2) * (Wb P ^ 2 * (∑ j, P.σ j ^ 2) * P.T)
        + P.r * (foc_K P * Ck * P.T)) := by
    intro ω
    rw [abs_mul, abs_pow, abs_of_nonneg (hℓ0 ω)]
    have hl2 : ℓ ω ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (hℓ0 ω) (hL ω) 2
    refine mul_le_mul hl2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (sq_nonneg _)
    rw [abs_mul, abs_mul, abs_of_pos hr, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := hQwb ω
    have := hKc2b ω
    nlinarith
  have haa : ∀ ω, |ℓ ω * (-(I ((mdOf P ν Q hadm).grid n (j + 1)) ω
        - I ((mdOf P ν Q hadm).grid n j) ω) + 2 * P.r * foc_cI P (kcP P ν)
          ((mdOf P ν Q hadm).grid n j) ((mdOf P ν Q hadm).grid n (j + 1)) ω)|
      ≤ L * (|I ((mdOf P ν Q hadm).grid n (j + 1)) ω - I ((mdOf P ν Q hadm).grid n j) ω|
        + 2 * P.r * (Ck * P.T)) := by
    intro ω
    rw [abs_mul, abs_of_nonneg (hℓ0 ω)]
    refine mul_le_mul (hL ω) ((abs_add_le _ _).trans ?_) (abs_nonneg _) hL0
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := hKcb ω
    nlinarith
  have ham : Measurable (fun ω => ℓ ω * (-(I ((mdOf P ν Q hadm).grid n (j + 1)) ω
        - I ((mdOf P ν Q hadm).grid n j) ω) + 2 * P.r * foc_cI P (kcP P ν)
          ((mdOf P ν Q hadm).grid n j) ((mdOf P ν Q hadm).grid n (j + 1)) ω)) :=
    hℓm.mul (hXm.neg.add (measurable_const.mul hKcm))
  have hA00 : 0 ≤ 2 * P.r * (Ck * P.T) := by positivity
  have hint1 : Integrable (fun ω => Dn P ξ ν ω * 1) Q :=
    foc_int_mul hD0 hDm hm1 hDlp (aestronglyMeasurable_const) hXm hXe 1 0 zero_le_one
      (fun ω => by simp)
  have hint0 : Integrable (Dn P ξ ν) Q := by simpa using hint1
  have hinta := foc_int_mul hD0 hDm hm1 hDlp ham.aestronglyMeasurable hXm hXe
    (L * (1 + 2 * P.r * (Ck * P.T))) 1 (by positivity) (fun ω => by
        refine (haa ω).trans (le_of_le_of_eq
          (mul_le_mul_of_nonneg_left (foc_abs_le_exp _ _ hA00) hL0) (by rw [one_mul]; ring)))
  have hintR := foc_int_mul hD0 hDm hm1 hDlp (foc_R_meas ham _).aestronglyMeasurable hXm hXe
    _ (2 * L)
    (by positivity) (fun ω => foc_R_bound _ _ _ L _ hBb0 (haa ω))
  have hθ0 : 0 < min 1 (1 / (L * foc_K P + 1)) := lt_min one_pos (by positivity)
  have hmain := foc_deriv (μ := Q) _ _ hθ0 (min_le_left _ _) hD0 hbb hint0 hinta hintR
    (fun θ hθ hθle => by
      have h := hθle.trans (min_le_right _ _)
      have hpos : 0 < L * foc_K P + 1 := by positivity
      rw [le_div_iff₀ hpos] at h
      exact hIC θ hθ.le (by nlinarith [mul_nonneg hL0 hK0]))
  have hEq : (fun ω => Dn P ξ ν ω * ℓ ω *
      (I ((mdOf P ν Q hopt.1).grid n (j + 1)) ω - I ((mdOf P ν Q hopt.1).grid n j) ω
        - 2 * P.r * ∫ s in ((mdOf P ν Q hopt.1).grid n j : ℝ)..((mdOf P ν Q hopt.1).grid n (j + 1) : ℝ),
            kcP P ν (clampT P s) ω))
      = fun ω => -(Dn P ξ ν ω * (ℓ ω * (-(I ((mdOf P ν Q hadm).grid n (j + 1)) ω
        - I ((mdOf P ν Q hadm).grid n j) ω) + 2 * P.r * foc_cI P (kcP P ν)
          ((mdOf P ν Q hadm).grid n j) ((mdOf P ν Q hadm).grid n (j + 1)) ω))) := by
    funext ω
    unfold foc_cI
    ring
  rw [hEq, integral_neg]
  exact ⟨hinta.neg, by linarith⟩
end DRX
end DemandResponse.SecondBest


