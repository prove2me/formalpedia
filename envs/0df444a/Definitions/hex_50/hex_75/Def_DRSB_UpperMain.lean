-- Prove2me | Definitions.hex_50.hex_75.Def_DRSB_UpperMain
-- name    : DRSB_UpperMain
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:05:42.382425+00:00
-- url     : https://prove2.me/theorems/5075190f-98db-5dc1-9a09-e52f4b9b9de4
-- title:
--   Upper bound for the second-best value
-- statement:
--   $V^{SB}\le U(v(0,X_0)-L_0)$, by Hölder's inequality with weights $p/(r+p)$, $r/(r+p)$, the bound $\mathbb E[DW]\le e^{-rL_0}$ and the pointwise inequality.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_3a.hex_7a.Def_DRSB_UpperTele
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.SecondBest
namespace DRX
variable {N d : ℕ}
noncomputable def upm_a (P : Params N d) : ℝ := P.r / (P.r + P.p)
theorem upm_coef (P : Params N d) :
    0 < upm_a P ∧ 0 < bco P ∧ bco P + upm_a P = 1 ∧ P.r * bco P = rho P ∧
      P.p * upm_a P = rho P := by
  have hr := P.hr
  have hp := P.hp
  have hrp : 0 < P.r + P.p := by linarith
  refine ⟨div_pos hr hrp, div_pos hp hrp, ?_, ?_, ?_⟩
  · unfold bco upm_a; field_simp; ring
  · unfold bco rho; field_simp
  · unfold upm_a rho; field_simp
theorem upm_meas_eval (P : Params N d) (t : Set.Icc (0 : ℝ) P.T) :
    Measurable (fun ω : PathSpace P.T => ω t) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun t : Set.Icc (0 : ℝ) P.T =>
    MeasurableSpace.comap (fun ω : PathSpace P.T => ω t) inferInstance) t
theorem upm_meas_cont (P : Params N d) (u : ℝ → PathSpace P.T → ℝ)
    (hc : ∀ ω, Continuous fun s => u s ω) (hm : ∀ s, Measurable (u s)) :
    Measurable (fun ω => ∫ s in (0 : ℝ)..P.T, u s ω) := by
  have hu : StronglyMeasurable (Function.uncurry u) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc
      (fun s => (hm s).stronglyMeasurable)
  have := hu.integral_prod_left (μ := volume.restrict (Set.Ioc 0 P.T))
  simp_rw [intervalIntegral.integral_of_le P.hT.le]
  exact this.measurable
theorem upm_prog_tau (P : Params N d) :
    IsStronglyProgressive (canonFilt P.T) (fun (t : Set.Icc (0 : ℝ) P.T) (_ : PathSpace P.T) =>
      P.T - (t : ℝ)) := by
  intro i
  refine Measurable.stronglyMeasurable ?_
  exact measurable_const.sub
    (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst))
theorem upm_prog_cost (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T) (costRate P ν) := by
  intro i
  have h1 : Measurable (fun a : Fin N → ℝ => c1 P a) := by
    unfold c1; fun_prop
  have h2 : Measurable (fun b : Fin d → ℝ => c2 P b) := by
    unfold c2
    refine Finset.measurable_sum _ fun j _ => ?_
    exact measurable_const.mul (((measurable_pi_apply j).inv).sub measurable_const)
  have hα := (ν.α_prog i).measurable
  have hβ := (ν.β_prog i).measurable
  exact ((h1.comp hα).add (measurable_const.mul (h2.comp hβ))).stronglyMeasurable
theorem upm_c1_mem (P : Params N d) {a : Fin N → ℝ} (ha : a ∈ EffA P) :
    0 ≤ c1 P a ∧ c1 P a ≤ (1 / 2) * ∑ i, P.μ i * P.Amax ^ 2 := by
  unfold c1
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (P.hμ i).le)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    have hμ := P.hμ i
    obtain ⟨h0, h1⟩ := ha i
    rw [div_le_iff₀ hμ]
    have : a i ^ 2 ≤ (P.μ i * P.Amax) ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith
theorem upm_c2_mem (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ EffB P) :
    0 ≤ c2 P b ∧ c2 P b ≤ ∑ j, P.σ j ^ 2 / P.lam j * P.ε⁻¹ := by
  unfold c2
  have key : ∀ j, 0 ≤ (b j)⁻¹ - 1 ∧ (b j)⁻¹ - 1 ≤ P.ε⁻¹ := by
    intro j
    obtain ⟨h0, h1⟩ := hb j
    have hε := P.hε
    have hbpos : 0 < b j := lt_of_lt_of_le hε h0
    refine ⟨?_, ?_⟩
    · rw [sub_nonneg]; exact one_le_inv₀ hbpos |>.2 h1
    · have : (b j)⁻¹ ≤ P.ε⁻¹ := inv_anti₀ hε h0
      linarith
  have hc : ∀ j, 0 ≤ P.σ j ^ 2 / P.lam j := fun j => div_nonneg (sq_nonneg _) (P.hlam j).le
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (key j).1
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (key j).2 (hc j)
theorem upm_cost_bound (P : Params N d) (ν : Control P) :
    ∃ B : ℝ, ∀ t ω, |costRate P ν t ω| ≤ B := by
  refine ⟨(1 / 2) * ∑ i, P.μ i * P.Amax ^ 2 + (1 / 2) * ∑ j, P.σ j ^ 2 / P.lam j * P.ε⁻¹,
    fun t ω => ?_⟩
  have h1 := upm_c1_mem P (ν.α_mem t ω)
  have h2 := upm_c2_mem P (ν.β_mem t ω)
  unfold costRate
  rw [abs_of_nonneg (by linarith)]
  linarith
theorem upm_ii (P : Params N d) {f : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ}
    (hf : IsStronglyProgressive (canonFilt P.T) f) (B : ℝ) (hB : ∀ t ω, |f t ω| ≤ B)
    (ω : PathSpace P.T) :
    IntervalIntegrable (fun s => f (clampT P s) ω) volume 0 P.T := by
  have hm := measurable_section P hf ω
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le P.hT.le).2 ?_
  refine Measure.integrableOn_of_bounded (M := B) ?_ hm.aestronglyMeasurable ?_
  · simp
  · exact Filter.Eventually.of_forall fun s => by
      simpa [Real.norm_eq_abs] using hB (clampT P s) ω
theorem upm_holder {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : b + a = 1) {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (b * F ω + a * G ω)) ∂Q ≤
      (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω)) ∂Q) ^ b *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (G ω)) ∂Q) ^ a := by
  have hpq := Real.HolderConjugate.inv_inv hb ha hab
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hpq
    (f := fun ω => ENNReal.ofReal (Real.exp (F ω)) ^ b)
    (g := fun ω => ENNReal.ofReal (Real.exp (G ω)) ^ a)
    ((hF.exp.ennreal_ofReal.pow_const b).aemeasurable)
    ((hG.exp.ennreal_ofReal.pow_const a).aemeasurable)
  have e1 : ∀ ω, ENNReal.ofReal (Real.exp (b * F ω + a * G ω)) =
      ((fun ω => ENNReal.ofReal (Real.exp (F ω)) ^ b) *
        (fun ω => ENNReal.ofReal (Real.exp (G ω)) ^ a)) ω := by
    intro ω
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha.le,
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    ring_nf
  have e2 : ∀ (x : ℝ≥0∞) (c : ℝ), 0 < c → (x ^ c) ^ c⁻¹ = x := fun x c hc =>
    ENNReal.rpow_rpow_inv hc.ne' x
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (b * F ω + a * G ω)) ∂Q
      = ∫⁻ ω, ((fun ω => ENNReal.ofReal (Real.exp (F ω)) ^ b) *
        (fun ω => ENNReal.ofReal (Real.exp (G ω)) ^ a)) ω ∂Q := lintegral_congr e1
    _ ≤ _ := key
    _ = _ := by
      simp only [e2 _ _ hb, e2 _ _ ha, one_div, inv_inv]
theorem upm_final {a : ℝ} (ha : 0 < a) (A B : ℝ) (Y : ℝ≥0∞)
    (h : ENNReal.ofReal (Real.exp A) ≤ ENNReal.ofReal (Real.exp B) * Y ^ a) :
    ENNReal.ofReal (Real.exp ((A - B) / a)) ≤ Y := by
  have h1 : ENNReal.ofReal (Real.exp A) =
      ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (A - B)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
  rw [h1, ENNReal.mul_le_mul_iff_right (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top] at h
  have h2 := ENNReal.rpow_le_rpow h (inv_pos.2 ha).le
  rw [ENNReal.rpow_rpow_inv ha.ne', ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le
    (inv_pos.2 ha).le, ← Real.exp_mul] at h2
  simpa [div_eq_mul_inv] using h2
theorem upm_bnd_sq_mul {x y A B : ℝ} (hx : |x| ≤ A) (hy0 : 0 ≤ y) (hy : y ≤ B) :
    |x ^ 2 * y| ≤ A ^ 2 * B := by
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hy0)]
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hx
  have : x ^ 2 ≤ A ^ 2 := by
    have := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    simpa using this
  exact mul_le_mul this hy hy0 (sq_nonneg _)
theorem upm_lam_prog (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T)
      (fun s ω => bco P * wP P ν s ω + (-(rho P * delta P)) * (P.T - (s : ℝ))) := by
  intro i
  exact (((isStronglyProgressive_const _ (bco P)) i).mul (wP_prog P ν i)).add
    (((isStronglyProgressive_const _ (-(rho P * delta P))) i).mul (upm_prog_tau P i))
theorem upm_lam_bound (P : Params N d) (ν : Control P) (t ω) :
    |bco P * wP P ν t ω + (-(rho P * delta P)) * (P.T - (t : ℝ))|
      ≤ bco P * Wb P + |rho P * delta P| * P.T := by
  have hb := (upm_coef P).2.1
  have hw := wP_abs_le P ν t ω
  have ht0 : 0 ≤ P.T - (t : ℝ) := by linarith [t.2.2]
  have ht1 : P.T - (t : ℝ) ≤ P.T := by linarith [t.2.1]
  calc _ ≤ |bco P * wP P ν t ω| + |(-(rho P * delta P)) * (P.T - (t : ℝ))| := abs_add_le _ _
    _ = bco P * |wP P ν t ω| + |rho P * delta P| * (P.T - (t : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos hb, abs_neg, abs_of_nonneg ht0]
    _ ≤ _ := by
        gcongr
theorem upm_det (P : Params N d) (ξ : PathSpace P.T → ℝ) (ν : Control P)
    {Q : Measure (PathSpace P.T)} (h : IsAdmissible P ν Q)
    (I J : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ) (ω : PathSpace P.T)
    (hM0 : (mdOf P ν Q h).M (mdOf P ν Q h).t0 ω = 0)
    (hJ : J (mdOf P ν Q h).tT ω = ∫ s in (0 : ℝ)..P.T,
      ((mdOf P ν Q h).M ((mdOf P ν Q h).pr s) ω - (mdOf P ν Q h).M (mdOf P ν Q h).t0 ω)) :
    bco P * I (mdOf P ν Q h).tT ω + (-(rho P * delta P)) * J (mdOf P ν Q h).tT ω
      - (1 / 2) * (mdOf P ν Q h).qv
          (fun s ω => bco P * wP P ν s ω + (-(rho P * delta P)) * (P.T - (s : ℝ))) 0 P.T ω
      - rho P * v0 P
    ≤ bco P * (-P.r * (ξ ω + ∫ s in (0 : ℝ)..P.T,
          (P.κ * ω (clampT P s) - costRate P ν (clampT P s) ω))
        + (I (mdOf P ν Q h).tT ω - (1 / 2) * (mdOf P ν Q h).qv (wP P ν) 0 P.T ω
          - 2 * P.r * ∫ s in (0 : ℝ)..P.T, kcP P ν (clampT P s) ω))
      + upm_a P * (-P.p * (-ξ ω - (∫ s in (0 : ℝ)..P.T, P.θ * ω (clampT P s))
          - P.h / 2 * qvIntegral P ν P.T ω)) := by
  obtain ⟨-, hb, -, hrb, hpa⟩ := upm_coef P
  have hT := P.hT
  have hXc : Continuous (fun s => ω (clampT P s)) := ω.continuous.comp (continuous_projIcc (h := P.hT.le))
  have iX : IntervalIntegrable (fun s => ω (clampT P s)) volume 0 P.T :=
    hXc.intervalIntegrable _ _
  obtain ⟨Bc, hBc⟩ := upm_cost_bound P ν
  have iC := upm_ii P (upm_prog_cost P ν) Bc hBc ω
  obtain ⟨Ck, -, hCk⟩ := kcP_abs_le P
  have iK := upm_ii P (kcP_prog P ν) Ck (hCk ν) ω
  have hu : ∀ t ω, |uP P ν t ω| ≤ ∑ j, P.σ j ^ 2 := fun t ω => by
    rw [abs_of_nonneg (uP_mem P ν t ω).1]; exact (uP_mem P ν t ω).2
  have iU := upm_ii P (uP_prog P ν) _ hu ω
  have iL := upm_ii P (f := fun t ω =>
      (bco P * wP P ν t ω + (-(rho P * delta P)) * (P.T - (t : ℝ))) ^ 2 * uP P ν t ω)
    (fun i => (((upm_lam_prog P ν) i).pow 2).mul (uP_prog P ν i))
    ((bco P * Wb P + |rho P * delta P| * P.T) ^ 2 * ∑ j, P.σ j ^ 2)
    (fun t ω => upm_bnd_sq_mul (upm_lam_bound P ν t ω) (uP_mem P ν t ω).1 (uP_mem P ν t ω).2) ω
  have iW := upm_ii P (f := fun t ω => wP P ν t ω ^ 2 * uP P ν t ω)
    (fun i => ((wP_prog P ν i).pow 2).mul (uP_prog P ν i))
    (Wb P ^ 2 * ∑ j, P.σ j ^ 2)
    (fun t ω => upm_bnd_sq_mul (wP_abs_le P ν t ω) (uP_mem P ν t ω).1 (uP_mem P ν t ω).2) ω
  have iE6 := upm_ii P (f := fun t ω => (P.T - (t : ℝ)) * eP P ν t ω)
    (fun i => ((upm_prog_tau P) i).mul (eP_prog P ν i))
    (P.T * (muBar P * P.Amax))
    (fun t ω => by
      have ht0 : 0 ≤ P.T - (t : ℝ) := by linarith [t.2.2]
      have ht1 : P.T - (t : ℝ) ≤ P.T := by linarith [t.2.1]
      have he := eP_mem P ν t ω
      rw [abs_of_nonneg (mul_nonneg ht0 he.1)]
      exact mul_le_mul ht1 he.2 he.1 hT.le) ω
  have hpt : ∀ s : ℝ, Psi P (clampT P s : ℝ) (ν.α (clampT P s) ω) (ν.β (clampT P s) ω) =
      1 / 2 * ((bco P * wP P ν (clampT P s) ω + (-(rho P * delta P)) * (P.T - (clampT P s : ℝ)))
          ^ 2 * uP P ν (clampT P s) ω)
        - bco P / 2 * (wP P ν (clampT P s) ω ^ 2 * uP P ν (clampT P s) ω)
        - 2 * rho P * kcP P ν (clampT P s) ω
        + rho P * costRate P ν (clampT P s) ω
        + rho P * P.h / 2 * uP P ν (clampT P s) ω
        + rho P * delta P * ((P.T - (clampT P s : ℝ)) * eP P ν (clampT P s) ω) := by
    intro s
    simp only [Psi, wP, eP, uP, kcP, costRate]
    ring
  have j1 := iL.const_mul (1 / 2)
  have j2 := iW.const_mul (bco P / 2)
  have j3 := iK.const_mul (2 * rho P)
  have j4 := iC.const_mul (rho P)
  have j5 := iU.const_mul (rho P * P.h / 2)
  have j6 := iE6.const_mul (rho P * delta P)
  have iPsi : IntervalIntegrable (fun s : ℝ =>
      Psi P (clampT P s : ℝ) (ν.α (clampT P s) ω) (ν.β (clampT P s) ω)) volume 0 P.T := by
    simp_rw [hpt]
    exact ((((j1.sub j2).sub j3).add j4).add j5).add j6
  have R4 : (∫ s in (0 : ℝ)..P.T,
      Psi P (clampT P s : ℝ) (ν.α (clampT P s) ω) (ν.β (clampT P s) ω)) =
      1 / 2 * (∫ s in (0 : ℝ)..P.T,
          (bco P * wP P ν (clampT P s) ω + (-(rho P * delta P)) * (P.T - (clampT P s : ℝ)))
            ^ 2 * uP P ν (clampT P s) ω)
        - bco P / 2 * (∫ s in (0 : ℝ)..P.T, wP P ν (clampT P s) ω ^ 2 * uP P ν (clampT P s) ω)
        - 2 * rho P * (∫ s in (0 : ℝ)..P.T, kcP P ν (clampT P s) ω)
        + rho P * (∫ s in (0 : ℝ)..P.T, costRate P ν (clampT P s) ω)
        + rho P * P.h / 2 * (∫ s in (0 : ℝ)..P.T, uP P ν (clampT P s) ω)
        + rho P * delta P * (∫ s in (0 : ℝ)..P.T,
            (P.T - (clampT P s : ℝ)) * eP P ν (clampT P s) ω) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_add ((((j1.sub j2).sub j3).add j4).add j5) j6,
      intervalIntegral.integral_add (((j1.sub j2).sub j3).add j4) j5,
      intervalIntegral.integral_add ((j1.sub j2).sub j3) j4,
      intervalIntegral.integral_sub (j1.sub j2) j3,
      intervalIntegral.integral_sub j1 j2]
    simp only [intervalIntegral.integral_const_mul]
  have hcl : ∀ s ∈ Set.uIcc (0 : ℝ) P.T, (clampT P s : ℝ) = s := by
    intro s hs
    rw [Set.uIcc_of_le hT.le] at hs
    simp [clampT, Set.projIcc_of_mem _ hs]
  have R6 : (∫ s in (0 : ℝ)..P.T, (P.T - s) * eP P ν (clampT P s) ω) =
      ∫ s in (0 : ℝ)..P.T, (P.T - (clampT P s : ℝ)) * eP P ν (clampT P s) ω := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hcl s hs]
  have R1 : (∫ s in (0 : ℝ)..P.T, (P.κ * ω (clampT P s) - costRate P ν (clampT P s) ω)) =
      P.κ * (∫ s in (0 : ℝ)..P.T, ω (clampT P s)) -
        ∫ s in (0 : ℝ)..P.T, costRate P ν (clampT P s) ω := by
    rw [intervalIntegral.integral_sub (iX.const_mul P.κ) iC, intervalIntegral.integral_const_mul]
  have R2 : (∫ s in (0 : ℝ)..P.T, P.θ * ω (clampT P s)) =
      P.θ * ∫ s in (0 : ℝ)..P.T, ω (clampT P s) := intervalIntegral.integral_const_mul _ _
  have R3 := int_X_eq P ν h ω
  have hmc : Continuous (fun s : ℝ => mSB P (clampT P s : ℝ)) :=
    (mSB_continuous P).comp (continuous_subtype_val.comp (continuous_projIcc (h := P.hT.le)))
  have R5 : -(rho P * ∫ s in (0 : ℝ)..P.T, mSB P s) ≤
      ∫ s in (0 : ℝ)..P.T, Psi P (clampT P s : ℝ) (ν.α (clampT P s) ω) (ν.β (clampT P s) ω) := by
    have e1 : (∫ s in (0 : ℝ)..P.T, mSB P s) = ∫ s in (0 : ℝ)..P.T, mSB P (clampT P s : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      simp only [hcl s hs]
    rw [e1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hT.le
      ((hmc.intervalIntegrable _ _).const_mul _).neg iPsi fun s _ => ?_
    exact psi_ge P _ (clampT P s).2.2 _ (ν.α_mem _ _) _ (ν.β_mem _ _)
  have hq1 : (mdOf P ν Q h).qv
      (fun s ω => bco P * wP P ν s ω + (-(rho P * delta P)) * (P.T - (s : ℝ))) 0 P.T ω =
      ∫ s in (0 : ℝ)..P.T,
          (bco P * wP P ν (clampT P s) ω + (-(rho P * delta P)) * (P.T - (clampT P s : ℝ)))
            ^ 2 * uP P ν (clampT P s) ω := rfl
  have hq2 : (mdOf P ν Q h).qv (wP P ν) 0 P.T ω =
      ∫ s in (0 : ℝ)..P.T, wP P ν (clampT P s) ω ^ 2 * uP P ν (clampT P s) ω := rfl
  have hq3 : qvIntegral P ν P.T ω = ∫ s in (0 : ℝ)..P.T, uP P ν (clampT P s) ω := rfl
  have hδ : delta P = P.κ - P.θ := rfl
  rw [R6] at R3
  rw [R4] at R5
  rw [hq1, hq2, hq3, R1, R2, R3, hJ, hM0]
  unfold v0
  generalize (∫ s in (0 : ℝ)..P.T, costRate P ν (clampT P s) ω) = C at R5 ⊢
  generalize (∫ s in (0 : ℝ)..P.T, kcP P ν (clampT P s) ω) = K at R5 ⊢
  generalize (∫ s in (0 : ℝ)..P.T, uP P ν (clampT P s) ω) = U at R5 ⊢
  generalize (∫ s in (0 : ℝ)..P.T, mSB P s) = Im at R5 ⊢
  generalize (∫ s in (0 : ℝ)..P.T,
      (P.T - (clampT P s : ℝ)) * eP P ν (clampT P s) ω) = E6 at R5 ⊢
  generalize (∫ s in (0 : ℝ)..P.T, wP P ν (clampT P s) ω ^ 2 * uP P ν (clampT P s) ω) = W
    at R5 ⊢
  generalize (∫ s in (0 : ℝ)..P.T,
      (bco P * wP P ν (clampT P s) ω + (-(rho P * delta P)) * (P.T - (clampT P s : ℝ)))
        ^ 2 * uP P ν (clampT P s) ω) = L at R5 ⊢
  generalize (∫ s in (0 : ℝ)..P.T,
      ((mdOf P ν Q h).M ((mdOf P ν Q h).pr s) ω - 0)) = Mm at R5 ⊢
  generalize I (mdOf P ν Q h).tT ω = IT
  generalize ξ ω = x
  linear_combination R5 + (x + P.κ * (P.T * P.X0 - E6 + Mm + P.T * 0) - C + 2 * K) * hrb
    - (x + P.θ * (P.T * P.X0 - E6 + Mm + P.T * 0) + P.h / 2 * U) * hpa
    - (rho P * (P.T * P.X0 - E6 + Mm + P.T * 0)) * hδ
theorem upm_ac (P : Params N d) {ξ : PathSpace P.T → ℝ} (hVA : (P.R0 : EReal) ≤ VA P ξ)
    {ν : Control P} {Q : Measure (PathSpace P.T)} (hopt : IsOptimalResponse P ξ ν Q) :
    ∫⁻ ω, ENNReal.ofReal (Dn P ξ ν ω) ∂Q ≤ ENNReal.ofReal (Real.exp (-P.r * L0 P)) := by
  have h : (P.R0 : EReal) ≤ JA P ξ ν Q := hopt.2 ▸ hVA
  have hR : Real.exp (-P.r * L0 P) = -P.R0 := by
    unfold L0
    rw [show -P.r * (-(1 / P.r) * Real.log (-P.R0)) = Real.log (-P.R0) by
      field_simp [P.hr.ne']]
    exact Real.exp_log (by linarith [P.hR0])
  rw [hR]
  have h2 : ((∫⁻ ω, ENNReal.ofReal (Dn P ξ ν ω) ∂Q : ℝ≥0∞) : EReal) ≤ -(P.R0 : EReal) :=
    EReal.le_neg.1 h
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
    max_eq_left (by linarith [P.hR0]), EReal.coe_neg]
  exact h2
theorem upm_meas_X (P : Params N d) (c : ℝ) :
    Measurable (fun ω : PathSpace P.T => ∫ s in (0 : ℝ)..P.T, c * ω (clampT P s)) :=
  upm_meas_cont P (fun s ω => c * ω (clampT P s))
    (fun ω => continuous_const.mul (ω.continuous.comp (continuous_projIcc (h := P.hT.le))))
    (fun _ => measurable_const.mul (upm_meas_eval P _))
theorem upper_one (P : Params N d) {ξ : PathSpace P.T → ℝ} (hξ : IsContract P ξ)
    (hVA : (P.R0 : EReal) ≤ VA P ξ) {ν : Control P} {Q : Measure (PathSpace P.T)}
    (hopt : IsOptimalResponse P ξ ν Q) :
    JP P ξ ν Q ≤ ((Uprod P (v0 P - L0 P) : ℝ) : EReal) := by
  have : IsProbabilityMeasure Q := hopt.1.1
  obtain ⟨ha, hb, hab, hrb, hpa⟩ := upm_coef P
  have hξm : Measurable ξ := hξ.1.mono ((canonFilt P.T).le _) le_rfl
  obtain ⟨I, hI⟩ := DRS.MD.exists_SI (mdOf P ν Q hopt.1) (wP P ν) (wP_prog P ν) (Wb P)
    (wP_abs_le P ν)
  obtain ⟨J, hJ, hJT⟩ := DRS.MD.SI_tau (mdOf P ν Q hopt.1)
  have hΛ := DRS.MD.SI_add (mdOf P ν Q hopt.1) (DRS.MD.SI_smul (mdOf P ν Q hopt.1) (bco P) hI)
    (DRS.MD.SI_smul (mdOf P ν Q hopt.1) (-(rho P * delta P)) hJ)
    ((mdOf P ν Q hopt.1).measurable_pr_det (g := fun x => -(rho P * delta P) * (P.T - x))
      (by fun_prop))
  obtain ⟨Bc, hBc⟩ := upm_cost_bound P ν
  obtain ⟨Ck, -, hCk⟩ := kcP_abs_le P
  have hu : ∀ t ω, |uP P ν t ω| ≤ ∑ j, P.σ j ^ 2 := fun t ω => by
    rw [abs_of_nonneg (uP_mem P ν t ω).1]; exact (uP_mem P ν t ω).2
  set F : PathSpace P.T → ℝ := fun ω => -P.r * (ξ ω + ∫ s in (0 : ℝ)..P.T,
          (P.κ * ω (clampT P s) - costRate P ν (clampT P s) ω))
        + (I (mdOf P ν Q hopt.1).tT ω - (1 / 2) * (mdOf P ν Q hopt.1).qv (wP P ν) 0 P.T ω
          - 2 * P.r * ∫ s in (0 : ℝ)..P.T, kcP P ν (clampT P s) ω) with hF
  set G : PathSpace P.T → ℝ := fun ω => -P.p * (-ξ ω - (∫ s in (0 : ℝ)..P.T, P.θ * ω (clampT P s))
          - P.h / 2 * qvIntegral P ν P.T ω) with hG
  have hcostm : Measurable (fun ω : PathSpace P.T => ∫ s in (0 : ℝ)..P.T,
      (P.κ * ω (clampT P s) - costRate P ν (clampT P s) ω)) := by
    have e : (fun ω : PathSpace P.T => ∫ s in (0 : ℝ)..P.T,
        (P.κ * ω (clampT P s) - costRate P ν (clampT P s) ω)) =
        fun ω => (∫ s in (0 : ℝ)..P.T, P.κ * ω (clampT P s)) -
          ∫ s in (0 : ℝ)..P.T, costRate P ν (clampT P s) ω := by
      funext ω
      have hXc : Continuous (fun s => P.κ * ω (clampT P s)) :=
        continuous_const.mul (ω.continuous.comp (continuous_projIcc (h := P.hT.le)))
      exact intervalIntegral.integral_sub (hXc.intervalIntegrable _ _)
        (upm_ii P (upm_prog_cost P ν) Bc hBc ω)
    rw [e]
    exact (upm_meas_X P P.κ).sub
      (measurable_timeIntegral P (upm_prog_cost P ν) Bc hBc 0 P.T)
  have hIm : Measurable (I (mdOf P ν Q hopt.1).tT) :=
    ((hI.1 (mdOf P ν Q hopt.1).tT).measurable).mono ((canonFilt P.T).le _) le_rfl
  have hqm : Measurable (fun ω => (mdOf P ν Q hopt.1).qv (wP P ν) 0 P.T ω) :=
    measurable_timeIntegral P (f := fun t ω => wP P ν t ω ^ 2 * uP P ν t ω)
      (fun i => ((wP_prog P ν i).pow 2).mul (uP_prog P ν i)) (Wb P ^ 2 * ∑ j, P.σ j ^ 2)
      (fun t ω => upm_bnd_sq_mul (wP_abs_le P ν t ω) (uP_mem P ν t ω).1 (uP_mem P ν t ω).2)
      0 P.T
  have hkm := measurable_timeIntegral P (kcP_prog P ν) Ck (hCk ν) 0 P.T
  have hum := measurable_timeIntegral P (uP_prog P ν) _ hu 0 P.T
  have hFm : Measurable F := by
    refine (measurable_const.mul (hξm.add hcostm)).add ((hIm.sub (measurable_const.mul hqm)).sub
      (measurable_const.mul hkm))
  have hGm : Measurable G := by
    refine measurable_const.mul ((hξm.neg.sub (upm_meas_X P P.θ)).sub (measurable_const.mul ?_))
    exact hum
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (F ω)) ∂Q ≤ ENNReal.ofReal (Real.exp (-P.r * L0 P)) := by
    refine le_trans (le_of_eq ?_) ((dw_le P hξ hopt hI).trans (upm_ac P hVA hopt))
    refine lintegral_congr fun ω => ?_
    simp only [hF, Dn, ← Real.exp_add]
  have h3 : ENNReal.ofReal (Real.exp (-(rho P * v0 P))) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (bco P * F ω + upm_a P * G ω)) ∂Q := by
    have hcei := DRS.MD.SI_cei (mdOf P ν Q hopt.1) (upm_lam_prog P ν) _ (upm_lam_bound P ν) hΛ
      (mdOf P ν Q hopt.1).t0 (mdOf P ν Q hopt.1).tT (Subtype.coe_le_coe.1 P.hT.le) 1 Set.univ
      MeasurableSet.univ
    have hz := DRS.MD.SI_zero (mdOf P ν Q hopt.1) hΛ
    rw [Measure.restrict_univ, measure_univ] at hcei
    have hone : ∫⁻ ω, ENNReal.ofReal (Real.exp (bco P * I (mdOf P ν Q hopt.1).tT ω
        + (-(rho P * delta P)) * J (mdOf P ν Q hopt.1).tT ω
        - (1 / 2) * (mdOf P ν Q hopt.1).qv
          (fun s ω => bco P * wP P ν s ω + (-(rho P * delta P)) * (P.T - (s : ℝ))) 0 P.T ω)) ∂Q
        = 1 := by
      rw [← hcei]
      refine lintegral_congr_ae ?_
      filter_upwards [hz] with ω hω
      simp only [Pi.zero_apply] at hω
      rw [hω]
      congr 2
      show _ = 1 * (_ - 0) - 1 ^ 2 / 2 * (mdOf P ν Q hopt.1).qv _ 0 P.T ω
      ring
    calc ENNReal.ofReal (Real.exp (-(rho P * v0 P)))
        = ENNReal.ofReal (Real.exp (-(rho P * v0 P))) * ∫⁻ ω, ENNReal.ofReal (Real.exp
          (bco P * I (mdOf P ν Q hopt.1).tT ω + (-(rho P * delta P)) * J (mdOf P ν Q hopt.1).tT ω
          - (1 / 2) * (mdOf P ν Q hopt.1).qv
            (fun s ω => bco P * wP P ν s ω + (-(rho P * delta P)) * (P.T - (s : ℝ))) 0 P.T ω))
            ∂Q := by rw [hone, mul_one]
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(rho P * v0 P))) * ENNReal.ofReal (Real.exp
          (bco P * I (mdOf P ν Q hopt.1).tT ω + (-(rho P * delta P)) * J (mdOf P ν Q hopt.1).tT ω
          - (1 / 2) * (mdOf P ν Q hopt.1).qv
            (fun s ω => bco P * wP P ν s ω + (-(rho P * delta P)) * (P.T - (s : ℝ))) 0 P.T ω))
            ∂Q := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_M0 P hopt.1, hJT] with ω hM0 hJω
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := upm_det P ξ ν hopt.1 I J ω hM0 hJω
        simp only [hF, hG]
        linarith
  have h4 := upm_holder Q ha hb hab hFm hGm
  have h5 : ENNReal.ofReal (Real.exp (-(rho P * v0 P))) ≤
      ENNReal.ofReal (Real.exp (-P.r * L0 P * bco P)) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (G ω)) ∂Q) ^ upm_a P := by
    refine h3.trans (h4.trans ?_)
    gcongr
    calc (∫⁻ ω, ENNReal.ofReal (Real.exp (F ω)) ∂Q) ^ bco P
        ≤ ENNReal.ofReal (Real.exp (-P.r * L0 P)) ^ bco P := ENNReal.rpow_le_rpow h1 hb.le
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb.le, ← Real.exp_mul]
  have h6 := upm_final ha _ _ _ h5
  have hexp : (-(rho P * v0 P) - -P.r * L0 P * bco P) / upm_a P = -P.p * (v0 P - L0 P) := by
    rw [div_eq_iff ha.ne']
    linear_combination (v0 P - L0 P) * hpa + L0 P * hrb
  rw [hexp] at h6
  unfold JP Uprod
  rw [EReal.coe_neg, EReal.neg_le_neg_iff]
  have e : ((Real.exp (-P.p * (v0 P - L0 P)) : ℝ) : EReal) =
      ((ENNReal.ofReal (Real.exp (-P.p * (v0 P - L0 P))) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le]
  rw [e]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h6
theorem upper (P : Params N d) : VSB P ≤ ((Uprod P (v0 P - L0 P) : ℝ) : EReal) := by
  unfold VSB
  refine iSup₂_le fun ξ hξ => iSup₂_le fun ν Q => iSup_le fun hopt => ?_
  exact upper_one P hξ.1 hξ.2 hopt
end DRX
end DemandResponse.SecondBest


