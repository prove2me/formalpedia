-- Prove2me | solution 1 for P06MomentGapTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:31:20.962325+00:00
-- url     : https://prove2.me/submissions/78272838-4eb4-4439-bcb0-d9b671d0cbff

module
public import Definitions.hex_1c.hex_e2.Def_P06MomentGap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp


@[expose] public section
set_option Elab.async false
namespace P06MomentGap
/-- The monic rescaling of the degree-`m` Chebyshev polynomial at radius `r`. -/
noncomputable def monicScaledChebyshev (m : ℕ) (r : ℝ) : Polynomial ℝ :=
  Polynomial.C (r ^ m / (2 : ℝ) ^ (m - 1)) *
    (Polynomial.Chebyshev.T ℝ (m : ℤ)).comp (Polynomial.C r⁻¹ * Polynomial.X)


/-- The rescaled Chebyshev polynomial is monic in every positive radius, for positive order. -/
theorem monicScaledChebyshev_leadingCoeff {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : r ≠ 0) : (monicScaledChebyshev m r).leadingCoeff = 1 := by
  unfold monicScaledChebyshev
  have hq : (Polynomial.C r⁻¹ * Polynomial.X).natDegree ≠ 0 := by
    simp [hr]
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_comp hq]
  simp only [Polynomial.Chebyshev.leadingCoeff_T,
    Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  simp [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_X]
  have hm' : 0 < m := by omega
  have hpow : (2 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hr, hpow]


/-- The monic rescaling has degree `m` for every positive radius. -/
theorem monicScaledChebyshev_natDegree {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : r ≠ 0) : (monicScaledChebyshev m r).natDegree = m := by
  unfold monicScaledChebyshev
  rw [Polynomial.natDegree_C_mul
      (div_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))),
    Polynomial.natDegree_comp]
  simp [Polynomial.Chebyshev.natDegree_T,
    Polynomial.natDegree_C_mul_X, hr]

/-- Evaluation of the monic rescaling is its scale factor times the contracted Chebyshev value. -/
theorem monicScaledChebyshev_eval (m : ℕ) (r x : ℝ) :
    (monicScaledChebyshev m r).eval x =
      (r ^ m / (2 : ℝ) ^ (m - 1)) *
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (x / r) := by
  unfold monicScaledChebyshev
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_X]
  ring_nf


/-- Chebyshev remains bounded by one when evaluated on a contracted interval. -/
theorem scaled_chebyshev_abs_le_one (m : ℕ) {r x : ℝ}
    (hr : 0 < r) (hx : |x| ≤ r) :
    |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (x / r)| ≤ 1 := by
  have hunit : x / r ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le]
    have hd : |x| / r ≤ 1 := (div_le_one hr).2 hx
    simpa [abs_div, abs_of_pos hr] using hd
  rw [← Real.cos_arccos (Set.mem_Icc.mp hunit).1 (Set.mem_Icc.mp hunit).2]
  rw [Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _
/-- On the contracted interval, the monic rescaling has its smaller norm. -/
theorem monicScaled_inner_bound {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 0 < r) {x : ℝ} (hx : |x| ≤ r) :
    |(monicScaledChebyshev m r).eval x| ≤ r ^ m / (2 : ℝ) ^ (m - 1) := by
  rw [monicScaledChebyshev_eval]
  rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hr.le _) (by positivity))]
  have ha : 0 ≤ r ^ m / (2 : ℝ) ^ (m - 1) :=
    div_nonneg (pow_nonneg hr.le _) (by positivity)
  exact mul_le_of_le_one_right ha (scaled_chebyshev_abs_le_one m hr hx)


/-- Every fixed Chebyshev polynomial has a finite Lipschitz bound on `[-2,2]`. -/
theorem exists_chebyshev_lipschitz_bound (m : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
      |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y -
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| ≤ L * |y - x| := by
  generalize Polynomial.Chebyshev.T ℝ (m : ℤ) = P
  induction P using Polynomial.induction_on with
  | C a => exact ⟨0,le_rfl,by simp⟩
  | add p q ip iq =>
    obtain ⟨A,ha,la⟩ := ip
    obtain ⟨B,hb,lb⟩ := iq
    refine ⟨A+B,add_nonneg ha hb,?_⟩
    intro x hx y hy
    rw [Polynomial.eval_add,Polynomial.eval_add,add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (la x hx y hy) (lb x hx y hy))
  | monomial n a ih =>
    obtain ⟨A,ha,la⟩ := ih
    let p := Polynomial.C a * Polynomial.X^n
    obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (show ContinuousOn (fun x => p.eval x) (Set.Icc (-2:ℝ) 2) from p.continuous.continuousOn)
    refine ⟨2*A+|B|,by positivity,?_⟩
    intro x hx y hy
    have z : |p.eval x| ≤ |B| := by
      simpa only [Real.norm_eq_abs] using (hb x hx).trans (le_abs_self B)
    have yy : |y| ≤ 2 := abs_le.mpr hy
    rw [pow_succ,← mul_assoc]
    change |(p*Polynomial.X).eval y-(p*Polynomial.X).eval x| ≤ _
    simp only [Polynomial.eval_mul,Polynomial.eval_X]
    change |p.eval y*y-p.eval x*x| ≤ _
    rw [show p.eval y*y-p.eval x*x=y*(p.eval y-p.eval x)+p.eval x*(y-x) by ring,
      add_mul,mul_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul yy (la x hx y hy) (abs_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right z (abs_nonneg _))

/-- A contracted Chebyshev polynomial exceeds one on `[-1,1]` only by an amount
linear in the contraction width. -/
theorem contracted_chebyshev_bound (m : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
      |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y -
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| ≤ L * |y - x|)
    {h : ℝ} (hh0 : 0 ≤ h) (hhhalf : h ≤ 1 / 2)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (x / (1 - h))| ≤ 1 + 2 * L * h := by
  have hxabs : |x| ≤ 1 := abs_le.mpr hx
  let r := 1 - h
  have hr : 0 < r := by dsimp [r]; linarith
  have hrhalf : 1 / 2 ≤ r := by dsimp [r]; linarith
  let z := x / r
  have hz : |z| ≤ 2 := by
    dsimp [z]
    rw [abs_div, abs_of_pos hr]
    exact (div_le_iff₀ hr).2 (by linarith only [hxabs, hrhalf])
  have hzmem : z ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp hz
  have dx : z-x = z*h := by unfold z;have nr : r≠0 := hr.ne';field_simp;unfold r;ring
  have d : |z-x| ≤ 2*h := by
    rw [dx,abs_mul,abs_of_nonneg hh0];exact mul_le_mul_of_nonneg_right hz hh0
  have xx : x∈Set.Icc (-2:ℝ) 2 := abs_le.mp (hxabs.trans (by norm_num))
  have u := hLip x xx z hzmem
  let T := Polynomial.Chebyshev.T ℝ (m:ℤ)
  have tx : |T.eval x| ≤ 1 := by
    simpa only [div_one] using scaled_chebyshev_abs_le_one m (by norm_num : (0:ℝ)<1) hxabs
  calc
    |T.eval z| = |T.eval z-T.eval x+T.eval x| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ L*(2*h)+1 := add_le_add (u.trans (mul_le_mul_of_nonneg_left d hL)) tx
    _ = _ := by ring

/-- In the outer strips the monic rescaling is bounded by its scale factor
times the exterior Chebyshev estimate. -/
theorem monicScaled_outer_bound {m : ℕ} (hm : 1 ≤ m) {h L : ℝ}
    (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
      |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y -
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| ≤ L * |y - x|)
    (hh0 : 0 ≤ h) (hhhalf : h ≤ 1 / 2)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(monicScaledChebyshev m (1 - h)).eval x| ≤
      ((1 - h) ^ m / (2 : ℝ) ^ (m - 1)) * (1 + 2 * L * h) := by
  rw [monicScaledChebyshev_eval]
  have hr : 0 ≤ 1 - h := by linarith
  have ha : 0 ≤ (1 - h) ^ m / (2 : ℝ) ^ (m - 1) :=
    div_nonneg (pow_nonneg hr _) (by positivity)
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left
    (contracted_chebyshev_bound m hL hLip hh0 hhhalf hx) ha

end P06MomentGap


namespace P06MomentGap
theorem feasible_polynomial_action_eq_zero {m : ℕ} {T : ℝ} {f : ℝ → ℝ}
    (h : FeasibleDensity m T f) (p : Polynomial ℝ) (hdeg : p.natDegree < m) :
    densityPolynomialAction f p = 0 := by
  rcases h with ⟨_, _, hmom, hf⟩
  have hfi : IntervalIntegrable f MeasureTheory.volume (-1) 1 := by
    rw [intervalIntegrable_iff]
    exact hf
  unfold densityPolynomialAction
  calc
    (∫ x in (-1 : ℝ)..1, f x * p.eval x) =
        ∫ x in (-1 : ℝ)..1, ∑ k ∈ Finset.range m,
          f x * (p.coeff k * x ^ k) := by
      apply intervalIntegral.integral_congr
      intro x hx
      change f x * p.eval x = _
      rw [Polynomial.eval_eq_sum_range' hdeg]
      simp only [Finset.mul_sum]
    _ = ∑ k ∈ Finset.range m,
          ∫ x in (-1 : ℝ)..1, f x * (p.coeff k * x ^ k) := by
      apply intervalIntegral.integral_finsetSum
      intro k hk
      exact hfi.mul_continuousOn
        (continuousOn_const.mul (continuousOn_id.pow k))
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hmk : k < m := Finset.mem_range.mp hk
      have heq :
          (∫ x in (-1 : ℝ)..1, f x * (p.coeff k * x ^ k)) =
            p.coeff k * densityMoment f k := by
        calc
          (∫ x in (-1 : ℝ)..1, f x * (p.coeff k * x ^ k)) =
              ∫ x in (-1 : ℝ)..1, p.coeff k * (x ^ k * f x) := by
            apply intervalIntegral.integral_congr
            intro x hx
            ring
          _ = p.coeff k * densityMoment f k := by
            rw [intervalIntegral.integral_const_mul, densityMoment]
      rw [heq, hmom k hmk]
      ring

/-- A monic degree-`m` polynomial has the same pairing with a feasible density
as the constrained `m`th moment. -/
theorem feasible_monic_polynomial_action {m : ℕ} (hm : 1 ≤ m) {T : ℝ} {f : ℝ → ℝ}
    (hf : FeasibleDensity m T f) (p : Polynomial ℝ)
    (hdeg : p.natDegree = m) (hlc : p.leadingCoeff = 1) :
    densityPolynomialAction f p = densityMoment f m := by
  rcases hf with ⟨hbound, hmass, hmom, hfi⟩
  have hbase : IntervalIntegrable f MeasureTheory.volume (-1) 1 := by
    rw [intervalIntegrable_iff]
    exact hfi
  let xm : Polynomial ℝ := Polynomial.X ^ m
  let q : Polynomial ℝ := p - xm
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp] at hlc
    change (0 : ℝ) = 1 at hlc
    exact zero_ne_one hlc
  have hd : p.degree = xm.degree := by
    calc
      p.degree = (p.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hp0
      _ = m := by rw [hdeg]
      _ = xm.degree := by simp [xm]
  have hlcx : p.leadingCoeff = xm.leadingCoeff := by
    calc
      p.leadingCoeff = 1 := hlc
      _ = xm.leadingCoeff := by
        change 1 = (Polynomial.X ^ m : Polynomial ℝ).leadingCoeff
        exact (Polynomial.leadingCoeff_X_pow (R := ℝ) m).symm
  have hpdeg : p.degree = (m : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp0, hdeg]
  have hqdegD : q.degree < (m : WithBot ℕ) := by
    have htemp := Polynomial.degree_sub_lt_left hd hp0 hlcx
    change (p - xm).degree < (m : WithBot ℕ)
    rw [← hpdeg]
    exact htemp
  have hqdeg : q.natDegree < m := by
    by_cases hq0 : q = 0
    · simp [hq0]
      omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt hq0).2 hqdegD
  have hqzero : densityPolynomialAction f q = 0 :=
    feasible_polynomial_action_eq_zero ⟨hbound, hmass, hmom, hfi⟩ q hqdeg
  have hqint : IntervalIntegrable (fun x : ℝ => f x * q.eval x)
      MeasureTheory.volume (-1) 1 :=
    hbase.mul_continuousOn q.continuous.continuousOn
  have hxint : IntervalIntegrable (fun x : ℝ => f x * xm.eval x)
      MeasureTheory.volume (-1) 1 :=
    hbase.mul_continuousOn xm.continuous.continuousOn
  have hpq : p = q + xm := by
    dsimp [q]
    ring
  have hmon : densityPolynomialAction f xm = densityMoment f m := by
    unfold densityPolynomialAction densityMoment
    apply intervalIntegral.integral_congr
    intro x hx
    simp [xm, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  unfold densityPolynomialAction
  calc
    (∫ x in (-1 : ℝ)..1, f x * p.eval x) =
        ∫ x in (-1 : ℝ)..1, f x * (q.eval x + xm.eval x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      change f x * p.eval x = f x * (q.eval x + xm.eval x)
      rw [hpq, Polynomial.eval_add]
    _ = (∫ x in (-1 : ℝ)..1, f x * q.eval x) +
        ∫ x in (-1 : ℝ)..1, f x * xm.eval x := by
      have hfunc : (fun x : ℝ => f x * (q.eval x + xm.eval x)) =
          (fun x => f x * q.eval x + f x * xm.eval x) := by
        funext x
        ring
      rw [hfunc, intervalIntegral.integral_add hqint hxint]
    _ = densityMoment f m := by
      have hqzero' : (∫ x in (-1 : ℝ)..1, f x * q.eval x) = 0 := by
        simpa [densityPolynomialAction] using hqzero
      have hmon' : (∫ x in (-1 : ℝ)..1, f x * xm.eval x) = densityMoment f m := by
        simpa [densityPolynomialAction] using hmon
      rw [hqzero', hmon']
      simp

/-- The scaled Chebyshev polynomial isolates the `m`th moment exactly. -/
theorem feasible_scaled_chebyshev_action {m : ℕ} (hm : 1 ≤ m) {r T : ℝ}
    (hr : 0 < r) {f : ℝ → ℝ} (hf : FeasibleDensity m T f) :
    densityPolynomialAction f (monicScaledChebyshev m r) = densityMoment f m := by
  apply feasible_monic_polynomial_action hm hf
  · exact monicScaledChebyshev_natDegree hm hr.ne'
  · exact monicScaledChebyshev_leadingCoeff hm hr.ne'

end P06MomentGap



namespace P06MomentGap
open MeasureTheory Polynomial
private noncomputable def bar (r : ℝ) := (Set.Ioc (-r) r).indicator (fun _ => (1:ℝ))
private theorem bar_area {r : ℝ} (hr : 0<r) (hr' : r≤1) :
    (∫ x in (-1:ℝ)..1, (1-bar r x)) = 2*(1-r) := by
  have sub : Set.Ioc (-r) r ⊆ Set.Ioc (-1:ℝ) 1 := Set.Ioc_subset_Ioc (neg_le_neg hr') hr'
  have ib : IntervalIntegrable (bar r) volume (-1:ℝ) 1 :=
    intervalIntegrable_iff.mpr ((integrableOn_const (by simp)).indicator measurableSet_Ioc)
  have hb : (∫ x in (-1:ℝ)..1, bar r x) = ∫ _x in -r..r, (1:ℝ) := by
    unfold bar
    rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
      MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left sub,intervalIntegral.integral_of_le (by linarith only [hr] : -r≤r)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const ib,hb,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul];ring

private theorem majorize {P : ℝ[X]} {K A r : ℝ} {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume (-1:ℝ) 1) (cap : ∀ x ∈ Set.Icc (-1:ℝ) 1, |f x|≤1)
    (hr : 0<r) (hr' : r≤1) (ha : 0≤A)
    (localBound : ∀ x, |x|≤r → |P.eval x|≤K)
    (globalBound : ∀ x ∈ Set.Icc (-1:ℝ) 1, |P.eval x|≤K+A) :
    |∫ x in (-1:ℝ)..1, f x * P.eval x| ≤ K*densityMass f + A*(2*(1-r)) := by
  have ib : IntervalIntegrable (bar r) volume (-1:ℝ) 1 :=
    intervalIntegrable_iff.mpr ((integrableOn_const (by simp)).indicator measurableSet_Ioc)
  have ione : IntervalIntegrable (fun x => 1-bar r x) volume (-1:ℝ) 1 := intervalIntegrable_const.sub ib
  have ii := hi.mul_continuousOn P.continuous.continuousOn
  have ab : (-1:ℝ) ≤ 1 := by norm_num
  rw [densityMass,← bar_area hr hr',← intervalIntegral.integral_const_mul K,
    ← intervalIntegral.integral_const_mul A,← intervalIntegral.integral_add (hi.abs.const_mul K) (ione.const_mul A)]
  refine (intervalIntegral.abs_integral_le_integral_abs ab).trans
    (intervalIntegral.integral_mono_on ab ii.abs ((hi.abs.const_mul K).add (ione.const_mul A)) ?_)
  intro x hx
  rw [abs_mul,mul_comm]
  by_cases e : x ∈ Set.Ioc (-r) r
  · rw [bar,Set.indicator_of_mem e,sub_self,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (localBound x (abs_le.mpr ⟨e.1.le,e.2⟩)) (abs_nonneg _)
  · rw [bar,Set.indicator_of_notMem e,sub_zero]
    exact (mul_le_mul_of_nonneg_right (globalBound x hx) (abs_nonneg (f x))).trans
      (by rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cap x hx) ha))

private theorem strips {m : ℕ} (hm : 0<m) {L h t : ℝ} {f : ℝ → ℝ}
    (hl : 0≤L) (lip : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
      |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y -
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| ≤ L * |y - x|)
    (hp : 0≤h) (hu : h≤1/2) (hf : FeasibleDensity m t f) :
    densityObjective m f ≤ (1-h)^m/2^(m-1) * (t+4*L*h^2) := by
  let r := 1-h
  let P := monicScaledChebyshev m r
  let K := r^m/(2:ℝ)^(m-1)
  have hr : 0<r := by unfold r;linarith only [hu]
  have hr' : r≤1 := sub_le_self _ hp
  have hk : 0≤K := by unfold K;positivity
  have glob (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : |P.eval x| ≤ K + K*(2*L*h) := by
    exact (monicScaled_outer_bound hm hl lip hp hu hx).trans_eq (by unfold K r;ring)
  have bound := majorize (P:=P) (K:=K) (A:=K*(2*L*h)) (intervalIntegrable_iff.mpr hf.2.2.2)
    hf.1 hr hr' (by positivity) (fun x hx => monicScaled_inner_bound hm hr hx) glob
  rw [densityObjective,← feasible_scaled_chebyshev_action hm hr hf,densityPolynomialAction]
  rw [hf.2.1] at bound
  exact bound.trans_eq (by change K*t+K*(2*L*h)*(2*(1-(1-h)))=K*(t+4*L*h^2);ring)

private theorem deficit {m : ℕ} (hm : 0<m) :
    ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ ∀ t : ℝ, 0<t → t<δ → ∀ f,
      FeasibleDensity m t f → densityObjective m f ≤ (2^(m-1) : ℝ)⁻¹*t - c*t^2 := by
  obtain ⟨L,hl,lip⟩ := exists_chebyshev_lipschitz_bound m
  let b := 8*(L+1)
  have hb : 0<b := by unfold b;positivity
  refine ⟨(2^(m-1) : ℝ)⁻¹/(2*b),1,by positivity,by norm_num,?_⟩
  intro t ht ht' f hf
  let h := t/b
  have hp : 0<h := by unfold h;positivity
  have hu : h≤1/2 := (div_le_iff₀ hb).mpr (by unfold b;linarith)
  have eq : t=h*b := (div_mul_cancel₀ _ hb.ne').symm
  have loss : 4*L*h^2 ≤ h*t/2 := by
    have y : h*t/2 = 4*(L+1)*h^2 := by
      conv_lhs => rw [eq]
      unfold b;ring
    rw [y];nlinarith [sq_nonneg h]
  have a := pow_le_of_le_one (show 0≤1-h by linarith) (by linarith) hm.ne'
  have bd : (1-h)^m*(t+4*L*h^2) ≤ t - h*t/2 := by
    apply (mul_le_mul_of_nonneg_right a (by positivity : 0≤t+4*L*h^2)).trans
    nlinarith [show 0≤4*L*h^3 by positivity]
  refine (strips hm hl lip hp.le hu hf).trans ?_
  rw [div_mul_eq_mul_div]
  apply (div_le_div_of_nonneg_right bd (by positivity : (0:ℝ)≤2^(m-1))).trans
  unfold h
  apply le_of_eq;field_simp
end P06MomentGap



noncomputable section
namespace P06MomentGap.Bands
open MeasureTheory Set Polynomial Polynomial.Chebyshev

private def weights (m i : ℕ) : ℝ :=
  (∏ j ∈ (Finset.range (m+1)).erase i, (node m i - node m j))⁻¹ / 2^(m-1)

private theorem quadrature {m : ℕ} (P : ℝ[X]) (hp : P.natDegree ≤ m) :
    ∑ i ∈ Finset.range (m+1), P.eval (node m i)*weights m i = P.coeff m / 2^(m-1) := by
  have hd : P.degree < (Finset.range (m+1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  have h := Lagrange.coeff_eq_sum (strictAntiOn_node m).injOn hd
  rw [Finset.card_range,Nat.add_sub_cancel] at h
  rw [h,Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by simp only [weights,div_eq_mul_inv,mul_assoc])

private theorem unit_sum (m : ℕ) : ∑ i ∈ Finset.range (m+1), |weights m i| = 1 := by
  have h := quadrature (m:=m) (T ℝ m) (by simp)
  have cf : (T ℝ m).coeff m = 2^(m-1) := by
    trans (T ℝ m).leadingCoeff
    · simp [leadingCoeff]
    · simp
  rw [cf,div_self (by positivity)] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i hi
  have im := Finset.mem_range_succ_iff.mp hi
  rw [eval_T_real_node (Finset.mem_Iic.mpr im)]
  have a := inv_pos.mpr (zero_lt_prod_node_sub_node im)
  rw [mul_inv,← inv_pow,inv_neg_one] at a
  have b : 0 < (-1:ℝ)^i * weights m i := by
    rw [weights,← mul_div_assoc];exact div_pos a (by positivity)
  exact (show |weights m i| = |(-1:ℝ)^i * weights m i| by simp [abs_mul]).trans (abs_of_pos b)

private theorem weight_le {m i : ℕ} (hi : i ∈ Finset.range (m+1)) : |weights m i| ≤ 1 := by
  rw [← unit_sum m]
  exact Finset.single_le_sum (f:=fun j => |weights m j|) (fun _ _ => abs_nonneg _) hi

private def centre (m : ℕ) (t : ℝ) (i : ℕ) := (1-t)*node m i
private def cell (m : ℕ) (t : ℝ) (i : ℕ) := Ioc (-t/2+centre m t i) (t/2+centre m t i)
private def box (m : ℕ) (t : ℝ) (w : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range (m+1), (cell m t i).indicator (fun _ => w i) x

private theorem translated {m k : ℕ} (hk : k ≤ m) (t u : ℝ) :
    (∑ i ∈ Finset.range (m+1), (u+centre m t i)^k * weights m i) =
      (if k=m then (1-t)^m else 0) / 2^(m-1) := by
  let z := C (1-t) * X + C u
  have he : z.natDegree ≤ 1 := natDegree_add_le _ _ |>.trans
    (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
  have hz : (z^k).natDegree ≤ k := (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left k he)
  have hv : (z^k).coeff m = if k=m then (1-t)^m else 0 := by
    split
    · rename_i eq;subst k
      simpa [z,coeff_C_mul_X] using (coeff_pow_of_natDegree_le (p:=z) (n:=1) (m:=m) he)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← hv,← quadrature _ (hz.trans hk)]
  exact Finset.sum_congr rfl (fun i _ => by simp [z,centre,add_comm])

private def Isolated (m : ℕ) (t : ℝ) :=
  ∀ i ≤ m, ∀ j ≤ m, ∀ x ∈ cell m t i, x ∈ cell m t j → i = j

private theorem isolate (m : ℕ) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → t < 1 ∧ Isolated m t := by
  let g := fun i => node m i - node m (i+1)
  obtain ⟨a,ha,amin⟩ := Finset.exists_min_image (Finset.range m) g ⟨0, Finset.mem_range.mpr hm⟩
  have ga : 0 < g a := sub_pos.mpr (node_lt (Finset.mem_range.mp ha) (Nat.lt_succ_self a))
  refine ⟨min (1/2) (g a/2),by positivity,?_⟩
  intro t _ ht
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp ht
  refine ⟨by linarith,?_⟩
  have sep (i j : ℕ) (h : i<j) (hj : j≤m) : t/2+centre m t j < -t/2+centre m t i := by
    have u := amin i (Finset.mem_range.mpr (by omega))
    have v : node m j ≤ node m (i+1) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | e
      · exact le_rfl
      · exact (node_lt hj e).le
    have b : g a ≤ node m i-node m j := u.trans (sub_le_sub_left v _)
    have z := mul_le_mul_of_nonneg_left b (show 0 ≤ 1-t by linarith)
    have y := mul_lt_mul_of_pos_right (show 1/2 < 1-t by linarith) ga
    unfold centre;linarith
  intro i hi j hj x xi xj
  rcases lt_trichotomy i j with e|e|e
  · exact False.elim ((sep i j e hj).not_ge (xi.1.le.trans xj.2))
  · exact e
  · exact False.elim ((sep j i e hi).not_ge (xj.1.le.trans xi.2))

private theorem box_value {m : ℕ} {t : ℝ} (h : Isolated m t) (x : ℝ) :
    |box m t (weights m) x| ≤ 1 ∧ |box m t (weights m) x| = box m t (fun i => |weights m i|) x := by
  by_cases u : ∃ i ∈ Finset.range (m+1), x ∈ cell m t i
  · obtain ⟨i,hi,hx⟩ := u
    have single (w : ℕ → ℝ) : box m t w x = w i := by
      unfold box
      rw [Finset.sum_eq_single_of_mem i hi,indicator_of_mem hx]
      intro j hj hji
      exact indicator_of_notMem (fun hjx => hji (h j (Finset.mem_range_succ_iff.mp hj)
        i (Finset.mem_range_succ_iff.mp hi) x hjx hx)) _
    rw [single,single];exact ⟨weight_le hi,rfl⟩
  · push Not at u
    have z (w : ℕ → ℝ) : box m t w x = 0 :=
      Finset.sum_eq_zero (fun i hi => indicator_of_notMem (u i hi) _)
    simp only [z,abs_zero,zero_le_one,and_self]

private theorem box_integrable (m : ℕ) (t : ℝ) (w : ℕ → ℝ) :
    IntegrableOn (box m t w) (uIoc (-1:ℝ) 1) := by
  apply integrable_finsetSum
  intro i _
  exact (integrableOn_const (by simp)).indicator measurableSet_Ioc

private theorem average (m : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (w : ℕ → ℝ) (k : ℕ) :
    (∫ x in (-1:ℝ)..1, x^k * box m t w x) =
      ∫ u in -t/2..t/2, ∑ i ∈ Finset.range (m+1), (u+centre m t i)^k*w i := by
  let F := fun i (x : ℝ) => x^k * w i
  have cf (i : ℕ) : Continuous (F i) := by unfold F;fun_prop
  have step (x : ℝ) : x^k * box m t w x =
      ∑ i ∈ Finset.range (m+1), (cell m t i).indicator (F i) x := by
    rw [box,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases e : x ∈ cell m t i <;> simp [e,F,indicator_of_mem,indicator_of_notMem]
  simp_rw [step]
  rw [intervalIntegral.integral_finsetSum (f:=fun i => (cell m t i).indicator (F i))
    (fun i _ => intervalIntegrable_iff.mpr
      ((intervalIntegrable_iff.mp ((cf i).intervalIntegrable _ _)).indicator measurableSet_Ioc))]
  rw [intervalIntegral.integral_finsetSum (f:=fun i u => F i (u+centre m t i))
    (fun i _ => ((cf i).comp (continuous_id.add continuous_const)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl ?_
  intro i _
  have sub : cell m t i ⊆ Ioc (-1:ℝ) 1 := by
    obtain ⟨l,r⟩ := node_mem_Icc (n:=m) (i:=i)
    apply Ioc_subset_Ioc <;> unfold centre <;> nlinarith
  have meas : MeasurableSet (cell m t i) := measurableSet_Ioc
  rw [intervalIntegral.integral_comp_add_right,intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_indicator meas,Measure.restrict_restrict meas,
    Set.inter_eq_self_of_subset_left sub,intervalIntegral.integral_of_le (by linarith)]
  rfl

theorem attained (m : ℕ) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∃ f, FeasibleDensity m t f ∧
      (2^(m-1) : ℝ)⁻¹*t - (m:ℝ)*(2^(m-1) : ℝ)⁻¹*t^2 ≤ densityObjective m f := by
  obtain ⟨δ,hδ,hs⟩ := isolate m hm
  refine ⟨δ,hδ,?_⟩
  intro t ht hu
  obtain ⟨ht',hi⟩ := hs t ht hu
  have mass : densityMass (box m t (weights m))=t := by
    have av := average m ht ht' (fun i => |weights m i|) 0
    simp only [pow_zero,one_mul,unit_sum,intervalIntegral.integral_const,smul_eq_mul] at av
    unfold densityMass;simp_rw [(fun x => (box_value hi x).2)]
    rw [av];ring
  have moment (k : ℕ) (hk : k ≤ m) :
      densityMoment (box m t (weights m)) k = t * ((if k=m then (1-t)^m else 0) / 2^(m-1)) := by
    unfold densityMoment
    rw [average m ht ht']
    simp_rw [translated hk,intervalIntegral.integral_const,smul_eq_mul];ring
  refine ⟨box m t (weights m),⟨fun x _ => (box_value hi x).1,mass,?_,box_integrable _ _ _⟩,?_⟩
  · intro k hk;rw [moment k hk.le];simp [hk.ne]
  rw [densityObjective,moment m le_rfl,if_pos rfl]
  have bound : 1-(m:ℝ)*t ≤ (1-t)^m := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a:=-t) (by linarith) m
  apply le_trans _ (le_abs_self _)
  have b := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bound (by positivity : (0 : ℝ) ≤ 2^(m-1))) ht.le
  exact (show _ = t*((1-(m:ℝ)*t)/2^(m-1)) by ring).le.trans b
end P06MomentGap.Bands

end

noncomputable section
namespace P06MomentGap.Scaling
open MeasureTheory
variable {H M T t : ℝ} {m : ℕ}
private def unit (H M : ℝ) (f : ℝ → ℝ) := fun x => M⁻¹ * f (H*x)

private theorem power_rule (h : 0<H) (a : 0<M) (f : ℝ → ℝ) (k : ℕ) :
    (∫ x in -H..H, x^k * f x) = M*H^(k+1) * densityMoment (unit H M f) k := by
  have e := intervalIntegral.smul_integral_comp_mul_left
    (a:=(-1:ℝ)) (b:=1) (fun x => x^k * f x) H
  simp only [smul_eq_mul,mul_neg,mul_one] at e
  rw [← e,densityMoment,pow_succ,show M*(H^k*H)=H*(M*H^k) by ring,mul_assoc H]
  apply congrArg (H*·)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _;change (H*x)^k*f (H*x)=M*H^k*(x^k*(M⁻¹*f (H*x)))
  rw [mul_pow];field_simp

private theorem mass_rule (_h : 0<H) (a : 0<M) (f : ℝ → ℝ) :
    (∫ x in -H..H, |f x|) = M*H * densityMass (unit H M f) := by
  have e := intervalIntegral.smul_integral_comp_mul_left
    (a:=(-1:ℝ)) (b:=1) (fun x => |f x|) H
  simp only [smul_eq_mul,mul_neg,mul_one] at e
  rw [← e,densityMass,mul_comm M H,mul_assoc H]
  apply congrArg (H*·)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _;change |f (H*x)|=M*|M⁻¹*f (H*x)|
  rw [abs_mul,abs_inv,abs_of_pos a];field_simp

private theorem feasible_iff (h : 0<H) (a : 0<M) (f : ℝ → ℝ) :
    Physical m H M T f ↔ FeasibleDensity m (T/(M*H)) (unit H M f) := by
  have e : IntervalIntegrable (fun x => f (H*x)) volume (-1) 1 ↔ IntervalIntegrable f volume (-H) H := by
    simpa [h.ne'] using (IntervalIntegrable.comp_mul_left_iff (f:=f) (a:= -H) (b:=H) h.ne')
  constructor
  · rintro ⟨r,mm,z,hf⟩
    refine ⟨?_,?_,?_,intervalIntegrable_iff.mp ((e.mpr hf).const_mul M⁻¹)⟩
    · intro x hx
      obtain ⟨l,u⟩ := hx
      have b := r (H*x) ⟨by nlinarith,by nlinarith⟩
      unfold unit;rw [abs_mul,abs_inv,abs_of_pos a,inv_mul_le_iff₀ a,mul_one];exact b
    · rw [← mm,mass_rule h a,mul_div_cancel_left₀ _ (by positivity)]
    · intro k lk
      have u := z k lk;rw [power_rule h a] at u
      exact (mul_eq_zero.mp u).resolve_left (by positivity)
  · rintro ⟨r,mm,z,hf⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨l,u⟩ := hx
      have b := r (x/H) ⟨(le_div_iff₀ h).mpr (by linarith),(div_le_iff₀ h).mpr (by linarith)⟩
      unfold unit at b;rw [mul_div_cancel₀ _ h.ne',abs_mul,abs_inv,abs_of_pos a,inv_mul_le_iff₀ a,mul_one] at b
      exact b
    · rw [mass_rule h a,mm,mul_div_cancel₀ _ (by positivity)]
    · intro k hk;rw [power_rule h a,z k hk,mul_zero]
    · apply e.mp
      have b := (intervalIntegrable_iff.mpr hf).const_mul M
      simpa [unit,← mul_assoc,a.ne'] using b

private theorem objective (h : 0<H) (a : 0<M) (f : ℝ → ℝ) :
    |∫ x in -H..H, x^m * f x| = M*H^(m+1) * densityObjective m (unit H M f) := by
  rw [power_rule h a,abs_mul,abs_of_pos (by positivity : 0<M*H^(m+1)),densityObjective]

private theorem scaled (hm : 0<m) (h : 0<H) (a : 0<M) (T c : ℝ) :
    M*H^(m+1)*((2^(m-1):ℝ)⁻¹*(T/(M*H)) - c*(T/(M*H))^2) =
      H^m / 2^(m-1)*T - c*H^(m-1)*T^2/M := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one,pow_succ H]
  field_simp

theorem transfer (hm : 0<m)
    (above : ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ ∀ t : ℝ, 0<t → t<δ → ∀ f,
      FeasibleDensity m t f → densityObjective m f ≤ (2^(m-1) : ℝ)⁻¹*t - c*t^2)
    (below : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∃ f, FeasibleDensity m t f ∧
      (2^(m-1) : ℝ)⁻¹*t - (m:ℝ)*(2^(m-1) : ℝ)⁻¹*t^2 ≤ densityObjective m f) : Quadratic m := by
  obtain ⟨c,δ,hc,hd,up⟩ := above
  obtain ⟨ε,he,lo⟩ := below
  refine ⟨c,min δ ε,hc,lt_min hd he,?_⟩
  intro H M T h a pt sm
  have t : 0<T/(M*H) := by positivity
  have cap : 0<M*H^(m+1) := by positivity
  obtain ⟨f,hf,hf'⟩ := lo _ t (lt_min_iff.mp sm).2
  let g := fun x => M*f (x/H)
  have inv : unit H M g=f := by
    funext x;unfold unit g;rw [mul_div_cancel_left₀ _ h.ne',inv_mul_cancel_left₀ a.ne']
  have hg := (feasible_iff h a g (m:=m) (T:=T)).mpr (inv.symm ▸ hf)
  let S := {y : ℝ | ∃ k, Physical m H M T k ∧ |∫ x in -H..H, x^m * k x| = y}
  have gv : |∫ x in -H..H, x^m * g x| ∈ S := ⟨g,hg,rfl⟩
  have ub : H^m / 2^(m-1)*T - c*H^(m-1)*T^2/M ∈ upperBounds S := by
    rintro y ⟨k,hk,rfl⟩
    rw [objective h a,← scaled hm h a]
    exact mul_le_mul_of_nonneg_left (up _ t (lt_min_iff.mp sm).1 _ ((feasible_iff h a k).mp hk)) cap.le
  refine ⟨⟨g,hg⟩,?_,?_⟩
  · exact (le_sub_comm).mpr (csSup_le (s:=S) ⟨_,gv⟩ ub)
  have bot := le_csSup (s:=S) ⟨_,ub⟩ gv
  rw [objective h a,inv] at bot
  have hb := (mul_le_mul_of_nonneg_left hf' cap.le).trans bot
  rw [scaled hm h a,← div_eq_mul_inv] at hb
  exact sub_le_comm.mpr hb
end P06MomentGap.Scaling

end


open P06MomentGap

theorem solution : ∀ m : ℕ, 0 < m → P06MomentGap.Quadratic m := by
  intro m hm
  exact Scaling.transfer hm (deficit hm) (Bands.attained m hm)
