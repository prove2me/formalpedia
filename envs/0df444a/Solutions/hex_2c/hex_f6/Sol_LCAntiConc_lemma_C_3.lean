-- Prove2me | solution 1 for LCAntiConc.lemma_C_3
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T08:02:37.430559+00:00
-- url     : https://prove2.me/submissions/efaace49-c2b1-42f4-976a-7d38feb9796f

import Mathlib

section -- Interior


namespace LCAntiConc.Envelope

noncomputable def term (k : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  (12*u)^(2*j) / ((2*j/k).factorial : ℝ)

noncomputable def finiteSum (k D : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (D+1), term k u j

theorem term_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : 0 ≤ term k u j := by
  unfold term
  positivity

theorem term_le_finiteSum (k D : ℕ) {u : ℝ} (hu : 0 ≤ u) {j : ℕ} (hj : j ≤ D) :
    term k u j ≤ finiteSum k D u := by
  unfold finiteSum
  exact Finset.single_le_sum (f := term k u) (fun i _ => term_nonneg k hu i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem terms_zero_one_le (k D : ℕ) (hD : 0 < D) {u : ℝ} (hu : 0 ≤ u) :
    1 + term k u 1 ≤ finiteSum k D u := by
  classical
  have sub : ({0,1} : Finset ℕ) ⊆ Finset.range (D+1) := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range] at hj ⊢
    omega
  have z : term k u 0=1 := by simp [term]
  calc
    _ = ∑ j ∈ ({0,1} : Finset ℕ), term k u j := by simp [z]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => term_nonneg k hu j)

private theorem exp_two_le_nine : Real.exp 2 ≤ 9 := by
  rw [show (2:ℝ)=(1:ℝ)+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_pos 1,Real.exp_one_lt_three]

private theorem exp_small {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (2*x) ≤ 1 + 8*x := by
  have conv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (2:ℝ))
    (show 0 ≤ 1-x by linarith) hx (show 1-x+x=1 by ring)
  calc
    _ ≤ (1-x)+x*Real.exp 2 := by
      simpa only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,mul_comm x (2:ℝ)] using conv
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left exp_two_le_nine hx]

private theorem medium_one {u : ℝ} {j : ℕ} (_ux : 0 ≤ u) (huj : u ≤ (j : ℝ))
    (hj : (j : ℝ) ≤ 2*u) : Real.exp (2*u) ≤ term 1 u j := by
  have hbase : Real.exp 1 * (2*(j : ℝ)) ≤ 12*u := by
    calc
      _ ≤ 3 * (2*(j : ℝ)) := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
      _ ≤ _ := by linarith
  have hp := pow_le_pow_left₀ (show 0 ≤ Real.exp 1 * (2*(j : ℝ)) by positivity) hbase (2*j)
  rw [mul_pow] at hp
  have fact : ((2*j).factorial : ℝ) ≤ (2*(j : ℝ))^(2*j) := by
    exact_mod_cast Nat.factorial_le_pow (2*j)
  have expbound : Real.exp (2*u) ≤ Real.exp 1^(2*j) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  apply expbound.trans
  rw [term,Nat.div_one]
  apply (le_div_iff₀ (by positivity)).2
  exact (mul_le_mul_of_nonneg_left fact (by positivity)).trans hp

private theorem medium_two {u : ℝ} {j : ℕ} (huj : u^2 ≤ (j : ℝ))
    (hj : (j : ℝ) ≤ 2*u^2) : Real.exp (2*u^2) ≤ term 2 u j := by
  have ex : Real.exp 1 ^ 2 ≤ 9 := by simpa only [pow_two,← Real.exp_add,one_add_one_eq_two] using exp_two_le_nine
  have hbase : Real.exp 1 ^ 2 * (j : ℝ) ≤ (12*u)^2 := by
    calc
      _ ≤ 9 * (j : ℝ) := mul_le_mul_of_nonneg_right ex (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg u]
  have hp := pow_le_pow_left₀ (show 0 ≤ Real.exp 1 ^ 2 * (j : ℝ) by positivity) hbase j
  simp only [mul_pow,← pow_mul] at hp
  have fact : (j.factorial : ℝ) ≤ (j : ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
  have expbound : Real.exp (2*u^2) ≤ Real.exp 1^(2*j) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  apply expbound.trans
  have cancel : 2*j/2=j := by omega
  rw [term,cancel]
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left fact (by positivity)).trans hp

/-- The finite envelope dominates the exponential on the source's inner band. -/
theorem exp_lt_envelope_on_band (k D : ℕ) (hk : k=1 ∨ k=2) (hD : 0 < D)
    {u : ℝ} (hu : 0 ≤ u) (band : u^k ≤ (D : ℝ)) :
    Real.exp (2*u^k) < 2 * finiteSum k D u := by
  by_cases close : u^k ≤ 1
  · apply (exp_small (pow_nonneg hu _) close).trans_lt
    have low := terms_zero_one_le k D hD hu
    rcases hk with rfl | rfl
    · have h1 : term 1 u 1 = 72*u^2 := by norm_num [term]; ring
      rw [h1] at low
      simp only [pow_one]
      nlinarith [sq_nonneg (8*u-1),sq_nonneg u]
    · have h1 : term 2 u 1 = 144*u^2 := by norm_num [term]; ring
      rw [h1] at low
      nlinarith [sq_nonneg u]
  · let j := ⌈u^k⌉₊
    have jD : j ≤ D := Nat.ceil_le.mpr band
    have xj : u^k ≤ (j : ℝ) := Nat.le_ceil _
    have ju : (j : ℝ) ≤ 2*u^k := by
      have ceil_lt := Nat.ceil_lt_add_one (pow_nonneg hu k)
      change (j : ℝ) < u^k+1 at ceil_lt
      linarith
    have mt : Real.exp (2*u^k) ≤ term k u j := by
      rcases hk with rfl | rfl
      · simpa only [pow_one] using medium_one hu (by simpa using xj) (by simpa using ju)
      · exact medium_two xj ju
    have ht := mt.trans (term_le_finiteSum k D hu jD)
    have pos := Real.exp_pos (2*u^k)
    linarith

end LCAntiConc.Envelope

end

section -- OutsideArithmetic


namespace LCAntiConc.Envelope

noncomputable def radius (k D : ℕ) : ℝ :=
  if k=1 then (D : ℝ) else Real.sqrt (D : ℝ)

theorem radius_pos (k D : ℕ) (hD : 0 < D) : 0 < radius k D := by
  unfold radius
  split
  · exact_mod_cast hD
  · exact Real.sqrt_pos.2 (by exact_mod_cast hD)

theorem radius_pow (k D : ℕ) (hk : k=1 ∨ k=2) : radius k D ^ k = (D : ℝ) := by
  rcases hk with rfl | rfl
  · simp [radius]
  · simpa only [radius,if_neg (by decide : (2:ℕ) ≠ 1)]
      using Real.sq_sqrt (show (0:ℝ) ≤ (D:ℝ) by positivity)

theorem square_growth_le_endpoint (k D : ℕ) (hk : k=1 ∨ k=2) (hD : 0 < D)
    {u : ℝ} (hu : 0 ≤ u) :
    (Real.exp (D : ℝ) * (2*u/radius k D)^D)^2 ≤ term k u D := by
  have pos := radius_pos k D hD
  have dpos : (0:ℝ)<(D:ℝ) := by exact_mod_cast hD
  have mulb : Real.exp 1 * (2*u/radius k D) ≤ 6*u/radius k D := by
    calc
      _ ≤ 3 * (2*u/radius k D) :=
        mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
      _ = _ := by ring
  have e : Real.exp (D:ℝ) = Real.exp 1 ^ D := by simpa using Real.exp_nat_mul 1 D
  have base : Real.exp (D : ℝ) * (2*u/radius k D)^D ≤ (6*u/radius k D)^D := by
    rw [e,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) mulb D
  have sq := pow_le_pow_left₀ (show 0 ≤ Real.exp (D : ℝ) * (2*u/radius k D)^D by positivity) base 2
  rw [← pow_mul,Nat.mul_comm D 2] at sq
  apply sq.trans
  rcases hk with rfl | rfl
  · simp only [radius,if_pos rfl,term,Nat.div_one]
    have factorial : ((2*D).factorial : ℝ) ≤ (2*(D:ℝ))^(2*D) := by exact_mod_cast Nat.factorial_le_pow (2*D)
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ (6*u/(D : ℝ))^(2*D) * (2*(D:ℝ))^(2*D) :=
        mul_le_mul_of_nonneg_left factorial (by positivity)
      _ = (12*u)^(2*D) := by
        rw [←mul_pow]
        congr 1
        field_simp [dpos.ne']
        <;> ring
  · have cancel : 2*D/2=D := by omega
    simp only [radius,if_neg (by decide : (2:ℕ) ≠ 1),term,cancel]
    have factorial : (D.factorial : ℝ) ≤ (D:ℝ)^D := by exact_mod_cast Nat.factorial_le_pow D
    have root_sq : (Real.sqrt (D : ℝ))^2 = (D:ℝ) := Real.sq_sqrt (by positivity)
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ (6*u/Real.sqrt (D:ℝ))^(2*D) * (D:ℝ)^D :=
        mul_le_mul_of_nonneg_left factorial (by positivity)
      _ = ((6*u)^2)^D := by
        rw [pow_mul,←mul_pow]
        congr 1
        rw [div_pow,root_sq,div_mul_cancel₀ _ dpos.ne']
      _ ≤ (12*u)^(2*D) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg u]) D

end LCAntiConc.Envelope

end

section -- IntervalGrowth


namespace LCAntiConc.Envelope

open Polynomial

private theorem chebyshev_eval_le_pow (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (Chebyshev.T ℝ (n : ℤ)).eval x ≤ (2 * x) ^ n := by
  let value (k : ℕ) : ℝ := (Chebyshev.T ℝ (k : ℤ)).eval x
  have hzero : value 0 = 1 := by simp [value]
  have hone : value 1 = x := by simp [value]
  have hrec (k : ℕ) : value (k + 2) = 2 * x * value (k + 1) - value k := by
    simp only [value, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Chebyshev.T_add_two,
      eval_sub, eval_mul, eval_ofNat, eval_X]
  have haux (k : ℕ) :
      0 ≤ value k ∧ value k ≤ value (k + 1) ∧
      value k ≤ (2 * x) ^ k ∧ value (k + 1) ≤ (2 * x) ^ (k + 1) := by
    induction k with
    | zero =>
      simp only [hzero, hone, zero_add, pow_zero, pow_one]
      exact ⟨zero_le_one, hx, le_rfl, by linarith⟩
    | succ k ih =>
      obtain ⟨hnonneg, hmono, -, hub⟩ := ih
      have hnext : 0 ≤ value (k + 1) := hnonneg.trans hmono
      have hstep : value (k + 1) ≤ value (k + 2) := by
        rw [hrec]
        have hmul := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 2 * x by linarith) hnext
        linarith
      refine ⟨hnext, hstep, hub, ?_⟩
      change value (k + 2) ≤ (2 * x) ^ (k + 2)
      rw [hrec, show k + 2 = k + 1 + 1 by omega, pow_succ, mul_comm ((2 * x) ^ (k + 1))]
      exact (sub_le_self _ hnonneg).trans (mul_le_mul_of_nonneg_left hub (by linarith))
  exact (haux n).2.2.1

private theorem abs_eval_outside_cheb_pos (P : Polynomial ℝ) (D : ℕ)
    (hP : P.natDegree ≤ D) {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hband : ∀ x : ℝ, |x| ≤ R → |P.eval x| ≤ B) {t : ℝ} (ht : R ≤ |t|) :
    |P.eval t| ≤ B * (2 * |t| / R) ^ D := by
  let c : ℝ := if 0 ≤ t then R else -R
  let u : ℝ := |t| / R
  have hc : |c| = R := by
    by_cases ht0 : 0 ≤ t <;> simp [c, ht0, abs_of_pos hR]
  have hpoint : c * u = t := by
    by_cases ht0 : 0 ≤ t
    · simp only [c, u, ht0, if_true, abs_of_nonneg ht0]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
    · simp only [c, u, ht0, if_false, abs_of_neg (lt_of_not_ge ht0), neg_mul]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne', neg_neg]
  have hu : 1 ≤ u := (le_div_iff₀ hR).mpr (by simpa using ht)
  let Q : Polynomial ℝ := C B⁻¹ * P.comp (C c * X)
  have heval (y : ℝ) : Q.eval y = B⁻¹ * P.eval (c * y) := by
    simp [Q, eval_comp]
  have hQdeg : Q.degree ≤ D := degree_le_of_natDegree_le <| calc
    Q.natDegree ≤ (P.comp (C c * X)).natDegree := natDegree_C_mul_le _ _
    _ ≤ P.natDegree * (C c * X).natDegree := natDegree_comp_le
    _ ≤ P.natDegree * 1 :=
      Nat.mul_le_mul_left _ (by simpa only [natDegree_X] using natDegree_C_mul_le c X)
    _ ≤ D := by simpa using hP
  have hQ (y : ℝ) (hy : y ∈ Set.Icc (-1) 1) : |Q.eval y| ≤ 1 := by
    rw [heval, abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le)]
    have harg : |c * y| ≤ R := by
      rw [abs_mul, hc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mpr hy) hR.le
    calc
      B⁻¹ * |P.eval (c * y)| ≤ B⁻¹ * B :=
        mul_le_mul_of_nonneg_left (hband _ harg) (inv_nonneg.mpr hB.le)
      _ = 1 := inv_mul_cancel₀ hB.ne'
  have hupper : Q.eval u ≤ (Chebyshev.T ℝ (D : ℤ)).eval u := by
    simpa using Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (k := 0) hu hQdeg hQ
  have hlower : -(Q.eval u) ≤ (Chebyshev.T ℝ (D : ℤ)).eval u := by
    have hdeg : (-Q).degree ≤ D := by simpa using hQdeg
    have hbound (y : ℝ) (hy : y ∈ Set.Icc (-1) 1) : |(-Q).eval y| ≤ 1 := by
      simpa using hQ y hy
    simpa using Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (k := 0) hu hdeg hbound
  have hbound : |Q.eval u| ≤ (2 * u) ^ D :=
    (abs_le.mpr ⟨neg_le.mp hlower, hupper⟩).trans (chebyshev_eval_le_pow D hu)
  rw [heval, hpoint, abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le)] at hbound
  have hscaled := mul_le_mul_of_nonneg_left hbound hB.le
  rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul] at hscaled
  simpa only [u, mul_div_assoc] using hscaled

/-- Chebyshev growth outside a symmetric interval on which the polynomial is bounded. -/
theorem abs_eval_outside_cheb (P : Polynomial ℝ) (D : ℕ) (_hD : 0 < D)
    (hP : P.natDegree ≤ D) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hband : ∀ x : ℝ, |x| ≤ R → |P.eval x| ≤ B) {t : ℝ} (ht : R ≤ |t|) :
    |P.eval t| ≤ B * (2 * |t| / R) ^ D := by
  let K : ℝ := (2 * |t| / R) ^ D
  have hK : 0 < K := by
    have habs : 0 < |t| := hR.trans_le ht
    dsimp [K]
    positivity
  change |P.eval t| ≤ B * K
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hδ : 0 < ε / K := div_pos hε hK
  calc
    |P.eval t| ≤ (B + ε / K) * K :=
      abs_eval_outside_cheb_pos P D hP hR (add_pos_of_nonneg_of_pos hB hδ)
        (fun x hx => (hband x hx).trans (le_add_of_nonneg_right hδ.le)) ht
    _ = B * K + ε := by rw [add_mul, div_mul_cancel₀ _ hK.ne']

theorem abs_eval_outside_bound (P : Polynomial ℝ) (D : ℕ) (hD : 0 < D)
    (hP : P.natDegree ≤ D) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hband : ∀ x : ℝ, |x| ≤ R → |P.eval x| ≤ B) {t : ℝ} (ht : R ≤ |t|) :
    |P.eval t| ≤ B * (2 * (D : ℝ) * |t| / R) ^ D / (D.factorial : ℝ) := by
  refine (abs_eval_outside_cheb P D hD hP hR hB hband ht).trans ?_
  have hfac : (D.factorial : ℝ) ≤ (D : ℝ) ^ D := by
    exact_mod_cast Nat.factorial_le_pow D
  have hfacpos : 0 < (D.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos D)
  rw [le_div_iff₀ hfacpos,
    show 2 * (D : ℝ) * |t| / R = (2 * |t| / R) * D by ring, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hfac (by positivity)

end LCAntiConc.Envelope

end

section -- PositiveSOS


namespace LCAntiConc.Envelope

open Polynomial

private theorem sq_linear_dvd_of_eval_nonneg {P : Polynomial ℝ} {x : ℝ}
    (hn : ∀ y : ℝ, 0 ≤ P.eval y) (hx : P.eval x = 0) :
    (X - C x) ^ 2 ∣ P := by
  have hmin : IsLocalMin (fun y : ℝ => P.eval y) x :=
    Filter.Eventually.of_forall (fun y => by simpa [hx] using hn y)
  have hderiv := hmin.hasDerivAt_eq_zero (P.hasDerivAt x)
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 (show P.IsRoot x from hx)
  rw [hQ, derivative_mul] at hderiv
  have hxQ : Q.IsRoot x := by
    change Q.eval x = 0
    simpa [derivative_sub] using hderiv
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 hxQ
  exact ⟨R, by rw [hQ, hR, pow_two, mul_assoc]⟩

private theorem exists_sos_factor_of_eval_nonneg {P : Polynomial ℝ}
    (hp : 0 < P.natDegree) (hn : ∀ y : ℝ, 0 ≤ P.eval y) :
    ∃ (F : Polynomial ℝ) (x : ℝ), F ∣ P ∧ IsSumSq F ∧ F.natDegree = 2 ∧
      ∀ y : ℝ, y ≠ x → 0 < F.eval y := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ P
    (natDegree_pos_iff_degree_pos.mp hp).ne'
  let F : Polynomial ℝ := (X - C z.re) ^ 2 + C z.im ^ 2
  refine ⟨F, z.re, ?_, ?_, ?_, ?_⟩
  · by_cases him : z.im = 0
    · have hre : (z.re : ℂ) = z := by
        apply Complex.ext <;> simp [him]
      have hz' : aeval (algebraMap ℝ ℂ z.re) P = 0 := by
        change aeval (z.re : ℂ) P = 0
        rwa [hre]
      rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hz'
      have hroot : P.eval z.re = 0 :=
        (algebraMap ℝ ℂ).injective (by simpa only [map_zero] using hz')
      simpa [F, him] using sq_linear_dvd_of_eval_nonneg hn hroot
    · have hquad : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) = F := by
        simp only [F, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          map_add, map_mul, map_ofNat]
        ring
      rw [← hquad]
      exact P.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
  · simpa only [F, pow_two] using
      (IsSumSq.mul_self (X - C z.re)).add (IsSumSq.mul_self (C z.im))
  · change ((X - C z.re) ^ 2 + C z.im ^ 2).natDegree = 2
    rw [← map_pow, natDegree_add_C, natDegree_pow, natDegree_X_sub_C, mul_one]
  · intro y hy
    simp only [F, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) (sq_nonneg _)

/-- A univariate real polynomial which is nonnegative everywhere is a sum of squares. -/
theorem isSumSq_of_eval_nonneg {P : Polynomial ℝ} (hn : ∀ x : ℝ, 0 ≤ P.eval x) :
    IsSumSq P := by
  suffices hall : ∀ n : ℕ, ∀ p : Polynomial ℝ, p.natDegree = n →
    (∀ y : ℝ, 0 ≤ p.eval y) → IsSumSq p from hall P.natDegree P rfl hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp hn
    by_cases hdeg : p.natDegree = 0
    · have hpC := eq_C_of_natDegree_eq_zero hdeg
      have hc : 0 ≤ p.coeff 0 := by simpa only [← coeff_zero_eq_eval_zero] using hn 0
      rw [hpC, ← Real.mul_self_sqrt hc, map_mul]
      exact IsSumSq.mul_self _
    · have hp0 : p ≠ 0 := by
        intro hzero
        exact hdeg (by simp [hzero])
      obtain ⟨F, x, ⟨Q, hQ⟩, hFSOS, hFdeg, hFpos⟩ :=
        exists_sos_factor_of_eval_nonneg (Nat.pos_of_ne_zero hdeg) hn
      have hF0 : F ≠ 0 := by
        intro hzero
        simp [hzero] at hFdeg
      have hQ0 : Q ≠ 0 := by
        intro hzero
        exact hp0 (by simp [hQ, hzero])
      have hlt : Q.natDegree < n := by
        rw [← hp, hQ, natDegree_mul hF0 hQ0, hFdeg]
        omega
      have hQnonneg : ∀ y : ℝ, 0 ≤ Q.eval y := by
        have hclosed : IsClosed (Q.eval ⁻¹' Set.Ici (0 : ℝ)) :=
          isClosed_Ici.preimage Q.continuous
        have hsubset : ({x}ᶜ : Set ℝ) ⊆ Q.eval ⁻¹' Set.Ici (0 : ℝ) := by
          intro y hy
          have hy' : y ≠ x := by simpa using hy
          have hyP := hn y
          rw [hQ, eval_mul] at hyP
          exact nonneg_of_mul_nonneg_right hyP (hFpos y hy')
        have hclosure := hclosed.closure_subset_iff.mpr hsubset
        rw [closure_compl_singleton] at hclosure
        exact fun y => hclosure (Set.mem_univ y)
      rw [hQ]
      exact hFSOS.mul (ih Q.natDegree hlt Q rfl hQnonneg)

theorem isSumSq_of_eval_pos {P : Polynomial ℝ} (h : ∀ x : ℝ, 0 < P.eval x) :
    IsSumSq P :=
  isSumSq_of_eval_nonneg (fun x => (h x).le)

end LCAntiConc.Envelope

end

section -- EnvelopeProof


open Polynomial
namespace LCAntiConc.Envelope

noncomputable def polynomialEnvelope (k : ℕ) (c : ℝ) (D : ℕ) (A : ℝ) : Polynomial ℝ :=
  C (2*A^2) * ∑ j ∈ Finset.range (D+1),
    C ((12*c)^(2*j)/((2*j/k).factorial:ℝ)) * X^(2*j)

theorem eval_polyEnvelope (k D : ℕ) (c A t : ℝ) :
    (polynomialEnvelope k c D A).eval t = 2*A^2*finiteSum k D |c*t| := by
  unfold polynomialEnvelope finiteSum
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold term
  rw [div_mul_eq_mul_div, ← mul_pow]
  have e : (12*c*t)^2 = (12*|c*t|)^2 := by
    calc
      (12*c*t)^2 = 12^2*(c*t)^2 := by ring
      _ = (12*|c*t|)^2 := by rw [mul_pow (12:ℝ) |c*t|, sq_abs]
  rw [pow_mul, pow_mul, e]

theorem polynomial_envelope_pointwise (k : ℕ) (hk : k = 1 ∨ k = 2)
    (c : ℝ) (hc : 0 < c) (D : ℕ) (A : ℝ) (P : Polynomial ℝ) (hP : P.natDegree ≤ D)
    (henv : ∀ t : ℝ, |P.eval t| ≤ A * Real.exp (|c * t| ^ k)) (t : ℝ) :
    (P.eval t)^2 ≤ (polynomialEnvelope k c D A).eval t := by
  have hA : 0 ≤ A := by
    by_contra! hn
    exact (not_lt_of_ge ((abs_nonneg (P.eval 0)).trans (henv 0)))
      (mul_neg_of_neg_of_pos hn (Real.exp_pos _))
  rw [eval_polyEnvelope]
  let u : ℝ := |c*t|
  change _ ≤ 2*A^2*finiteSum k D u
  have hu : 0 ≤ u := abs_nonneg _
  by_cases d0 : D = 0
  · subst D
    have eq := Polynomial.eq_C_of_natDegree_le_zero hP
    have e : P.eval t = P.eval 0 := by rw [eq]; simp
    have kp : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
    have a0 : |P.eval t| ≤ A := by
      rw [e]
      simpa [zero_pow kp] using henv 0
    have p2 := pow_le_pow_left₀ (abs_nonneg _) a0 2
    rw [sq_abs] at p2
    have z : finiteSum k 0 u = 1 := by simp [finiteSum, term]
    rw [z, mul_one]
    nlinarith [sq_nonneg A]
  · have dpos : 0 < D := Nat.pos_of_ne_zero d0
    by_cases band : u^k ≤ (D:ℝ)
    · calc
        _ = |P.eval t|^2 := (sq_abs _).symm
        _ ≤ (A*Real.exp (u^k))^2 := pow_le_pow_left₀ (abs_nonneg _) (henv t) 2
        _ = A^2*Real.exp (2*u^k) := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        _ ≤ A^2*(2*finiteSum k D u) :=
          mul_le_mul_of_nonneg_left (exp_lt_envelope_on_band k D hk dpos hu band).le (sq_nonneg _)
        _ = _ := by ring
    · let R := radius k D / c
      have radPos := radius_pos k D dpos
      have R0 : 0 < R := div_pos radPos hc
      have B0 : 0 ≤ A*Real.exp (D:ℝ) := mul_nonneg hA (Real.exp_nonneg _)
      have ru : radius k D ≤ u := by
        by_contra! g
        have comp := pow_le_pow_left₀ hu g.le k
        rw [radius_pow k D hk] at comp
        exact band comp
      have ueq : u = c*|t| := by rw [show u=|c*t| from rfl, abs_mul, abs_of_pos hc]
      have out : R ≤ |t| := (div_le_iff₀ hc).2 (by simpa only [ueq, mul_comm c |t|] using ru)
      have bands (v : ℝ) (hv : |v| ≤ R) : |P.eval v| ≤ A*Real.exp (D:ℝ) := by
        have sc : |c*v| ≤ radius k D := by
          rw [abs_mul, abs_of_pos hc, mul_comm c |v|]
          exact (le_div_iff₀ hc).1 hv
        have vpow := pow_le_pow_left₀ (abs_nonneg _) sc k
        rw [radius_pow k D hk] at vpow
        exact (henv v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr vpow) hA)
      have grow := abs_eval_outside_cheb P D dpos hP R0 B0 bands out
      have scale : 2*|t|/R = 2*u/radius k D := by
        dsimp [R]
        rw [ueq]
        field_simp [hc.ne', radPos.ne']
      rw [scale] at grow
      have fsum : 0 ≤ finiteSum k D u :=
        (term_nonneg k hu D).trans (term_le_finiteSum k D hu le_rfl)
      calc
        _ = |P.eval t|^2 := (sq_abs _).symm
        _ ≤ ((A*Real.exp (D:ℝ))*(2*u/radius k D)^D)^2 :=
          pow_le_pow_left₀ (abs_nonneg _) grow 2
        _ = A^2*(Real.exp (D:ℝ)*(2*u/radius k D)^D)^2 := by ring
        _ ≤ A^2*term k u D :=
          mul_le_mul_of_nonneg_left (square_growth_le_endpoint k D hk dpos hu) (sq_nonneg _)
        _ ≤ A^2*finiteSum k D u :=
          mul_le_mul_of_nonneg_left (term_le_finiteSum k D hu le_rfl) (sq_nonneg _)
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg A) fsum]

theorem finite_polynomial_envelope_checked (k : ℕ) (hk : k = 1 ∨ k = 2)
    (c : ℝ) (hc : 0 < c) (D : ℕ) (A : ℝ) (P : Polynomial ℝ) (hP : P.natDegree ≤ D)
    (henv : ∀ t : ℝ, |P.eval t| ≤ A * Real.exp (|c * t| ^ k)) :
    (∀ t : ℝ, (P.eval t)^2 ≤ (polynomialEnvelope k c D A).eval t) ∧
      IsSumSq (polynomialEnvelope k c D A - P^2) := by
  have h := polynomial_envelope_pointwise k hk c hc D A P hP henv
  refine ⟨h, isSumSq_of_eval_nonneg ?_⟩
  intro t
  rw [Polynomial.eval_sub, Polynomial.eval_pow]
  exact sub_nonneg.mpr (h t)

end LCAntiConc.Envelope

end

open Polynomial

theorem solution (k : ℕ) (hk : k = 1 ∨ k = 2) (c : ℝ) (hc : 0 < c) (D : ℕ) (A : ℝ)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ D)
    (henv : ∀ t : ℝ, |P.eval t| ≤ A * Real.exp (|c * t| ^ k)) :
    (∀ t : ℝ, (P.eval t) ^ 2 ≤
        (C (2 * A ^ 2) * ∑ j ∈ Finset.range (D + 1),
          C ((12 * c) ^ (2 * j) / ((2 * j / k).factorial : ℝ)) * X ^ (2 * j)).eval t) ∧
      IsSumSq (C (2 * A ^ 2) * ∑ j ∈ Finset.range (D + 1),
          C ((12 * c) ^ (2 * j) / ((2 * j / k).factorial : ℝ)) * X ^ (2 * j) - P ^ 2) := @LCAntiConc.Envelope.finite_polynomial_envelope_checked k hk c hc D A P hP henv
