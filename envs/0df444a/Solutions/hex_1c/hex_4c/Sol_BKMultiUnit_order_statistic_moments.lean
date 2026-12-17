-- Prove2me | solution 1 for BKMultiUnit.order_statistic_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:34:30.0796+00:00
-- url     : https://prove2.me/submissions/e90b9019-c704-441e-a49f-054e0756a51b

import Definitions.hex_18.hex_68.Def_BKMultiUnit_orderStatLaw
open BKMultiUnit MeasureTheory Set ProbabilityTheory
open scoped Nat ENNReal
private lemma ipow (i j : ℕ) :
    (∫ x : ℝ in Icc 0 1, x^i * (1-x)^j) = (i.factorial : ℝ) * (j.factorial : ℝ) / ((i+j+1)! : ℝ) := by
  have h := beta_eq_betaIntegralReal (i+1) (j+1) (by positivity) (by positivity)
  rw [beta,Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial,
    show (i:ℝ)+1+(j+1) = (↑(i+j+1):ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at h
  rw [h,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  push_cast
  simp only [add_sub_cancel_right,Complex.cpow_natCast]
  rw [← RCLike.re_to_complex,← integral_re]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    norm_cast
  · exact ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ)^i * (1-x)^j))).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self

private lemma moments (i j : ℕ) :
    let m := i+1
    let N := i+j+1
    let c : ℝ := N * ((N-1).choose (m-1) : ℝ)
    (∫ x : ℝ in Icc 0 1, c * (x^i*(1-x)^j)) = 1 ∧
    (∫ x : ℝ in Icc 0 1, c * (x^(i+1)*(1-x)^j)) = (m : ℝ)/(N+1) := by
  dsimp only
  rw [integral_const_mul,integral_const_mul,ipow,ipow]
  simp only [Nat.add_sub_cancel]
  have hh : ((i+j).choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = ((i+j)! : ℝ) := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j) : (i+j).choose i * i.factorial * j.factorial = (i+j).factorial)
  have he : i+1+j+1 = (i+j+1)+1 := by omega
  rw [he]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  constructor <;> field_simp <;> linear_combination (norm := ring_nf) hh


private lemma second (i j : ℕ) :
    let m := i+1
    let N := i+j+1
    let c : ℝ := N * ((N-1).choose (m-1):ℝ)
    (∫ x : ℝ in Icc 0 1, c * (x^(i+2)*(1-x)^j)) = ((m:ℝ)*((m:ℝ)+1))/(((N:ℝ)+1)*((N:ℝ)+2)) := by
  dsimp only
  rw [integral_const_mul,ipow]
  simp only [Nat.add_sub_cancel]
  have hh : ((i+j).choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = ((i+j)! : ℝ) := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j) : (i+j).choose i * i.factorial * j.factorial = (i+j).factorial)
  rw [show i+2+j+1 = (i+j+1)+1+1 by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  linear_combination (norm := ring_nf) ((i:ℝ)+j+3)*hh

theorem solution {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) :
    let u : ℝ := m / ((N : ℝ) + 1)
    (∫ q : ℝ, q ∂orderStatLaw m N) = u ∧
    (∫ q : ℝ, (q-u)^2 ∂orderStatLaw m N) = u*(1-u)/((N:ℝ)+2) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let j := N-(i+1)
  have heN : N = i+j+1 := by dsimp [j]; omega
  let C : ℝ := (N:ℝ)*((N-1).choose i:ℝ)
  let d (x : ℝ) := C*(x^i*(1-x)^j)
  let u := ((i+1:ℕ):ℝ)/((N:ℝ)+1)
  let v := ((i+1:ℕ):ℝ)*(((i+1:ℕ):ℝ)+1)/(((N:ℝ)+1)*((N:ℝ)+2))
  have hd (x : ℝ) : orderStatDensity (i+1) N x = d x := by simp [orderStatDensity,d,C,j]; ring
  have hnn {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ d x := by
    have := hx.1; have := sub_nonneg.mpr hx.2; dsimp [d,C]; positivity
  have hconv (f : ℝ → ℝ) : (∫ x, f x ∂orderStatLaw (i+1) N) = ∫ x in Icc 0 1, d x*f x := by
    rw [orderStatLaw,if_pos hN,integral_withDensity_eq_integral_toReal_smul]
    · apply setIntegral_congr_fun measurableSet_Icc
      intro x hx; simp [hd x,ENNReal.toReal_ofReal (hnn hx)]
    · dsimp [orderStatDensity]; fun_prop
    · exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  let M (k : ℕ) (x : ℝ) := C*(x^(i+k)*(1-x)^j)
  have hm0 : (∫ x in Icc 0 1, d x) = 1 := by
    convert (moments i j).1 using 1; dsimp only [d,C]; rw [← heN]; rfl
  have hm1 : (∫ x in Icc 0 1, M 1 x) = u := by
    convert (moments i j).2 using 1 <;> dsimp only [M,C,u] <;> rw [← heN] <;> rfl
  have hm2 : (∫ x in Icc 0 1, M 2 x) = v := by
    convert second i j using 1 <;> dsimp only [M,C,v] <;> rw [← heN] <;> rfl
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Icc (0:ℝ) 1) volume := hf.continuousOn.integrableOn_compact isCompact_Icc
  change _ = u ∧ _ = u*(1-u)/((N:ℝ)+2)
  constructor
  · rw [hconv,← hm1]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _; dsimp [d,M]; ring
  · rw [hconv]
    have he (x : ℝ) : d x * (x-u)^2 = M 2 x - (2*u)*M 1 x + u^2*d x := by dsimp [d,M]; ring
    change (∫ x in Icc 0 1, d x*(x-u)^2) = _
    simp_rw [he]
    rw [integral_add (hi _ (by dsimp [M]; fun_prop)) (hi _ (by dsimp [d]; fun_prop)),
      integral_sub (hi _ (by dsimp [M]; fun_prop)) (hi _ (by dsimp [M]; fun_prop)),
      integral_const_mul (2*u),integral_const_mul (u^2),hm0,hm1,hm2]
    dsimp [u,v]; field_simp; ring
