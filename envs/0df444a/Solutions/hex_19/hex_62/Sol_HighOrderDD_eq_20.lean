-- Prove2me | solution 1 for HighOrderDD.eq_20
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-12T15:32:02.851939+00:00
-- url     : https://prove2.me/submissions/2640acc7-31bd-4746-9c84-42a024255f82

import Mathlib
import Definitions.hex_e7.hex_98.Def_HighOrderDD_Magnus
set_option autoImplicit false
open MeasureTheory NormedSpace Nat HighOrderDD
namespace MagnusEstimate
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
abbrev EndA (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] := A →L[ℝ] A
def L (a : A) : EndA A := ContinuousLinearMap.mul ℝ A a
def R (a : A) : EndA A := (ContinuousLinearMap.mul ℝ A).flip a
lemma leftExp (a x : A) : exp (L a) x = exp a * x := by
  have e (n : ℕ) : (L a ^ n) x = a^n * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [_root_.pow_succ',mul_apply_eq_comp,ih,_root_.pow_succ',mul_assoc]
      rfl
  have h := (ContinuousLinearMap.apply ℝ A x).hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) (L a))
  apply h.unique
  simpa only [map_smul,ContinuousLinearMap.apply_apply,e, smul_mul_assoc] using
    (exp_series_hasSum_exp' (𝕂 := ℝ) a).mul_right x

lemma rightExp (a x : A) : exp (R a) x = x * exp a := by
  have e (n : ℕ) : (R a ^ n) x = x * a^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [_root_.pow_succ',mul_apply_eq_comp,ih,_root_.pow_succ,← mul_assoc]
      rfl
  have h := (ContinuousLinearMap.apply ℝ A x).hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) (R a))
  apply h.unique
  simpa only [map_smul,ContinuousLinearMap.apply_apply,e, mul_smul_comm] using
    (exp_series_hasSum_exp' (𝕂 := ℝ) a).mul_left x

def D (a : A) := L a + R (-a)
lemma picture (a x : A) (t : ℝ) :
    exp (t • D a) x = exp (t • a) * x * exp (-(t • a)) := by
  have e : t • D a = L (t • a) + R (-(t • a)) := by
    ext y
    change t • (a*y + y*(-a)) = (t • a)*y + y*(-(t • a))
    rw [smul_add,smul_mul_assoc,mul_neg,mul_neg,mul_smul_comm,smul_neg]
  have hc : Commute (L (t • a)) (R (-(t • a))) := by
    show _ * _ = _ * _
    ext y
    exact (mul_assoc _ y _).symm
  let _ : NormedAlgebra ℚ (EndA A) := NormedAlgebra.restrictScalars ℚ ℝ (EndA A)
  rw [e,exp_add_of_commute hc,mul_apply_eq_comp,leftExp,rightExp,mul_assoc]

lemma tailBound (B : EndA A) (b c : ℝ) (hb : ‖B‖ ≤ b) (hc : b ≤ c) (K : ℕ) (x : A) :
    ‖exp B x - ∑ i ∈ Finset.range K, ((i.factorial : ℝ)⁻¹) • (B^i) x‖ ≤
    Real.exp c * (b^K / K.factorial * ‖x‖) := by
  have b0 := (norm_nonneg B).trans hb
  have c0 := b0.trans hc
  have hi (n : ℕ) : ‖(B^n) x‖ ≤ b^n * ‖x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [_root_.pow_succ',mul_apply_eq_comp,_root_.pow_succ',mul_assoc]
      exact (B.le_opNorm _).trans (mul_le_mul hb ih (norm_nonneg _) b0)
  have h : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (B^n) x) (exp B x) := by
    simpa only [map_smul,ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ A x).hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have he : HasSum (fun n : ℕ => c^n / n.factorial) (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm] using exp_series_hasSum_exp' (𝕂 := ℝ) c
  apply ((hasSum_nat_add_iff' K).mpr h).norm_le_of_bounded (he.mul_right _)
  intro n
  have hfac : (n.factorial:ℝ) * K.factorial ≤ ((n+K).factorial:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n K)
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((n+K).factorial:ℝ)⁻¹ * (b^(n+K) * ‖x‖) :=
      mul_le_mul_of_nonneg_left (hi _) (by positivity)
    _ ≤ ((n.factorial:ℝ) * K.factorial)⁻¹ * ((c^n * b^K) * ‖x‖) := by
      rw [pow_add]
      gcongr
    _ = _ := by ring
end
end MagnusEstimate
open MagnusEstimate

theorem solution {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (H0 : A) (hH0 : ‖H0‖ ≤ 1) (J : ℝ) (Hhat : ℝ → A)
    (hmeas : AEStronglyMeasurable Hhat (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hbound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖Hhat τ‖ ≤ J) (K : ℕ)
    (hmom : ∀ m < K, ∫ τ in (0 : ℝ)..1, (τ ^ m) • Hhat τ = 0) (T : ℝ) (hT : 0 < T) :
    ‖magnusOne H0 Hhat T‖ ≤ 2 ^ K * Real.exp (2 * T) / (K + 1)! * J * T ^ (K + 1) := by
  let a := (Complex.I * T) • H0
  let B := D a
  have ha : ‖a‖ ≤ T := by
    simp [a,norm_smul,abs_of_pos hT]
    nlinarith
  have hb : ‖B‖ ≤ 2*T := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖a*x + x*(-a)‖ ≤ _
    refine (norm_add_le _ _).trans ((_root_.add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    rw [norm_neg]
    nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg x)]
  have hj : 0 ≤ J := (norm_nonneg _).trans (hbound 0 ⟨le_rfl,zero_le_one⟩)
  have hi : IntervalIntegrable Hhat volume 0 1 := by
    rw [intervalIntegrable_iff,Set.uIoc_of_le zero_le_one]
    apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
    apply IntegrableOn.of_bound measure_Icc_lt_top hmeas J
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact hbound u hu
  let F := fun u : ℝ => exp (u • B) (Hhat u)
  have rep (u : ℝ) : F u = interactionPic H0 Hhat T (u*T) := by
    unfold F B interactionPic
    rw [picture,mul_div_cancel_right₀ _ hT.ne']
    have e : u • a = (Complex.I * (↑(u*T) : ℂ)) • H0 := by
      unfold a
      rw [smul_comm, ← Complex.coe_smul, smul_smul, Complex.ofReal_mul]
      congr 1
      ring
    rw [e,neg_smul]
  have fi : IntervalIntegrable F volume 0 1 := by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    have h1 : Continuous (fun u : ℝ => exp (u • a)) := exp_continuous.comp (by fun_prop : Continuous (fun u : ℝ => u • a))
    have h2 : Continuous (fun u : ℝ => exp (-(u • a))) := exp_continuous.comp (by fun_prop : Continuous (fun u : ℝ => -(u • a)))
    simpa only [F,B,picture] using (hi.continuousOn_mul h1.continuousOn).mul_continuousOn h2.continuousOn
  let P := fun (i : ℕ) (u : ℝ) => ((i.factorial : ℝ)⁻¹) • (B^i) ((u^i) • Hhat u)
  have monoI (i : ℕ) : IntervalIntegrable (fun u => (u^i) • Hhat u) volume 0 1 :=
    hi.continuousOn_smul (by fun_prop)
  have pi (i : ℕ) (_ : i ∈ Finset.range K) : IntervalIntegrable (P i) volume 0 1 := by
    have z := intervalIntegrable_iff.mpr ((B^i).integrable_comp (intervalIntegrable_iff.mp (monoI i)))
    exact z.smul _
  have poly : IntervalIntegrable (fun u => ∑ i ∈ Finset.range K, P i u) volume 0 1 := by
    have e : (fun u => ∑ i ∈ Finset.range K, P i u) = ∑ i ∈ Finset.range K, P i := by
      funext u
      rw [Finset.sum_apply]
    rw [e]
    exact IntervalIntegrable.sum _ pi
  have zero : (∫ u in (0 : ℝ)..1, ∑ i ∈ Finset.range K, P i u) = 0 := by
    rw [intervalIntegral.integral_finsetSum pi]
    apply Finset.sum_eq_zero
    intro i h
    unfold P
    rw [intervalIntegral.integral_smul, (B^i).intervalIntegral_comp_comm (monoI i),
      hmom i (Finset.mem_range.mp h),map_zero,smul_zero]
  let C := Real.exp (2*T) * ((2*T)^K / K.factorial * J)
  have est : ‖∫ u in (0:ℝ)..1, F u‖ ≤ ∫ u in (0:ℝ)..1, C * u^K := by
    rw [← sub_zero (∫ u in (0:ℝ)..1, F u), ← zero, ← intervalIntegral.integral_sub fi poly]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ (Continuous.intervalIntegrable (by fun_prop) _ _)
    filter_upwards with u hu
    have u0 := hu.1.le
    have e (i : ℕ) : P i u = ((i.factorial:ℝ)⁻¹) • ((u • B)^i) (Hhat u) := by
      have ep (n : ℕ) : ((u • B)^n) (Hhat u) = u^n • (B^n) (Hhat u) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [_root_.pow_succ',mul_apply_eq_comp,ih,_root_.pow_succ' u,
            _root_.pow_succ' B,mul_apply_eq_comp,smul_apply,map_smul,mul_smul]
      rw [ep]
      unfold P
      rw [map_smul]
    simp_rw [e]
    have hbu : ‖u • B‖ ≤ u * (2*T) := by
      rw [norm_smul,Real.norm_of_nonneg u0]
      gcongr
    refine (tailBound _ _ _ hbu (mul_le_of_le_one_left (by positivity) hu.2) K (Hhat u)).trans ?_
    unfold C
    rw [mul_pow]
    have hx := hbound u ⟨u0,hu.2⟩
    calc
      _ ≤ Real.exp (2*T) * (u^K * (2*T)^K / K.factorial * J) := by gcongr
      _ = _ := by ring
  have ch := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (interactionPic H0 Hhat T) T
  simp only [zero_mul,one_mul,← rep] at ch
  rw [magnusOne,← ch,norm_smul,norm_smul,norm_neg,Complex.norm_I,one_mul,Real.norm_of_nonneg hT.le]
  refine (mul_le_mul_of_nonneg_left est hT.le).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero K),sub_zero,C,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_inv_rev]
  ring
