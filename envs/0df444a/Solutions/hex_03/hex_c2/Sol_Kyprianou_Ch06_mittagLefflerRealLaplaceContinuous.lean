-- Prove2me | solution 1 for Kyprianou.Ch06.mittagLefflerRealLaplaceContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:54:18.558611+00:00
-- url     : https://prove2.me/submissions/1fc67da8-081c-44bb-a564-26841794cdcc

import Theorems.hex_34.hex_1b.Thm_FractionalCalc_laplace_mittagLefflerOne
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter
open scoped ENNReal Topology
open FractionalCalc QueueingFundamentals.Transient
set_option autoImplicit false

private theorem gammaLower (K a : ℝ) (hK : 0 < K) (ha : 0 ≤ a) :
    Real.exp (-(K+1)) * K^a ≤ Real.Gamma (1+a) := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x^a) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1:ℝ)) (s := a) (b := (1:ℝ)) (by linarith) one_pos one_pos
    simpa [Real.rpow_one,mul_comm] using h
  have hs : Ioc K (K+1) ⊆ Ioi (0:ℝ) := fun x hx => hK.trans hx.1
  have hi' := hi.mono_set hs
  have hmono : (∫ x in Ioc K (K+1), Real.exp (-(K+1)) * K^a) ≤
      ∫ x in Ioc K (K+1), Real.exp (-x) * x^a := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) hi' measurableSet_Ioc
    intro x hx
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hx.2]))
      (Real.rpow_le_rpow hK.le hx.1.le ha) (Real.rpow_nonneg hK.le _) (Real.exp_pos _).le
  have hbound := integral_mono_measure
    (Measure.restrict_mono hs le_rfl)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))) hi
  rw [Real.Gamma_eq_integral (show 0 < 1+a by linarith)]
  rw [show 1+a-1 = a by ring]
  calc
    _ = ∫ x in Ioc K (K+1), Real.exp (-(K+1)) * K^a := by simp
    _ ≤ _ := hmono.trans hbound

/-- Local uniform convergence of the defining series and its real Laplace transform. -/
theorem solution (rho theta : ℝ) (hrho : 0 < rho) (htheta : 0 ≤ theta) :
    let g := fun t : ℝ => mittagLefflerOne rho (-theta * t^rho)
    ContinuousOn g (Ici 0) ∧
    ∀ p : ℝ, theta ^ (1/rho) < p →
      IntegrableOn (fun t => Real.exp (-p*t) * g t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), Real.exp (-p*t) * g t) =
        p ^ (rho-1) / (p^rho + theta) := by
  dsimp only
  constructor
  · intro t ht
    have ht0 : 0 ≤ t := ht
    let R := theta * (t+1)^rho
    have hR : 0 ≤ R := mul_nonneg htheta (Real.rpow_nonneg (by linarith) _)
    let K := (2*(R+1))^(1/rho)
    have hK : 0 < K := Real.rpow_pos_of_pos (by linarith) _
    have hKr : K^rho = 2*(R+1) := by
      dsimp [K]
      rw [← Real.rpow_mul (by linarith : 0 ≤ 2*(R+1)),
        show 1/rho*rho = 1 by field_simp, Real.rpow_one]
    have hratio : R / K^rho < 1 := by
      rw [div_lt_one (Real.rpow_pos_of_pos hK _),hKr]
      linarith
    let u := fun n : ℕ => Real.exp (K+1) * (R/K^rho)^n
    have hu : Summable u :=
      (summable_geometric_of_lt_one (div_nonneg hR (Real.rpow_nonneg hK.le _))
        hratio).mul_left _
    let f (n : ℕ) (x : ℝ) := (-theta*x^rho)^n / Real.Gamma (rho*n+1)
    have hf : ∀ n, ContinuousOn (f n) (Icc (0:ℝ) (t+1)) := fun n =>
      (((continuous_const.mul (Real.continuous_rpow_const hrho.le)).pow n).div_const _).continuousOn
    have hb : ∀ n x, x ∈ Icc (0:ℝ) (t+1) → ‖f n x‖ ≤ u n := by
      intro n x hx
      have hn : 0 ≤ rho*(n:ℝ) := mul_nonneg hrho.le (Nat.cast_nonneg _)
      have hG := Real.Gamma_pos_of_pos (show 0 < rho*(n:ℝ)+1 by linarith)
      have hGl := gammaLower K (rho*n) hK hn
      rw [add_comm 1] at hGl
      have hpow : K^(rho*(n:ℝ)) = (K^rho)^n := by
        rw [Real.rpow_mul hK.le, Real.rpow_natCast]
      rw [hpow] at hGl
      have hxR : theta*x^rho ≤ R :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 hrho.le) htheta
      have hx0 : 0 ≤ theta*x^rho := mul_nonneg htheta (Real.rpow_nonneg hx.1 _)
      simp only [f, Real.norm_eq_abs, abs_div, abs_pow, abs_mul,
        abs_neg, abs_of_nonneg htheta, abs_of_nonneg (Real.rpow_nonneg hx.1 _), abs_of_pos hG]
      calc
        _ ≤ R^n / Real.Gamma (rho*n+1) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hxR _) hG.le
        _ ≤ R^n / (Real.exp (-(K+1)) * (K^rho)^n) :=
          div_le_div_of_nonneg_left (pow_nonneg hR _) (by positivity) hGl
        _ = u n := by
          dsimp [u]
          rw [div_pow,Real.exp_neg]
          field_simp
    have hc := continuousOn_tsum hf hu hb
    have hneigh : Icc (0:ℝ) (t+1) ∈ nhdsWithin t (Ici 0) := by
      apply Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (show t < t+1 by linarith)))
      intro x hx
      exact ⟨hx.1,hx.2.le⟩
    have he := hc t ⟨ht0,by linarith⟩
    have hc' : ContinuousWithinAt (fun x => ∑' n, f n x) (Ici 0) t :=
      he.mono_of_mem_nhdsWithin hneigh
    simpa [f,mittagLefflerOne,mittagLeffler] using hc'
  · intro p hp
    have hp0 : 0 < p := (Real.rpow_nonneg htheta _).trans_lt hp
    have hpR : 0 < p^rho := Real.rpow_pos_of_pos hp0 _
    have hnum : 0 < p^(rho-1) := Real.rpow_pos_of_pos hp0 _
    have hden : 0 < p^rho+theta := add_pos_of_pos_of_nonneg hpR htheta
    have hc := FractionalCalc.laplace_mittagLefflerOne rho theta (p:ℂ) hrho
      (by simpa [abs_of_nonneg htheta] using hp)
    unfold laplace at hc
    have heq : (fun t : ℝ => Complex.exp (-(p:ℂ)*(t:ℂ)) *
          (mittagLefflerOne rho (-theta*t^rho):ℂ)) =
        fun t => ((Real.exp (-p*t) * mittagLefflerOne rho (-theta*t^rho):ℝ):ℂ) := by
      funext t
      push_cast
      rfl
    rw [heq,integral_complex_ofReal] at hc
    rw [show (rho:ℂ)-1 = ((rho-1:ℝ):ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hp0.le, ← Complex.ofReal_cpow hp0.le,
      ← Complex.ofReal_add, ← Complex.ofReal_div] at hc
    have hr := Complex.ofReal_injective hc
    exact ⟨Integrable.of_integral_ne_zero (by rw [hr]; exact (div_pos hnum hden).ne'),hr⟩
