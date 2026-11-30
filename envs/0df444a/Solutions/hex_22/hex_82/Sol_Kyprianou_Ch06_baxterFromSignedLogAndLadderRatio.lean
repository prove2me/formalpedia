-- Prove2me | solution 1 for Kyprianou.Ch06.baxterFromSignedLogAndLadderRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:34:58.347421+00:00
-- url     : https://prove2.me/submissions/af0be777-0463-4fcf-b2b0-dedb2e148a1b

import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

/-- Recover the zero-epoch atom from a signed logarithmic probability
generating function by taking the generating argument down to zero. -/
private theorem localNorm {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (K : Omega → Nat) (hK : Measurable K)
    (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (a : Nat → Real) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hLog : ∀ s : Real, 0<s → s≤1 →
      (∫ w, (↑(s^K w):Complex) ∂P) =
        Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)*a n*(1-s^(n+1))):Complex)))) :
    (↑(P {w | K w=0}).toReal : Complex) =
      Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)*a n):Complex))) := by
  let r (j : Nat) : Real := 1/((j:Real)+1)
  have hr (j : Nat) : 0<r j := by dsimp [r]; positivity
  have hr1 (j : Nat) : r j≤1 := by
    dsimp [r]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := Real) j])
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real))
  let A : Set Omega := {w | K w=0}
  have hA : MeasurableSet A := hK (measurableSet_singleton 0)
  let f (j : Nat) (w : Omega) : Complex := ↑(r j ^ K w)
  let g : Omega → Complex := A.indicator (fun _ => 1)
  have hl := tendsto_integral_of_dominated_convergence (μ := P) (F := f) (f := g)
    (fun _ => (1:Real))
    (fun j => ((measurable_of_countable (fun k : Nat => (↑(r j^k):Complex))).comp hK).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun w => by
      dsimp [f]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hr j).le _)]
      exact pow_le_one₀ (hr j).le (hr1 j))
    (Eventually.of_forall fun w => by
      by_cases hk : K w=0
      · simp [f,g,A,hk]
      · have he := (Complex.continuous_ofReal.continuousAt.tendsto.comp hrlim).pow (K w)
        simpa [f,g,A,hk,Function.comp_def,Complex.ofReal_pow,zero_pow hk] using he)
  have hg : (∫ w, g w ∂P) = (↑(P A).toReal : Complex) := by
    rw [show g=A.indicator (fun _ => (1:Complex)) from rfl,integral_indicator hA,integral_const]
    simp [measureReal_def,Measure.restrict_apply,Complex.real_smul]
  rw [hg] at hl
  let b (n : Nat) := q^(n+1)/(n+1:Real)*a n
  have hb (n : Nat) : 0≤b n := mul_nonneg (div_nonneg (pow_nonneg hq _) (by positivity)) (ha n).1
  have hbs (n : Nat) : b n≤q^n := by
    dsimp [b]
    calc
      _ ≤ q^(n+1)/(n+1:Real)*1 :=
        mul_le_mul_of_nonneg_left (ha n).2 (div_nonneg (pow_nonneg hq _) (by positivity))
      _ ≤ q^(n+1) := by rw [mul_one]; exact div_le_self (pow_nonneg hq _) (by linarith [Nat.cast_nonneg (α := Real) n])
      _ ≤ q^n := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq _) hq1.le
  have hs : Summable b := Summable.of_nonneg_of_le hb hbs (summable_geometric_of_lt_one hq hq1)
  have hlim : Tendsto (fun j => ∑' n : Nat, (↑(b n*(1-r j^(n+1))):Complex)) atTop
      (𝓝 (∑' n : Nat, (↑(b n):Complex))) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro n
      have hh := (tendsto_const_nhds (x := b n)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hrlim.pow (n+1)))
      have he := Complex.continuous_ofReal.continuousAt.tendsto.comp hh
      simpa [Function.comp_def] using he
    · filter_upwards [] with j n
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (hb n) (sub_nonneg.mpr (pow_le_one₀ (hr j).le (hr1 j))))]
      exact mul_le_of_le_one_right (hb n) (by linarith [pow_nonneg (hr j).le (n+1)])
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hlim.neg
  have hh : (fun j => ∫ w, f j w ∂P) =
      fun j => Complex.exp (-(∑' n : Nat, (↑(b n*(1-r j^(n+1))):Complex))) := by
    funext j
    exact hLog (r j) (hr j) (hr1 j)
  rw [hh] at hl
  exact tendsto_nhds_unique hl (by simpa [Function.comp_def,b] using hexp)

/-- Cancel the common geometric-renewal normalisation. -/
private theorem localCancel (rho a b c : Complex) (hrho : rho ≠ 0)
    (hrenewal : rho / (1 - a) = Complex.exp (b - c))
    (hnormalise : rho = Complex.exp (-c)) :
    1 / (1 - a) = Complex.exp b := by
  apply mul_left_cancel₀ hrho
  calc
    rho * (1 / (1 - a)) = rho / (1 - a) := by ring
    _ = Complex.exp (b - c) := hrenewal
    _ = Complex.exp (-c) * Complex.exp b := by
      rw [← Complex.exp_add]
      congr 1
      ring
    _ = rho * Complex.exp b := by rw [← hnormalise]

/-- Eliminate the common zero-epoch normalisation in the two geometric ladder transforms. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (G : Omega → Nat) (hG : Measurable G) (N : Omega → WithTop Nat)
    (rho : ENNReal) (hr0 : 0<rho) (hr1 : rho<1) (hRho : rho=P {w | G w=0})
    (q : Real) (hq : 0≤q) (hq1 : q<1)
    (hRatio : ∀ (s theta : Real), 0<s → s<1 →
      (∫ w, (↑(s^G w):Complex)*Complex.exp (Complex.I*↑(theta*S (G w) w)) ∂P) =
      (↑rho.toReal:Complex)/(1-∫ w, if N w=⊤ then 0 else (↑((q*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w)) ∂P))
    (hLog : ∀ (s theta : Real), 0<s → s≤1 →
      (∫ w, (↑(s^G w):Complex)*Complex.exp (Complex.I*↑(theta*S (G w) w)) ∂P) =
      Complex.exp (-(∑' n : Nat, ((↑(q^(n+1)/(n+1:Real)):Complex)*(↑(P {w | 0<S (n+1) w}).toReal:Complex) -
        (↑(q^(n+1)*s^(n+1)/(n+1:Real)):Complex)*(∫ w, if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0 ∂P))))) :
    ∀ (s theta : Real), 0<s → s<1 →
      (1:Complex)/(1-∫ w, if N w=⊤ then 0 else (↑((q*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w)) ∂P) =
      Complex.exp (∑' n : Nat, (↑((q*s)^(n+1)/(n+1:Real)):Complex)*(∫ w, if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0 ∂P)) := by

  classical
  let a (n : Nat) := (P {w | 0<S (n+1) w}).toReal
  let b (n : Nat) (theta : Real) := ∫ w, if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0 ∂P
  have ha (n : Nat) : 0≤a n ∧ a n≤1 := ⟨ENNReal.toReal_nonneg,by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
  have hb0 (n : Nat) : b n 0 = (a n:Complex) := by
    let A := {w | 0<S (n+1) w}
    have hA : MeasurableSet A := measurableSet_lt measurable_const (hS (n+1))
    change (∫ w, if w∈A then Complex.exp (Complex.I*↑((0:Real)*S (n+1) w)) else 0 ∂P) = _
    simp only [zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    rw [show (fun w => if w∈A then (1:Complex) else 0) = A.indicator (fun _ => (1:Complex)) from rfl,integral_indicator hA,integral_const]
    simp [measureReal_def,Measure.restrict_apply,Complex.real_smul,a,A]
  have hNormLog (s : Real) (hs : 0<s) (hs1 : s≤1) :
      (∫ w, (↑(s^G w):Complex) ∂P) =
        Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)*a n*(1-s^(n+1))):Complex))) := by
    have h := hLog s 0 hs hs1
    simp only [zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at h ⊢
    rw [h]
    congr 2
    apply tsum_congr
    intro n
    have he : (∫ w, if 0<S (n+1) w then (1:Complex) else 0 ∂P) = (a n:Complex) := by
      simpa [b] using hb0 n
    rw [he]
    change (↑(q^(n+1)/(n+1:Real)):Complex)*(a n:Complex) - _ = _
    push_cast
    ring
  have hn := localNorm P G hG q hq hq1 a ha hNormLog
  have hnorm : (↑rho.toReal:Complex) =
      Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)):Complex)*(a n:Complex))) := by
    rw [hRho,hn]
    congr 2
    apply tsum_congr
    intro n
    push_cast
    rfl
  intro s theta hs hs1
  let c (n : Nat) : Complex := (↑(q^(n+1)/(n+1:Real)):Complex)*(a n:Complex)
  let d (n : Nat) : Complex := (↑((q*s)^(n+1)/(n+1:Real)):Complex)*b n theta
  have hbound (u : Real) (hu : 0≤u) (hu1 : u<1) (v : Nat → Complex)
      (hv : ∀ n, ‖v n‖≤1) : Summable (fun n : Nat => (↑(u^(n+1)/(n+1:Real)):Complex)*v n) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one hu hu1)
    intro n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg hu _) (by positivity))]
    calc
      _ ≤ u^(n+1)/(n+1:Real)*1 := mul_le_mul_of_nonneg_left (hv n) (div_nonneg (pow_nonneg hu _) (by positivity))
      _ ≤ u^(n+1) := by rw [mul_one]; exact div_le_self (pow_nonneg hu _) (by linarith [Nat.cast_nonneg (α := Real) n])
      _ ≤ u^n := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hu _) hu1.le
  have hc : Summable c := hbound q hq hq1 (fun n => (a n:Complex)) fun n => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha n).1]
    exact (ha n).2
  have hb (n : Nat) : ‖b n theta‖≤1 := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := (1:Real))
      (f := fun w => if 0<S (n+1) w then Complex.exp (Complex.I*↑(theta*S (n+1) w)) else 0)
      (Eventually.of_forall fun w => by split_ifs <;> simp [Complex.norm_exp,Complex.mul_re])
    simpa [b,measureReal_def] using h
  have hd : Summable d := hbound (q*s) (mul_nonneg hq hs.le) (by nlinarith [mul_le_of_le_one_right hq hs1.le]) (fun n => b n theta) hb
  have h := (hRatio s theta hs hs1).symm.trans (hLog s theta hs hs1.le)
  have he : (∑' n : Nat, ((↑(q^(n+1)/(n+1:Real)):Complex)*(a n:Complex) -
      (↑(q^(n+1)*s^(n+1)/(n+1:Real)):Complex)*b n theta)) = (∑' n,c n)-(∑' n,d n) := by
    rw [← hc.tsum_sub hd]
    apply tsum_congr
    intro n
    simp only [c,d,mul_pow]
  change (↑rho.toReal:Complex)/(1-∫ w, if N w=⊤ then 0 else
     (↑((q*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*↑(theta*S ((N w).untopD 0) w)) ∂P) =
     Complex.exp (-(∑' n : Nat, ((↑(q^(n+1)/(n+1:Real)):Complex)*(a n:Complex) -
      (↑(q^(n+1)*s^(n+1)/(n+1:Real)):Complex)*b n theta))) at h
  rw [he,neg_sub] at h
  exact localCancel _ _ _ _ (by exact_mod_cast ENNReal.toReal_ne_zero.mpr ⟨ne_of_gt hr0,ne_top_of_lt (hr1.trans ENNReal.one_lt_top)⟩) h hnorm
