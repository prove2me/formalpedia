-- Prove2me | solution 1 for GRH.fixed_character_reciprocal_on_the_iterated_logarithm_vinogradov_korobov_strip
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T13:24:37.679978+00:00
-- url     : https://prove2.me/submissions/4ae27664-2926-4f05-92a6-8fdf8da7786a

import Theorems.hex_cf.hex_5f.Thm_SWPort_Davenport_zero_free_region
import Theorems.hex_ab.hex_41.Thm_OAI_TwoPointCorrelations_mrt_weak_hurwitz_growth
import Theorems.hex_8f.hex_37.Thm_OAI_TwoPointCorrelations_MRTWeakHurwitzGrowthInput_strip_logderiv
import Definitions.hex_62.hex_b3.Def_SWPort_001
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open DirichletCharacter SWPort.Davenport Complex Set MeasureTheory intervalIntegral
open scoped Interval Classical
noncomputable section

private def height (q : ℕ) (t : ℝ) : ℝ := (q:ℝ)*(|t|+2)

private theorem height_two (q : ℕ) [NeZero q] (t : ℝ) : 2 ≤ height q t := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  unfold height
  nlinarith [abs_nonneg t,mul_nonneg (show 0≤(q:ℝ)-1 by linarith) (show 0≤|t|+2 by positivity)]

private theorem height_log (q : ℕ) [NeZero q] (t : ℝ) : 1/2 ≤ Real.log (height q t) := by
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hh' := Real.log_le_log (by norm_num : (0:ℝ)<2) (height_two q t)
  norm_num at hh;linarith

private theorem region_mono {q : ℕ} [NeZero q] {a b : ℝ} (hab : a ≤ b) {s : ℂ}
    (hs : InRegion a q s) : InRegion b q s := by
  change 1-b/Real.log (height q s.im) ≤ s.re
  change 1-a/Real.log (height q s.im) ≤ s.re at hs
  linarith [div_le_div_of_nonneg_right hab (show 0≤Real.log (height q s.im) by linarith [height_log q s.im])]

private theorem noExceptional (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ h : ℝ, 0<h ∧ IsExceptionalSet h χ ∅ := by
  obtain ⟨c,hc,hall⟩ := SWPort.Davenport.zero_free_region
  obtain ⟨E,he,_⟩ := hall q χ
  rcases Set.eq_empty_or_nonempty E with h | ⟨z,hz⟩
  · exact ⟨c,hc,h ▸ he⟩
  · obtain ⟨hz0,_,hz1,_⟩ := he.2.1 z hz
    let L := Real.log (height q 0)
    have hL : 0<L := by dsimp [L];linarith [height_log q 0]
    let h := min c ((1-z.re)*L/2)
    have hh : 0<h := lt_min hc (by have := sub_pos.mpr hz1; positivity)
    refine ⟨h,hh,Set.subsingleton_empty,by simp,?_⟩
    intro s hs hsreg _
    apply he.2.2 s hs (region_mono (min_le_left _ _) hsreg)
    intro hse
    have eq := he.1 hse hz
    subst s
    change 1-h/Real.log (height q z.im) ≤ z.re at hsreg
    rw [hz0] at hsreg
    have hdiv : 1-z.re ≤ h/L := by linarith
    have hmul := (le_div_iff₀ hL).1 hdiv
    have hcap : h≤(1-z.re)*L/2 := min_le_right _ _
    nlinarith [mul_pos (sub_pos.mpr hz1) hL]

private def regInv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ=1 then (s-1)/LFunctionTrivChar₁ q s else (χ.LFunction s)⁻¹

private theorem regInv_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ≠ 1) : regInv χ s = (χ.LFunction s)⁻¹ := by
  classical
  unfold regInv
  split_ifs with h
  · subst χ
    rw [LFunctionTrivChar₁,Function.update_of_ne hs]
    change (s-1)/((s-1)*LFunction (1:DirichletCharacter ℂ q) s) = _
    rw [← div_div,div_self (sub_ne_zero.mpr hs),one_div]
  · rfl

private def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * (ArithmeticFunction.moebius n : ℂ)

private theorem twistBound {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖twist χ n‖ ≤ 1 := by
  have hm : ‖(ArithmeticFunction.moebius n:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
  rw [twist,norm_mul]
  simpa using mul_le_mul (χ.norm_le_one _) hm (norm_nonneg _) zero_le_one

private theorem asSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : regInv χ s = LSeries (twist χ) s := by
  have hs1 : s≠1 := by rintro rfl;norm_num at hs
  rw [regInv_eq χ hs1,χ.LFunction_eq_LSeries hs]
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  change LSeries (fun n : ℕ => χ n) s * LSeries (twist χ) s = 1 at h
  exact (inv_eq_of_mul_eq_one_right h)

private theorem regular {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {h : ℝ} (he : IsExceptionalSet h χ ∅) {s : ℂ} (hs : InRegion h q s) :
    DifferentiableAt ℂ (regInv χ) s := by
  classical
  by_cases hc : χ=1
  · subst χ
    have hn : LFunctionTrivChar₁ q s ≠ 0 := by
      rcases eq_or_ne s 1 with rfl | h1
      · exact LFunctionTrivChar₁_apply_one_ne_zero q
      · rw [LFunctionTrivChar₁,Function.update_of_ne h1]
        exact mul_ne_zero (sub_ne_zero.mpr h1) (he.2.2 s h1 hs (by simp))
    rw [show regInv (1:DirichletCharacter ℂ q) = (fun z : ℂ => (z-1)/LFunctionTrivChar₁ q z) from funext fun _ => if_pos rfl]
    exact
      ((differentiableAt_id.sub_const 1).div (differentiable_LFunctionTrivChar₁ q s) hn)
  · have hn : χ.LFunction s ≠ 0 := by
      rcases eq_or_ne s 1 with rfl | h1
      · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hc) (by norm_num)
      · exact he.2.2 s h1 hs (by simp)
    rw [show regInv χ = (χ.LFunction)⁻¹ from funext fun _ => if_neg hc]
    exact ((χ.differentiableAt_LFunction s (Or.inr hc)).inv hn)

-- Integral test for the absolute Dirichlet series on the initial line.
private theorem g_sum_rpow_le {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∑ i ∈ Finset.range M, (i : ℝ) ^ (-1 - δ) ≤ 1 + 1 / δ := by
  have hδ' : 0 ≤ 1 / δ := by positivity
  have hexp : (-1 - δ) ≠ 0 := by linarith
  rcases M with _ | M
  · simp; positivity
  rcases M with _ | a
  · simp [Real.zero_rpow hexp]; positivity
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, Nat.cast_one, Real.one_rpow, zero_add, Real.zero_rpow hexp, add_zero]
  -- the tail `∑_{i < a} (i+2)^(-1-δ)` is bounded by the integral `∫_1^{1+a} x^(-1-δ)`
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-1 - δ)) (Icc 1 (1 + (a : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hint := hanti.sum_le_integral
  have hI : ∫ x in (1 : ℝ)..(1 + (a : ℝ)), x ^ (-1 - δ)
      = ((1 + (a : ℝ)) ^ (-1 - δ + 1) - (1 : ℝ) ^ (-1 - δ + 1)) / (-1 - δ + 1) := by
    apply integral_rpow
    right
    refine ⟨by linarith, ?_⟩
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    linarith [h.1]
  have hle : ((1 + (a : ℝ)) ^ (-1 - δ + 1) - (1 : ℝ) ^ (-1 - δ + 1)) / (-1 - δ + 1) ≤ 1 / δ := by
    rw [Real.one_rpow, show (-1 - δ + 1) = -δ by ring]
    have h0 : 0 ≤ (1 + (a : ℝ)) ^ (-δ) := Real.rpow_nonneg (by positivity) _
    rw [div_le_iff_of_neg (by linarith)]
    have : 1 / δ * (-δ) = -1 := by field_simp
    rw [this]
    linarith
  have hsum : ∑ i ∈ Finset.range a, ((i : ℝ) + 1 + 1) ^ (-1 - δ)
      = ∑ i ∈ Finset.range a, (fun x : ℝ => x ^ (-1 - δ)) (1 + ((i + 1 : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only
    congr 1
    push_cast
    ring
  have key : ∑ i ∈ Finset.range a, ((i : ℝ) + 1 + 1) ^ (-1 - δ) ≤ 1 / δ := by
    rw [hsum]
    exact hint.trans (hI ▸ hle)
  push_cast
  linarith

private theorem rightBound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} {δ : ℝ} (hδ : 0<δ) (hs : 1+δ ≤ s.re) : ‖regInv χ s‖ ≤ 1+1/δ := by
  have hs1 : 1<s.re := by linarith
  have hsum := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => twistBound χ n) hs1
  rw [asSeries χ hs1]
  calc ‖∑' n : ℕ, LSeries.term (twist χ) s n‖ ≤ ∑' n, ‖LSeries.term (twist χ) s n‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ _ := by
      apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
      intro M
      apply le_trans _ (g_sum_rpow_le hδ M)
      apply Finset.sum_le_sum
      intro n _
      rw [LSeries.norm_term_eq]
      split_ifs with hn
      · positivity
      · have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        calc ‖twist χ n‖/(n:ℝ)^s.re ≤ 1/(n:ℝ)^(1+δ) :=
              div_le_div₀ zero_le_one (twistBound χ n) (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 hs)
          _ = _ := by rw [show -1-δ=-(1+δ) by ring,Real.rpow_neg hn0.le,one_div]

-- Grönwall on the horizontal segment from the line of absolute convergence.
private theorem moveLeft {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t p u A : ℝ) (hu : 0≤u)
    (hn : ∀ x ∈ Set.Icc 0 u, χ.LFunction (⟨p-x,t⟩ : ℂ) ≠ 0 ∧ (⟨p-x,t⟩ : ℂ) ≠ 1)
    (hb : ∀ x ∈ Set.Icc 0 u,
      ‖deriv χ.LFunction (⟨p-x,t⟩ : ℂ)/χ.LFunction (⟨p-x,t⟩ : ℂ)‖ ≤ A) :
    ‖(χ.LFunction (⟨p-u,t⟩ : ℂ))⁻¹‖ ≤ ‖(χ.LFunction (⟨p,t⟩ : ℂ))⁻¹‖ * Real.exp (A*u) := by
  let z := fun x : ℝ => (⟨p-x,t⟩:ℂ)
  let f := fun x : ℝ => (χ.LFunction (z x))⁻¹
  let f' := fun x : ℝ => (deriv χ.LFunction (z x)/χ.LFunction (z x))*f x
  have hh (x : ℝ) (hx : x ∈ Set.Icc 0 u) : HasDerivAt f (f' x) x := by
    have h := hn x hx
    have he (y : ℝ) : (⟨p,t⟩:ℂ)-(y:ℂ) = z y :=
      Complex.ext (by simp [z]) (by simp [z])
    have hL := (χ.differentiableAt_LFunction (z x) (Or.inl h.2)).hasDerivAt
    have hinv := hL.inv h.1
    rw [← he x] at hinv
    have hmap : HasDerivAt (fun y : ℂ => (⟨p,t⟩:ℂ)-y) (-1) (x:ℂ) := by
      simpa using (hasDerivAt_id (x:ℂ)).const_sub (⟨p,t⟩:ℂ)
    have hcomp := (hinv.comp (x:ℂ) hmap).comp_ofReal
    have hfn : (fun y : ℝ => (((χ.LFunction)⁻¹) ∘ (fun b : ℂ => (⟨p,t⟩:ℂ)-b)) (y:ℂ)) = f := by
      funext y;simp only [Function.comp_apply,he,f,Pi.inv_apply]
    rw [hfn,he x] at hcomp
    convert! hcomp using 1
    dsimp [f',f];field_simp [h.1]
  have cont : ContinuousOn f (Set.Icc 0 u) := fun x hx => (hh x hx).continuousAt.continuousWithinAt
  have bound (x : ℝ) (hx : x ∈ Set.Ico 0 u) : ‖f' x‖ ≤ A*‖f x‖+0 := by
    dsimp only [f'];rw [norm_mul,add_zero];exact mul_le_mul_of_nonneg_right (hb x ⟨hx.1,hx.2.le⟩) (norm_nonneg _)
  have hh' := norm_le_gronwallBound_of_norm_deriv_right_le cont
    (fun x hx => (hh x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt) (le_refl ‖f 0‖) bound u ⟨hu,le_rfl⟩
  simpa [gronwallBound_ε0,f,z] using hh'

open OAI.TwoPointCorrelations

private def logHeight (t : ℝ) : ℝ := 1+Real.log (|2*t|+3)

private theorem logHeight_one (t : ℝ) : 1 ≤ logHeight t := by
  unfold logHeight
  linarith only [Real.log_nonneg (show 1 ≤ |2*t|+3 by linarith [abs_nonneg (2*t)])]

private def widthDen (t : ℝ) : ℝ :=
  (logHeight t)^(2/3:ℝ)*(1+Real.log (logHeight t))

private theorem secondLogOne (t : ℝ) : 1 ≤ 1+Real.log (logHeight t) := by
  linarith only [Real.log_nonneg (logHeight_one t)]

private theorem widthOne (t : ℝ) : 1 ≤ widthDen t :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (logHeight_one t) (by norm_num)) (secondLogOne t)

private theorem movingStrip (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ d B T : ℝ, 0 < d ∧ 0 < B ∧ 1 ≤ T ∧
      ∀ t x : ℝ, T ≤ |t| → 1-d/widthDen t ≤ x → x ≤ 1+d/widthDen t →
       χ.LFunction (⟨x,t⟩:ℂ) ≠ 0 ∧
       ‖deriv χ.LFunction (⟨x,t⟩:ℂ)/χ.LFunction (⟨x,t⟩:ℂ)‖ ≤
         B*widthDen t*(1+Real.log (logHeight t)) := by
  obtain ⟨c,C,T,hc,hC,_,strip⟩ := MRTWeakHurwitzGrowthInput.strip_logderiv mrt_weak_hurwitz_growth
  have hq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  let A := 1+Real.log q
  have hA1 : 1 ≤ A := by dsimp [A];linarith
  have hA : 0 < A := by linarith
  let d := min (c/A) (1/16)
  have hd : 0 < d := lt_min (div_pos hc hA) (by norm_num)
  have hdc : d*A ≤ c := (le_div_iff₀ hA).mp (min_le_left _ _)
  have hd16 : d ≤ 1/16 := min_le_right _ _
  let T' := max (max T 1) (Real.exp 1)
  refine ⟨d,C*A^2,T',hd,by positivity,(le_max_right T 1).trans (le_max_left _ _),?_⟩
  intro t x ht hx hy
  let R := mrtVKLog (2*t)
  have hab := abs_nonneg t
  have heT : Real.exp 1 ≤ |t| := (le_max_right _ _).trans ht
  have hR1 : 1 ≤ R := by
    have hh := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ |2*t|+3 by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
    rwa [Real.log_exp] at hh
  have hR : 0 < R := by linarith
  have hY : R ≤ logHeight t := by dsimp [R,mrtVKLog,logHeight];linarith
  let W := mrtVKWeight q (2*t)
  let J := 1+Real.log (logHeight t)
  have hJ : 1 ≤ J := secondLogOne t
  have hW : 0 < W := by
    change 0 < 1+Real.log q+Real.log R
    linarith only [hA1,Real.log_nonneg hR1,show A=1+Real.log q from rfl]
  have hWe : W ≤ A*J := by
    change A+Real.log R ≤ A*J
    have lelog := Real.log_le_log hR hY
    have hj := Real.log_nonneg (logHeight_one t)
    dsimp [J];nlinarith only [lelog,mul_nonneg (sub_nonneg.mpr hA1) hj]
  let P := widthDen t
  have hP : 0 < P := by linarith only [widthOne t,show P=widthDen t from rfl]
  have hRp : 0 < R^(2/3:ℝ) := Real.rpow_pos_of_pos hR _
  have hpow : R^(2/3:ℝ) ≤ (logHeight t)^(2/3:ℝ) := Real.rpow_le_rpow hR.le hY (by norm_num)
  have hPowP : R^(2/3:ℝ) ≤ P := hpow.trans (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith only [logHeight_one t]) _) hJ)
  have hfirst : R^(2/3:ℝ)*W ≤ A*P := by
    calc _ ≤ (logHeight t)^(2/3:ℝ)*(A*J) := mul_le_mul hpow hWe hW.le (Real.rpow_nonneg (le_trans zero_le_one (logHeight_one t)) _)
      _ = _ := by dsimp [P,widthDen,J];ring
  have hsecond : W^2*R^(2/3:ℝ) ≤ A^2*P*J := by
    calc _ ≤ (A*J)^2*(logHeight t)^(2/3:ℝ) := mul_le_mul (pow_le_pow_left₀ hW.le hWe 2) hpow hRp.le (sq_nonneg _)
      _ = _ := by dsimp [P,widthDen,J];ring
  have hlow : d/P ≤ c*mrtVKRadius (2*t)/W := by
    change d/P ≤ c*R^(-(2/3:ℝ))/W
    rw [Real.rpow_neg hR.le,←div_eq_mul_inv]
    apply (le_div_iff₀ hW).2;apply (le_div_iff₀ hRp).2
    calc d/P*W*R^(2/3:ℝ) = d/P*(R^(2/3:ℝ)*W) := by ring
      _ ≤ d/P*(A*P) := mul_le_mul_of_nonneg_left hfirst (div_nonneg hd.le hP.le)
      _ = d*A := by field_simp
      _ ≤ c := hdc
  have hhigh : d/P ≤ mrtVKRadius (2*t)/16 := by
    change d/P ≤ R^(-(2/3:ℝ))/16
    rw [Real.rpow_neg hR.le,←one_div]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).2;apply (le_div_iff₀ hRp).2
    calc d/P*16*R^(2/3:ℝ) ≤ (d/P*16)*P := mul_le_mul_of_nonneg_left hPowP (by positivity)
      _ = d*16 := by field_simp
      _ ≤ 1 := by linarith
  have hut : T ≤ |t| := (le_max_left T 1).trans ((le_max_left _ _).trans ht)
  have hh := strip q χ t x hut (by change 1-c*mrtVKRadius (2*t)/W ≤ x;linarith only [hx,hlow]) (by linarith only [hy,hhigh])
  have hz : (x:ℂ)+I*(t:ℂ) = (⟨x,t⟩:ℂ) := by apply Complex.ext <;> simp
  rw [hz] at hh
  refine ⟨hh.1,?_⟩
  calc _ ≤ (C*W^2)*R^(2/3:ℝ) := hh.2
    _ = C*(W^2*R^(2/3:ℝ)) := by ring
    _ ≤ C*(A^2*P*J) := mul_le_mul_of_nonneg_left hsecond hC.le
    _ = _ := by ring

private theorem regularOff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) (hn : χ.LFunction s ≠ 0) : DifferentiableAt ℂ (regInv χ) s := by
  have heq : regInv χ =ᶠ[nhds s] fun z => (χ.LFunction z)⁻¹ := by
    filter_upwards [eventually_ne_nhds hs] with z hz using regInv_eq χ hz
  exact ((χ.differentiableAt_LFunction s (Or.inl hs)).inv hn).congr_of_eventuallyEq heq

set_option maxHeartbeats 1400000 in
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ G : ℂ → ℂ, (∀ s : ℂ, 1 < s.re →
      G s = LSeries (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) s) ∧
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/8 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℂ, 1-d/((1+Real.log (|2*s.im|+3))^(2/3:ℝ)*(1+Real.log (1+Real.log (|2*s.im|+3)))) ≤ s.re → s.re ≤ 2 →
        DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ C*(1+Real.log (|2*s.im|+3))^3 := by
  classical
  obtain ⟨w,B,T,hw,hB,hT,strip⟩ := movingStrip q χ
  obtain ⟨h,hh,he⟩ := noExceptional q χ
  have hHT : 0 < Real.log (height q T) := by linarith only [height_log q T]
  let w₀ := min w (1/(2*B))
  have hw₀ : 0 < w₀ := lt_min hw (by positivity)
  let d := min w₀ (min (1/8) (h/Real.log (height q T)))
  have hd : 0 < d := lt_min hw₀ (lt_min (by norm_num) (div_pos hh hHT))
  have hsmall : d ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hcut : d * Real.log (height q T) ≤ h :=
    (le_div_iff₀ hHT).1 ((min_le_right _ _).trans (min_le_right _ _))
  let S := {s : ℂ | 1-d ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T}
  have lowRegion (s : ℂ) (hs : s ∈ S) : InRegion h q s := by
    obtain ⟨h1,_,ht⟩ := hs
    have hht : height q s.im ≤ height q T := by
      unfold height;rw [abs_of_nonneg (by linarith : 0 ≤ T)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hl : 0 < Real.log (height q s.im) := by linarith only [height_log q s.im]
    have hcap := (mul_le_mul_of_nonneg_left (Real.log_le_log
      (show 0 < height q s.im by linarith only [height_two q s.im]) hht) hd.le).trans hcut
    change 1-h/Real.log (height q s.im) ≤ s.re
    linarith only [h1,(le_div_iff₀ hl).2 hcap]
  have hcompact : IsCompact S := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    refine ⟨(isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
       (isClosed_le Complex.continuous_im.abs continuous_const)),?_⟩
    apply isBounded_iff_forall_norm_le.mpr;refine ⟨2+T,fun s ⟨hr,hr',hi⟩ => ?_⟩
    exact (Complex.norm_le_abs_re_add_abs_im s).trans (by rw [abs_of_nonneg (by linarith : 0 ≤ s.re)];linarith)
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn
    (fun s hs => (regular he (lowRegion s hs)).continuousAt.continuousWithinAt)
  let D := (1+1/d)*Real.exp 1
  have hD : 0 < D := by dsimp [D];positivity
  let C := max (max M 0) D
  have hC : 0 ≤ C := (le_max_right M 0).trans (le_max_left _ _)
  refine ⟨regInv χ,fun _ hs => asSeries χ hs,d,hd,hsmall,C,hC,?_⟩
  intro s hs hs2
  let L := logHeight s.im
  let J := 1+Real.log L
  let P := widthDen s.im
  have hL : 1 ≤ L := logHeight_one s.im
  have hLp : 0 < L := by linarith
  have hJ : 1 ≤ J := secondLogOne s.im
  have hP : 1 ≤ P := widthOne s.im
  have hp : 0 < P := by linarith
  have hL3 : 1 ≤ L^3 := one_le_pow₀ hL
  have hPJ : P*L ≤ L^3 := by
    have hpow := (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (2/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one L)
    have hj : J ≤ L := by dsimp [J];linarith only [Real.log_le_sub_one_of_pos hLp]
    have hh : P ≤ L*L := mul_le_mul hpow hj (by linarith only [hJ]) hLp.le
    exact (mul_le_mul_of_nonneg_right hh hLp.le).trans_eq (by ring)
  let δ := d/P
  have hδ : 0 < δ := div_pos hd hp
  have hδd : δ ≤ d := div_le_self hd.le hP
  change 1-δ ≤ s.re at hs
  change DifferentiableAt ℂ (regInv χ) s ∧ ‖regInv χ s‖ ≤ C*L^3
  by_cases ht : |s.im| ≤ T
  · have hS : s ∈ S := ⟨by linarith,hs2,ht⟩
    exact ⟨regular he (lowRegion s hS),(hM s hS).trans (((le_max_left M 0).trans (le_max_left _ _)).trans (le_mul_of_one_le_right hC hL3))⟩
  have ht' : T ≤ |s.im| := (lt_of_not_ge ht).le
  have notOne (r : ℝ) : (⟨r,s.im⟩:ℂ) ≠ 1 := by
    intro eq;have hz := congrArg Complex.im eq;change s.im=0 at hz;rw [hz,abs_zero] at ht;linarith
  have hs1 : s ≠ 1 := notOne s.re
  have init : 1+1/δ ≤ (1+1/d)*P := by
    have hdiv : 1/δ=P/d := by dsimp [δ];field_simp
    rw [hdiv];linarith only [hP,show (1+1/d)*P=P+P/d by ring]
  have hbexp : Real.exp 1 ≤ Real.exp 1 * L := le_mul_of_one_le_right (Real.exp_pos _).le hL
  have hfac : 1 ≤ Real.exp 1 * L := (Real.one_le_exp (by norm_num)).trans hbexp
  have endBound : ((1+1/d)*P)*(Real.exp 1*L) ≤ C*L^3 := by
    calc _ = D*(P*L) := by dsimp [D];ring
      _ ≤ D*L^3 := mul_le_mul_of_nonneg_left hPJ hD.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  by_cases hr : 1+δ ≤ s.re
  · have hn := χ.LFunction_ne_zero_of_one_le_re (Or.inr hs1) (by linarith : 1 ≤ s.re)
    exact ⟨regularOff χ hs1 hn,(rightBound χ hδ hr).trans (init.trans ((le_mul_of_one_le_right (by positivity) hfac).trans endBound))⟩
  let p := 1+δ
  let u := p-s.re
  have hu : 0 ≤ u := sub_nonneg.mpr (le_of_not_ge hr)
  have hu' : u ≤ 2*δ := by dsimp [u,p];linarith
  have hw' : δ ≤ w/P := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hp.le
  have path (x : ℝ) (hx : x∈Set.Icc 0 u) :=
    strip s.im (p-x) ht' (by change 1-w/P ≤ p-x;dsimp [u] at hx;linarith only [hx.2,hs,hw'])
      (by change p-x ≤ 1+w/P;dsimp [p];linarith only [hx.1,hw'])
  have hp' : p-u=s.re := by dsimp [u];ring
  have hn := (path u ⟨hu,le_rfl⟩).1
  rw [hp'] at hn
  refine ⟨regularOff χ hs1 hn,?_⟩
  have hm := moveLeft χ s.im p u (B*P*J) hu
    (fun x hx => ⟨(path x hx).1,notOne _⟩) (fun x hx => (path x hx).2)
  rw [hp',←regInv_eq χ hs1,←regInv_eq χ (notOne p)] at hm
  have hdcap : 2*B*d ≤ 1 := by
    have hh : d ≤ 1/(2*B) := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (show 0<2*B by positivity)).1 hh,show d*(2*B)=2*B*d by ring]
  have heq : B*P*J*(2*δ)=(2*B*d)*J := by dsimp [δ];field_simp
  have hsl : B*P*J*u ≤ J := by
    calc _ ≤ B*P*J*(2*δ) := mul_le_mul_of_nonneg_left hu' (by have : 0≤J := le_trans zero_le_one hJ;positivity)
      _ = _ := heq
      _ ≤ 1*J := mul_le_mul_of_nonneg_right hdcap (le_trans zero_le_one hJ)
      _ = _ := one_mul _
  have hex : Real.exp (B*P*J*u) ≤ Real.exp 1 * L := by
    apply (Real.exp_le_exp.mpr hsl).trans_eq
    dsimp [J];rw [Real.exp_add,Real.exp_log hLp]
  have hb := rightBound χ (s:=(⟨p,s.im⟩:ℂ)) hδ le_rfl
  exact hm.trans ((mul_le_mul (hb.trans init) hex (Real.exp_pos _).le (by positivity)).trans endBound)
