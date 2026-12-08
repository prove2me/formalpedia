-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_fixed_point_threshold_accuracy
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T12:50:37.698695+00:00
-- url     : https://prove2.me/submissions/0983d0af-a2c1-40d6-8c36-4a5a9f27c45d

import Mathlib
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Theorems.hex_c1.hex_2c.Thm_QuantumLTF_Membership_Supplement_qht_fixed_point_low_branch_accuracy
import Theorems.hex_84.hex_2a.Thm_QuantumLTF_Membership_Supplement_qht_fixed_point_high_branch_accuracy
import Definitions.hex_76.hex_72.Def_Section5Verified_HermiteFixedPointProfile
import Definitions.hex_8d.hex_21.Def_Section5Verified_HermiteTaylorCoefficients

set_option linter.all false


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
set_option autoImplicit false
set_option maxHeartbeats 850000

noncomputable def clippedU (u : ℝ) : ℝ := max (-(9/10)) (min (9/10) u)

noncomputable def windowU (u : ℝ) : ℝ := 1-ramp ((100*u^2-64)/17)

noncomputable def parityTrig (k : ℕ) (x : ℝ) : ℝ :=
  (-1:ℝ)^(k/2)*(if k%2=0 then Real.cos x else Real.sin x)

private theorem clippedU_bound (u : ℝ) : |clippedU u| ≤ 9/10 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem clippedU_in (u : ℝ) (hu : |u| ≤ 9/10) : clippedU u=u := by
  have H := abs_le.mp hu
  simp [clippedU,min_eq_right H.2,max_eq_right H.1]

private theorem clippedU_out (u : ℝ) (hu : ¬|u| ≤ 9/10) : (clippedU u)^2 = (9/10)^2 := by
  have H : u < -(9/10) ∨ 9/10 < u := by
    by_contra! h
    exact hu (abs_le.mpr ⟨h.1,h.2⟩)
  rcases H with h|h
  · have E : clippedU u = -(9/10) := by
      unfold clippedU
      rw [min_eq_right (by linarith),max_eq_left h.le]
    rw [E]
    ring
  · unfold clippedU
    rw [min_eq_left h.le,max_eq_right (by norm_num)]

private theorem ramp_one (u : ℝ) (hu : 1 ≤ u) : ramp u=1 := by
  unfold ramp posPow
  simp only [if_pos (show 0 ≤ u by linarith),if_pos (sub_nonneg.mpr hu)]
  ring

private theorem windowU_out (u : ℝ) (hu : 9/10 ≤ |u|) : windowU u=0 := by
  have H : (9/10:ℝ)^2 ≤ u^2 := by simpa using
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) hu 2)
  unfold windowU
  rw [ramp_one _ (by linarith),sub_self]

private theorem windowU_clipped (u : ℝ) : windowU (clippedU u) = windowU u := by
  by_cases hu : |u| ≤ 9/10
  · rw [clippedU_in u hu]
  · rw [windowU_out u (le_of_not_ge hu)]
    have H := clippedU_out u hu
    unfold windowU
    rw [H]
    have E : ((100*(9/10:ℝ)^2-64)/17) = 1 := by norm_num
    rw [E,ramp_one _ le_rfl,sub_self]

private theorem bulk_polar_exp_real (k : ℕ) (θ : ℝ) :
    (Complex.exp (-(θ:ℂ)*Complex.I)*bulkPolar k).re = parityTrig k θ := by
  let c : ℝ := (-1)^(k/2)
  have hc : ((-1:ℂ)^(k/2)) = (c:ℂ) := by simp [c,Complex.ofReal_pow]
  unfold bulkPolar
  rw [show (↑(-1:ℝ):ℂ)^(k/2) = (c:ℂ) by push_cast; exact hc]
  change _ = c*(if k%2=0 then Real.cos θ else Real.sin θ)
  by_cases hk : k%2=0
  · simp [hk,Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg,mul_comm]
  · simp [hk,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,Real.sin_neg]
    ring

theorem oscillator_profile_normalized (K k : ℕ) (x : ℝ) :
    let lam := bulkLambda k
    let d := Real.sqrt lam
    let u := clippedU (x/(2*d))
    let g := Real.sqrt (1-u^2)
    let θ := lam*(u*g+Real.arcsin u)
    bulkProfile K k x = windowU u*(if k<K then section5_hermite_wave k (2*d*u)
      else parityTrig k θ/Real.sqrt (d*g)) := by
  intro lam d u g θ
  have hlam : 0 < lam := by unfold lam bulkLambda; positivity
  have hd : 0 < d := Real.sqrt_pos.mpr hlam
  have hdsq : d^2 = lam := Real.sq_sqrt hlam.le
  let v := x/(2*d)
  have hx : x = 2*d*v := by dsimp [v]; field_simp [hd.ne'] <;> ring
  have eWin : bulkWindow k x = windowU v := by
    unfold bulkWindow cutoff windowU
    congr 2
    dsimp [v]
    change (x^2-((8/5)*d)^2) / (((9/5)*d)^2-((8/5)*d)^2) =
      (100*(x/(2*d))^2-64)/17
    have H : ((9/5)*d)^2-((8/5)*d)^2 = (17/25)*d^2 := by ring
    rw [H]
    field_simp [hd.ne']
    <;> ring
  unfold bulkProfile
  rw [eWin,← windowU_clipped v]
  by_cases hv : |v| ≤ 9/10
  · have hv' : u = v := clippedU_in v hv
    have xU : x=2*d*u := hx.trans (congrArg (fun t => 2*d*t) hv'.symm)
    have hP : bulkP lam x = d*g := by
      unfold bulkP
      rw [xU,show lam-(2*d*u)^2/4 = lam*(1-u^2) by rw [← hdsq]; ring,
        Real.sqrt_mul hlam.le]
    have hTheta : bulkAngle lam x = θ := by
      unfold bulkAngle
      rw [hP,show x/(2*Real.sqrt lam) = u from hv'.symm]
      change x/2*(d*g)+lam*Real.arcsin u = lam*(u*g+Real.arcsin u)
      rw [xU,← hdsq]
      ring
    change windowU u*(if k<K then section5_hermite_wave k x else bulkTrial k x) = _
    rw [← xU]
    unfold bulkTrial
    rw [hTheta,hP,bulk_polar_exp_real]
  · have hzero : windowU u=0 := by
      change windowU (clippedU v) = 0
      rw [windowU_clipped,windowU_out v (le_of_not_ge hv)]
    change windowU u*(if k<K then section5_hermite_wave k x else bulkTrial k x) = _
    rw [hzero,zero_mul,zero_mul]


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
open scoped Nat
set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem clip_bounds (a b x : ℤ) (hab : a ≤ b) :
    a ≤ clip a b x ∧ clip a b x ≤ b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem threshold_range (K q p : ℕ) (C : Constants) (k j : ℕ) :
    threshold K q p C k j < 2^p := by
  have H : 0 < scale p := by unfold scale; positivity
  have hz : 0 ≤ scale p-1 := by omega
  have h := clip_bounds 0 (scale p-1) ((scale p+raw K q p C k j)/2) hz
  have hlt : clip 0 (scale p-1) ((scale p+raw K q p C k j)/2) < scale p := by omega
  have Hnat : (scale p).toNat = 2^p := by
    have H' : scale p = ((2^p:ℕ):ℤ) := by unfold scale; push_cast; rfl
    rw [H',Int.toNat_natCast]
  unfold threshold
  rw [← Hnat]
  exact (Int.toNat_lt_toNat H).2 hlt

theorem scale_pos (p : ℕ) : 0 < scale p := by unfold scale; positivity

theorem decoded_encode_error (p : ℕ) (x : ℝ) :
    decode p (encode p x) ≤ x ∧ x-decode p (encode p x) < (scale p:ℝ)⁻¹ := by
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  let Q : ℝ := scale p
  let z : ℤ := encode p x
  have hl : (z:ℝ) ≤ Q*x := Int.floor_le _
  have hu : Q*x < (z:ℝ)+1 := Int.lt_floor_add_one _
  change (z:ℝ)/Q ≤ x ∧ x-(z:ℝ)/Q < Q⁻¹
  constructor
  · exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hl)
  · rw [← one_div]
    apply (lt_div_iff₀ hp).mpr
    calc
      _ = Q*x-z := by
        have hQ : Q ≠ 0 := hp.ne'
        rw [sub_mul,div_mul_cancel₀ _ hQ,mul_comm x Q]
      _ < 1 := by linarith

theorem decode_multiply_round (p : ℕ) (a b : ℤ) :
    decode p (multiply p a b) = decode p (encode p (decode p a*decode p b)) := by
  have hp := scale_pos p
  have hp' : (0:ℝ) < scale p := by exact_mod_cast hp
  unfold multiply encode decode
  congr 1
  have E : (scale p:ℝ)*((a:ℝ)/(scale p:ℝ)*((b:ℝ)/(scale p:ℝ))) =
      ((a*b:ℤ):ℝ)/(scale p:ℝ) := by
    push_cast
    field_simp [hp'.ne']
    <;> ring
  rw [E,Int.floor_div_cast_of_nonneg hp.le,Int.floor_intCast]

theorem decode_ratio_round (p : ℕ) (a b : ℤ) (hb : 0 < b) :
    decode p (ratio p a b) = decode p (encode p (decode p a/decode p b)) := by
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  unfold ratio encode decode
  congr 1
  have E : (scale p:ℝ)*((a:ℝ)/(scale p:ℝ)/((b:ℝ)/(scale p:ℝ))) =
      ((a*scale p:ℤ):ℝ)/(b:ℝ) := by
    push_cast
    field_simp [hp.ne',hb'.ne']
    <;> ring
  rw [E,Int.floor_div_cast_of_nonneg hb.le,Int.floor_intCast]

theorem decode_div_const_round (p : ℕ) (a b : ℤ) (hb : 0 < b) :
    decode p (a/b) = decode p (encode p (decode p a/(b:ℝ))) := by
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  unfold encode decode
  congr 1
  have E : (scale p:ℝ)*((a:ℝ)/(scale p:ℝ)/(b:ℝ)) = (a:ℝ)/(b:ℝ) := by
    field_simp [hp.ne',hb'.ne']
  rw [E,Int.floor_div_cast_of_nonneg hb.le,Int.floor_intCast]

theorem decode_sqrt_error (p : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    decode p (squareRoot p a) ≤ Real.sqrt (decode p a) ∧
      Real.sqrt (decode p a)-decode p (squareRoot p a) < (scale p:ℝ)⁻¹ := by
  let Q : ℝ := scale p
  let N := a.toNat*(scale p).toNat
  let f := Nat.sqrt N
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast scale_pos p
  have hA : (0:ℝ) ≤ a := by exact_mod_cast ha
  have castA : (a.toNat:ℝ) = (a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
  have castQ : ((scale p).toNat:ℝ) = Q := by
    dsimp [Q]
    exact_mod_cast Int.toNat_of_nonneg (scale_pos p).le
  have hN : (N:ℝ) = (a:ℝ)*Q := by dsimp only [N]; rw [Nat.cast_mul,castA,castQ]
  have h₀ : (f:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast (show f^2 ≤ N from Nat.sqrt_le' N)
  have h₁ : (N:ℝ) < ((f:ℝ)+1)^2 := by exact_mod_cast
    (show N < (f+1)^2 from Nat.lt_succ_sqrt' N)
  have H : (Real.sqrt ((a:ℝ)/Q)*Q)^2 = (N:ℝ) := by
    rw [mul_pow,Real.sq_sqrt (by positivity),hN]
    field_simp [hQ.ne']
  have F : (f:ℝ) ≤ Real.sqrt ((a:ℝ)/Q)*Q :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (h₀.trans_eq H.symm)
  have G : Real.sqrt ((a:ℝ)/Q)*Q < (f:ℝ)+1 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp (H.trans_lt h₁)
  change (f:ℝ)/Q ≤ Real.sqrt ((a:ℝ)/Q) ∧ Real.sqrt ((a:ℝ)/Q)-(f:ℝ)/Q < Q⁻¹
  refine ⟨(div_le_iff₀ hQ).mpr F,?_⟩
  rw [← one_div]
  apply (lt_div_iff₀ hQ).mpr
  calc
    _ = Real.sqrt ((a:ℝ)/Q)*Q-f := by field_simp [hQ.ne']
    _ < 1 := by linarith

theorem threshold_value_error (K q p : ℕ) (C : Constants) (k j : ℕ)
    (hp : 2 ≤ p) (x : ℝ) (hx : |x| ≤ 1/2)
    (hApprox : |decode p (raw K q p C k j)-x| ≤ 1/4) :
    |2*(threshold K q p C k j:ℝ)/(scale p:ℝ)-1-x| ≤
      |decode p (raw K q p C k j)-x|+2/(scale p:ℝ) := by
  let Q : ℤ := scale p
  let A : ℤ := raw K q p C k j
  let b : ℤ := (Q+A)/2
  have hQ : 4 ≤ Q := by
    change (2:ℤ)^2 ≤ (2:ℤ)^p
    exact pow_le_pow_right₀ (by norm_num) hp
  have hQ' : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hD₀ : (-3/4:ℝ) ≤ decode p A := by
    have H := (abs_le.mp hApprox).1
    have Hv := (abs_le.mp hx).1
    linarith
  have hD₁ : decode p A ≤ (3/4:ℝ) := by
    have H := (abs_le.mp hApprox).2
    have Hv := (abs_le.mp hx).2
    linarith
  change (-3/4:ℝ) ≤ (A:ℝ)/(Q:ℝ) at hD₀
  change (A:ℝ)/(Q:ℝ) ≤ (3/4:ℝ) at hD₁
  rw [le_div_iff₀ hQ'] at hD₀
  rw [div_le_iff₀ hQ'] at hD₁
  have h₀ : 0 ≤ Q+A := by exact_mod_cast (show (0:ℝ) ≤ (Q:ℝ)+(A:ℝ) by linarith)
  have h₁ : Q+A < 2*Q := by exact_mod_cast (show (Q:ℝ)+(A:ℝ) < 2*(Q:ℝ) by linarith)
  have hb₀ : 0 ≤ b := by dsimp [b]; omega
  have hb₁ : b ≤ Q-1 := by dsimp [b]; omega
  have e : (threshold K q p C k j:ℝ) = (b:ℝ) := by
    change ((clip 0 (Q-1) b).toNat:ℝ) = (b:ℝ)
    rw [show clip 0 (Q-1) b = b from by simp [clip,min_eq_right hb₁,max_eq_right hb₀]]
    exact_mod_cast Int.toNat_of_nonneg hb₀
  have hr₀ : (b:ℝ)*2 ≤ (Q:ℝ)+(A:ℝ) := by
    exact_mod_cast (show b*2 ≤ Q+A by dsimp [b]; omega)
  have hr₁ : (Q:ℝ)+(A:ℝ) < (b:ℝ)*2+2 := by
    exact_mod_cast (show Q+A < b*2+2 by dsimp [b]; omega)
  rw [e]
  change |2*(b:ℝ)/(Q:ℝ)-1-x| ≤ |(A:ℝ)/(Q:ℝ)-x|+2/(Q:ℝ)
  have H : 2*(b:ℝ)/(Q:ℝ)-1-x =
      (2*(b:ℝ)-(Q:ℝ)-(A:ℝ))/(Q:ℝ)+((A:ℝ)/(Q:ℝ)-x) := by
    field_simp [hQ'.ne']
    <;> ring
  rw [H]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hQ']
  have HH : |2*(b:ℝ)-(Q:ℝ)-(A:ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have F := div_le_div_of_nonneg_right HH hQ'.le
  linarith

end HermiteIntegerEvaluator


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
open scoped Nat
set_option autoImplicit false

namespace HermiteIntegerEvaluator

def realHorner (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::as => a+x*realHorner x as

theorem realHorner_coefficients {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    realHorner x (List.ofFn a) = ∑ i : Fin n, a i*x^i.val := by
  induction n with
  | zero => simp [realHorner]
  | succ n ih =>
      rw [List.ofFn_succ,realHorner,ih,Fin.sum_univ_succ,Finset.mul_sum]
      simp only [Fin.val_zero,pow_zero,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [Fin.val_succ,pow_succ]
      ring

theorem decode_add (p : ℕ) (a b : ℤ) :
    decode p (a+b) = decode p a+decode p b := by
  simp [decode,Int.cast_add,add_div]

theorem decode_mul_error (p : ℕ) (a b : ℤ) :
    |decode p (multiply p a b)-decode p a*decode p b| ≤ (scale p:ℝ)⁻¹ := by
  rw [decode_multiply_round]
  obtain ⟨hl,hu⟩ := decoded_encode_error p (decode p a*decode p b)
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem decode_encode_abs_error (p : ℕ) (x : ℝ) :
    |decode p (encode p x)-x| ≤ (scale p:ℝ)⁻¹ := by
  obtain ⟨hl,hu⟩ := decoded_encode_error p x
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem abs_realHorner (x : ℝ) (hx : |x| ≤ 1) (as : List ℝ) :
    |realHorner x as| ≤ (as.map abs).sum := by
  induction as with
  | nil => simp [realHorner]
  | cons a as ih =>
      rw [realHorner,List.map_cons,List.sum_cons]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_right hx (abs_nonneg (realHorner x as))
      rw [one_mul] at h
      exact add_le_add_right (h.trans ih) _

/-- Horner evaluation with rounded coefficients and rounded multiplications. -/
theorem horner_accuracy (p : ℕ) (w : ℤ) (x R : ℝ)
    (hw : |decode p w| ≤ 1) (hx : |x| ≤ 1) (as : List ℝ)
    (hcoeff : (as.map abs).sum ≤ R) :
    |decode p (horner p w (as.map (encode p)))-realHorner x as| ≤
      as.length*(2*(scale p:ℝ)⁻¹+R*|decode p w-x|) := by
  induction as with
  | nil => simp [realHorner,horner,decode]
  | cons a as ih =>
      let S := horner p w (as.map (encode p))
      let T := realHorner x as
      have hcoeff' : (as.map abs).sum ≤ R := by simp at hcoeff; linarith [abs_nonneg a]
      have hIH := ih hcoeff'
      have hT := (abs_realHorner x hx as).trans hcoeff'
      have hE := decode_encode_abs_error p a
      have hM := decode_mul_error p w S
      have eMul :
          |decode p w*decode p S-x*T| ≤ |decode p S-T|+R*|decode p w-x| := by
        have E : decode p w*decode p S-x*T =
            decode p w*(decode p S-T)+(decode p w-x)*T := by ring
        rw [E]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul]
        exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hw (abs_nonneg (decode p S-T)))
          (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hT (abs_nonneg (decode p w-x)))
      rw [List.map_cons,horner,decode_add,realHorner]
      change |decode p (encode p a)+decode p (multiply p w S)-(a+x*T)| ≤ _
      have E : decode p (encode p a)+decode p (multiply p w S)-(a+x*T) =
          (decode p (encode p a)-a)+((decode p (multiply p w S)-decode p w*decode p S)+
            (decode p w*decode p S-x*T)) := by ring
      rw [E]
      refine (abs_add_le _ _).trans
        (add_le_add hE ((abs_add_le _ _).trans (add_le_add hM eMul))) |>.trans ?_
      change |decode p S-T| ≤ as.length*(2*(scale p:ℝ)⁻¹+R*|decode p w-x|) at hIH
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith


private noncomputable def arcTerm (x : ℝ) (n : ℕ) : ℝ :=
  (-1)^n*x^(2*n+1)/((2*n+1:ℕ):ℝ)

theorem oscillator_arctan_tail (x : ℝ) (hx : |x| ≤ 9/10) (N : ℕ) :
    |Real.arctan x - ∑ n ∈ Finset.range N, arcTerm x n| ≤ 5*(81/100:ℝ)^N := by
  let r : ℝ := 81/100
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have HS : HasSum (arcTerm x) (Real.arctan x) := by
    have H := Real.hasSum_arctan (show ‖x‖ < 1 by rw [Real.norm_eq_abs]; linarith)
    exact H
  have hterm (n : ℕ) : ‖arcTerm x (n+N)‖ ≤ (9/10:ℝ)*r^N*r^n := by
    unfold arcTerm
    simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rw [abs_of_nonneg (show (0:ℝ) ≤ ((2*(n+N)+1:ℕ):ℝ) by positivity)]
    have hd : (1:ℝ) ≤ ((2*(n+N)+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*(n+N)+1 by omega)
    have H := pow_le_pow_left₀ (abs_nonneg x) hx (2*(n+N)+1)
    refine (div_le_self (by positivity) hd).trans (H.trans_eq ?_)
    rw [show 2*(n+N)+1 = 2*N+2*n+1 by omega,pow_succ,pow_add,pow_mul,pow_mul]
    norm_num [r]
    ring
  have geom : HasSum (fun n : ℕ => (9/10:ℝ)*r^N*r^n) ((9/10)*r^N*(1-r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left _
  have E := HS.summable.sum_add_tsum_nat_add N
  rw [HS.tsum_eq] at E
  have G : Summable (fun n : ℕ => arcTerm x (n+N)) := (summable_nat_add_iff N).mpr HS.summable
  have T : |Real.arctan x - ∑ n ∈ Finset.range N, arcTerm x n| ≤ ((9/10:ℝ)*r^N*(1-r)⁻¹) := by
    rw [← E,add_sub_cancel_left,← Real.norm_eq_abs]
    exact tsum_of_norm_bounded geom hterm
  refine T.trans ?_
  have h : (9/10:ℝ)*(1-r)⁻¹ ≤ 5 := by norm_num [r]
  nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg hr₀ N)]


private noncomputable def arctanRational (j : ℕ) : ℝ := (-1)^j/(2*(j:ℝ)+1)

private theorem abs_arctanRational (j : ℕ) : |arctanRational j| ≤ 1 := by
  unfold arctanRational
  rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity)]
  exact div_le_self zero_le_one (by nlinarith [Nat.cast_nonneg (α := ℝ) j] : 1 ≤ 2*(j:ℝ)+1)

theorem arctanWord_accuracy (q p N K : ℕ) (γ : ℝ) (t : ℤ)
    (ht : |decode p t| ≤ 9/10) :
    let T := decode p t
    let ε := (scale p:ℝ)⁻¹
    |decode p (arctanWord p (constants q p N K γ) t)-Real.arctan T| ≤
      ((N:ℝ)*((N:ℝ)+2)+1)*ε+5*(81/100:ℝ)^N := by
  intro T ε
  let a : Fin N → ℝ := fun j => arctanRational j.val
  let coeff := List.ofFn a
  let X := square p t
  let R := horner p X (coeff.map (encode p))
  let I := realHorner (T^2) coeff
  have eqC : (constants q p N K γ).arctanCoefficients = coeff.map (encode p) := by
    simp only [constants,coeff,List.map_ofFn,Function.comp_def,a,arctanRational]
  have hCoeff : (coeff.map abs).sum ≤ N := by
    have h : (List.ofFn (fun j : Fin N => |a j|)).sum ≤
        (List.ofFn (fun _ : Fin N => (1:ℝ))).sum := by
      rw [List.sum_ofFn,List.sum_ofFn]
      exact Finset.sum_le_sum (fun j _ => abs_arctanRational j.val)
    simpa [coeff,List.map_ofFn,List.sum_ofFn] using h
  have hT : |T| ≤ 1 := ht.trans (by norm_num)
  have hTx : T^2 ≤ 1 := by
    have H := pow_le_pow_left₀ (abs_nonneg T) hT 2
    simpa using H
  have hmul := decode_mul_error p t t
  have hErr : |decode p X-T^2| ≤ ε := by
    simpa [X,square,T,pow_two,ε] using hmul
  have hX0 : 0 ≤ decode p X := by
    have h : 0 ≤ multiply p t t := by unfold multiply; exact Int.ediv_nonneg (mul_self_nonneg _) (scale_pos p).le
    unfold decode
    exact div_nonneg (by exact_mod_cast h) (by exact_mod_cast (scale_pos p).le)
  have hX1 : decode p X ≤ T^2 := by
    rw [show X = multiply p t t from rfl,decode_multiply_round]
    exact (decoded_encode_error p (decode p t*decode p t)).1.trans_eq (by simp [pow_two,T])
  have hX : |decode p X| ≤ 1 := by rw [abs_of_nonneg hX0]; exact hX1.trans hTx
  have hHI := horner_accuracy p X (T^2) N hX
    (by simpa only [abs_of_nonneg (sq_nonneg T)] using hTx) coeff hCoeff
  have hH : |decode p R-I| ≤ (N:ℝ)*(2*ε+(N:ℝ)*ε) := by
    have e : coeff.length = N := List.length_ofFn
    exact hHI.trans (by rw [e]; gcongr)
  have hTrunc : |T*I-Real.arctan T| ≤ 5*(81/100:ℝ)^N := by
    have Eq : T*I = ∑ n ∈ Finset.range N, arcTerm T n := by
      unfold I coeff
      rw [realHorner_coefficients,Finset.mul_sum,Fin.sum_univ_eq_sum_range
        (fun i => T*(arctanRational i*(T^2)^i))]
      apply Finset.sum_congr rfl
      intro i _
      unfold arctanRational arcTerm
      rw [← pow_mul,pow_succ]
      push_cast
      ring
    rw [Eq,abs_sub_comm]
    exact oscillator_arctan_tail T ht N
  unfold arctanWord
  rw [eqC]
  change |decode p (multiply p t R)-Real.arctan T| ≤ _
  have hR : |decode p (multiply p t R)-T*decode p R| ≤ ε := decode_mul_error p t R
  have hm : |T*decode p R-T*I| ≤ (N:ℝ)*(2*ε+(N:ℝ)*ε) := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul hT hH (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hE : decode p (multiply p t R)-Real.arctan T =
      (decode p (multiply p t R)-T*decode p R)+
      ((T*decode p R-T*I)+(T*I-Real.arctan T)) := by ring
  rw [hE]
  refine (abs_add_le _ _).trans (add_le_add hR ((abs_add_le _ _).trans (add_le_add hm hTrunc))) |>.trans_eq ?_
  ring

theorem oscillator_mul_stability (a b x y : ℝ) :
    |a*b-x*y| ≤ |a| * |b-y|+|y| * |a-x| := by
  calc
    _ = |a*(b-y)+(a-x)*y| := by congr 1; ring
    _ ≤ _ := by
      have h := abs_add_le (a*(b-y)) ((a-x)*y)
      rw [abs_mul,abs_mul,mul_comm |a-x|] at h
      exact h

theorem oscillator_sqrt_stability (a b m : ℝ) (hm : 0 < m)
    (ha : m^2 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a-Real.sqrt b| ≤ |a-b|/m := by
  have ha₀ : 0 ≤ a := (sq_nonneg m).trans ha
  have hma : m ≤ Real.sqrt a := (sq_le_sq₀ hm.le (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt ha₀])
  have H : (Real.sqrt a-Real.sqrt b)*(Real.sqrt a+Real.sqrt b) = a-b := by
    calc
      _ = (Real.sqrt a)^2-(Real.sqrt b)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ha₀,Real.sq_sqrt hb]
  have HE : |Real.sqrt a-Real.sqrt b| * (Real.sqrt a+Real.sqrt b) = |a-b| := by
    rw [← H,abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  apply (le_div_iff₀ hm).mpr
  rw [← HE]
  exact mul_le_mul_of_nonneg_left (hma.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (abs_nonneg _)

theorem oscillator_div_stability (a b x y m : ℝ) (hm : 0 < m) (hb : m ≤ b) (hy : m ≤ y) :
    |a/b-x/y| ≤ |a-x|/m+|x| * |y-b|/m^2 := by
  have hbp := hm.trans_le hb
  have hyp := hm.trans_le hy
  have hem : 0 < m^2 := by positivity
  have hby : 0 < b*y := by positivity
  have e : a/b-x/y = (a-x)/b+x*(y-b)/(b*y) := by
    field_simp [hbp.ne',hyp.ne']
    <;> ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_mul,abs_of_pos hbp,abs_of_pos hby]
  exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hm hb)
    (div_le_div_of_nonneg_left (by positivity) hem
      (by simpa only [pow_two] using mul_le_mul hb hy hm.le hbp.le))


theorem decode_mono (p : ℕ) {a b : ℤ} (h : a ≤ b) : decode p a ≤ decode p b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast (scale_pos p).le)

theorem decode_neg (p : ℕ) (a : ℤ) : decode p (-a) = -decode p a := by
  simp [decode,neg_div]

theorem decode_sub (p : ℕ) (a b : ℤ) : decode p (a-b) = decode p a-decode p b := by
  simp [decode,sub_div]

theorem decode_two_mul (p : ℕ) (a : ℤ) : decode p (2*a) = 2*decode p a := by
  simp [decode,mul_div_assoc]

theorem decode_clip (p : ℕ) (a b x : ℤ) :
    decode p (clip a b x) = max (decode p a) (min (decode p b) (decode p x)) := by
  rcases le_total b x with h|h
  · rw [clip,min_eq_left h,min_eq_left (decode_mono p h)]
    rcases le_total a b with h'|h'
    · rw [max_eq_right h',max_eq_right (decode_mono p h')]
    · rw [max_eq_left h',max_eq_left (decode_mono p h')]
  · rw [clip,min_eq_right h,min_eq_right (decode_mono p h)]
    rcases le_total a x with h'|h'
    · rw [max_eq_right h',max_eq_right (decode_mono p h')]
    · rw [max_eq_left h',max_eq_left (decode_mono p h')]

theorem abs_clip_error (a b x a' b' x' : ℝ) :
    |max a (min b x)-max a' (min b' x')| ≤ |a-a'|+|b-b'|+|x-x'| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  apply max_le
  · linarith [abs_nonneg (b-b'),abs_nonneg (x-x')]
  · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    apply max_le
    · linarith [abs_nonneg (a-a'),abs_nonneg (x-x')]
    · linarith [abs_nonneg (a-a'),abs_nonneg (b-b')]

theorem decode_ratio_error (p : ℕ) (a b : ℤ) (hb : 0 < b) :
    |decode p (ratio p a b)-decode p a/decode p b| ≤ (scale p:ℝ)⁻¹ := by
  rw [decode_ratio_round p a b hb]
  exact decode_encode_abs_error p _

theorem decoded_input_coordinate (p : ℕ) (a d : ℤ) (x r : ℝ)
    (hd : 1/2 ≤ decode p d) (hr : 1/2 ≤ r) :
    let U := clip (-encode p (9/10)) (encode p (9/10)) (ratio p a (2*d))
    let u := max (-(9/10)) (min (9/10) (x/(2*r)))
    |decode p U-u| ≤ 3*(scale p:ℝ)⁻¹+|decode p a-x|+2*|x| * |decode p d-r| := by
  intro U u
  let z := ratio p a (2*d)
  have he : |decode p (encode p (9/10))-9/10| ≤ (scale p:ℝ)⁻¹ :=
    decode_encode_abs_error p _
  have hn : |decode p (-encode p (9/10))-(-(9/10))| ≤ (scale p:ℝ)⁻¹ := by
    rw [decode_neg,neg_sub_neg,abs_sub_comm]
    exact he
  have hd' : 1 ≤ decode p (2*d) := by rw [decode_two_mul]; linarith
  have hpos : 0 < 2*d := by
    by_contra! h
    have H := decode_mono p h
    have H0 : decode p 0 = 0 := by simp [decode]
    rw [H0] at H
    linarith
  have hQ := decode_ratio_error p a (2*d) hpos
  have hD := oscillator_div_stability (decode p a) (decode p (2*d)) x (2*r) 1
    zero_lt_one hd' (by linarith)
  have E : |2*r-decode p (2*d)| = 2*|decode p d-r| := by
    rw [decode_two_mul,show 2*r-2*decode p d = 2*(r-decode p d) by ring,abs_mul,abs_of_pos (by norm_num)]
    rw [abs_sub_comm r (decode p d)]
  rw [E] at hD
  norm_num at hD
  have H : |decode p z-x/(2*r)| ≤ (scale p:ℝ)⁻¹+|decode p a-x|+2*|x| * |decode p d-r| := by
    have h : decode p z-x/(2*r) =
        (decode p z-decode p a/decode p (2*d))+(decode p a/decode p (2*d)-x/(2*r)) := by ring
    rw [h]
    exact (abs_add_le _ _).trans (by dsimp [z] at hQ ⊢; linarith [hQ,hD])
  change |decode p (clip (-encode p (9/10)) (encode p (9/10)) z)-u| ≤ _
  rw [decode_clip]
  exact (abs_clip_error _ _ _ _ _ _).trans (by linarith [hn,he,H])

theorem oscillator_reduce_phase (θ approx period : ℝ) (hp : 0 < period) :
    let j : ℤ := ⌊approx/period+1/2⌋
    let r := approx-(j:ℝ)*period
    |r| ≤ period/2 ∧
    |Real.cos θ-Real.cos r| ≤ |θ-approx|+|(j:ℝ)| * |period-2*Real.pi| ∧
    |Real.sin θ-Real.sin r| ≤ |θ-approx|+|(j:ℝ)| * |period-2*Real.pi| ∧
    |(j:ℝ)| ≤ |approx| / period+1 := by
  intro j r
  have hj₀ := Int.floor_le (approx/period+1/2)
  have hj₁ := Int.lt_floor_add_one (approx/period+1/2)
  change (j:ℝ) ≤ approx/period+1/2 at hj₀
  change approx/period+1/2 < (j:ℝ)+1 at hj₁
  have h₀ : (j:ℝ)-1/2 ≤ approx/period := by linarith
  have h₁ : approx/period ≤ (j:ℝ)+1/2 := by linarith
  have hr₀ := (le_div_iff₀ hp).mp h₀
  have hr₁ := (div_le_iff₀ hp).mp h₁
  have hdist : θ-(j:ℝ)*(2*Real.pi)-r =
      (θ-approx)+(j:ℝ)*(period-2*Real.pi) := by dsimp [r]; ring
  have hdist' := abs_add_le (θ-approx) ((j:ℝ)*(period-2*Real.pi))
  rw [← hdist,abs_mul] at hdist'
  refine ⟨?_,?_,?_,?_⟩
  · apply abs_le.mpr
    dsimp [r]
    constructor <;> linarith
  · rw [← Real.cos_sub_int_mul_two_pi θ j]
    exact (Real.abs_cos_sub_cos_le _ _).trans hdist'
  · rw [← Real.sin_sub_int_mul_two_pi θ j]
    exact (Real.abs_sin_sub_sin_le _ _).trans hdist'
  · have H : |(j:ℝ)-approx/period| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    calc
      _ = |approx/period+((j:ℝ)-approx/period)| := by congr 1; ring
      _ ≤ |approx/period|+|(j:ℝ)-approx/period| := abs_add_le _ _
      _ ≤ _ := by rw [abs_div,abs_of_pos hp]; linarith

private theorem abs_tail_from_geometric (a : ℕ → ℝ) (s R ρ : ℝ) (N : ℕ)
    (hS : HasSum a s) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hA : ∀ j, |a (j+N)| ≤ R*ρ^j) :
    |s-∑ j ∈ Finset.range N, a j| ≤ R*(1-ρ)⁻¹ := by
  have E := hS.summable.sum_add_tsum_nat_add N
  rw [hS.tsum_eq] at E
  have G := (hasSum_geometric_of_lt_one hρ₀ hρ₁).mul_left R
  rw [← E,add_sub_cancel_left,← Real.norm_eq_abs]
  exact tsum_of_norm_bounded G (fun j => by simpa [Real.norm_eq_abs] using hA j)

private theorem factorialCoeff_step (A : ℝ) (j : ℕ) :
    factorialCoeff A (j+1) = factorialCoeff A j*(A/(j+1:ℝ)) := by
  unfold factorialCoeff
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
  push_cast
  field_simp [show (Nat.factorial j:ℝ) ≠ 0 by exact_mod_cast (Nat.factorial_pos j).ne']
  <;> ring

private theorem factorialCoeff_decay (A : ℝ) (_hA : 0 ≤ A) (L : ℕ)
    (hL : 2*A ≤ L) (j : ℕ) :
    factorialCoeff A (j+L) ≤ factorialCoeff A L*(1/2:ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show j+1+L = (j+L)+1 by omega,factorialCoeff_step,pow_succ,← mul_assoc]
      have h : A/((j+L:ℕ)+1:ℝ) ≤ 1/2 := by
        apply (div_le_iff₀ (by positivity)).mpr
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) j]
      exact mul_le_mul ih h (by positivity) (by unfold factorialCoeff; positivity)

private theorem factorial_term_bound (x A : ℝ) (hx : |x| ≤ A) (m : ℕ) :
    |x^m/(Nat.factorial m:ℝ)| ≤ factorialCoeff A m := by
  have h : (0:ℝ) ≤ (Nat.factorial m:ℝ) := by positivity
  rw [abs_div,abs_of_nonneg h,abs_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) h

theorem oscillator_exp_taylor (A x : ℝ) (hx : |x| ≤ A) (L N : ℕ) (hL : 2*A ≤ L) :
    |Real.exp x-∑ j ∈ Finset.range (L+N), x^j/(Nat.factorial j:ℝ)| ≤
      2*factorialCoeff A L*(1/2:ℝ)^N := by
  have hA := (abs_nonneg x).trans hx
  have HS : HasSum (fun j : ℕ => x^j/(Nat.factorial j:ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have H (j : ℕ) : |x^(j+(L+N))/(Nat.factorial (j+(L+N)):ℝ)| ≤
      (factorialCoeff A L*(1/2:ℝ)^N)*(1/2:ℝ)^j := by
    calc
      _ ≤ _ := factorial_term_bound x A hx _
      _ ≤ factorialCoeff A L*(1/2:ℝ)^(N+j) := by
        rw [show j+(L+N) = N+j+L by omega]
        exact factorialCoeff_decay A hA L hL (N+j)
      _ = _ := by rw [pow_add,mul_assoc]
  have h := abs_tail_from_geometric _ _ _ (1/2) (L+N) HS (by norm_num) (by norm_num) H
  convert h using 1 <;> norm_num <;> ring

noncomputable def trigTerm (x : ℝ) (p j : ℕ) : ℝ :=
  (-1)^j*x^(2*j+p)/(Nat.factorial (2*j+p):ℝ)

theorem oscillator_trig_taylor (A x : ℝ) (hx : |x| ≤ A) (p L N : ℕ) (hp : p ≤ 1)
    (hL : 2*A ≤ L) :
    |(if p=0 then Real.cos x else Real.sin x)-∑ j ∈ Finset.range (L+N), trigTerm x p j| ≤
      2*factorialCoeff A L*(1/2:ℝ)^N := by
  have hA := (abs_nonneg x).trans hx
  have HS : HasSum (trigTerm x p) (if p=0 then Real.cos x else Real.sin x) := by
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
    · have E : trigTerm x 0 = (fun j : ℕ => (-1)^j*x^(2*j)/(Nat.factorial (2*j):ℝ)) := by
        funext j
        rfl
      rw [E,if_pos rfl]
      exact Real.hasSum_cos x
    · change HasSum (fun j : ℕ => (-1)^j*x^(2*j+1)/(Nat.factorial (2*j+1):ℝ)) (Real.sin x)
      exact Real.hasSum_sin x
  have H (j : ℕ) : |trigTerm x p (j+(L+N))| ≤
      (factorialCoeff A L*(1/2:ℝ)^N)*(1/2:ℝ)^j := by
    have H' : |trigTerm x p (j+(L+N))| ≤ factorialCoeff A (2*(j+(L+N))+p) := by
      unfold trigTerm
      simp only [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      rw [abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial (2*(j+(L+N))+p):ℝ))]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)
    let k := 2*(j+(L+N))+p-L
    have e : 2*(j+(L+N))+p = k+L := by dsimp [k]; omega
    rw [e] at H'
    refine H'.trans ((factorialCoeff_decay A hA L hL k).trans ?_)
    rw [mul_assoc,← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold factorialCoeff; positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [k]; omega)
  have h := abs_tail_from_geometric _ _ _ (1/2) (L+N) HS (by norm_num) (by norm_num) H
  convert h using 1 <;> norm_num <;> ring

theorem decode_phaseReduce (p : ℕ) (θ period : ℤ) (hp : 0 < period) :
    decode p (phaseReduce θ period) =
      decode p θ-(⌊decode p θ/decode p period+1/2⌋:ℝ)*decode p period := by
  let Q : ℝ := scale p
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast scale_pos p
  have hper : (0:ℝ) < period := by exact_mod_cast hp
  have H : (2*θ+period)/(2*period) = ⌊decode p θ/decode p period+1/2⌋ := by
    have H' : decode p θ/decode p period+1/2 =
        ((2*θ+period:ℤ):ℝ)/((2*period:ℤ):ℝ) := by
      unfold decode
      change ((θ:ℝ)/Q)/((period:ℝ)/Q)+1/2 = _
      push_cast
      field_simp [hQ.ne',hper.ne']
      <;> ring
    rw [H',Int.floor_div_cast_of_nonneg (by positivity),Int.floor_intCast]
  rw [phaseReduce,H,decode_sub]
  unfold decode
  push_cast
  ring

theorem phaseReduce_accuracy (p : ℕ) (θ period : ℤ) (hp : 0 < period) (ideal : ℝ) :
    let a := decode p θ
    let P := decode p period
    let r := decode p (phaseReduce θ period)
    |r| ≤ P/2 ∧
    |Real.cos ideal-Real.cos r| ≤ |ideal-a|+(|a|/P+1)*|P-2*Real.pi| ∧
    |Real.sin ideal-Real.sin r| ≤ |ideal-a|+(|a|/P+1)*|P-2*Real.pi| := by
  intro a P r
  have hp' : 0 < P := by
    unfold P decode
    exact div_pos (by exact_mod_cast hp) (by exact_mod_cast scale_pos p)
  have H := oscillator_reduce_phase ideal a P hp'
  change |a-(⌊a/P+1/2⌋:ℝ)*P| ≤ P/2 ∧ _ at H
  have eqR : r = a-(⌊a/P+1/2⌋:ℝ)*P := decode_phaseReduce p θ period hp
  rw [← eqR] at H
  exact ⟨H.1,H.2.1.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right H.2.2.2 (abs_nonneg _)) _),
    H.2.2.1.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right H.2.2.2 (abs_nonneg _)) _)⟩

theorem abs_factorialCoeff_exp (A : ℝ) (hA : 0 ≤ A) (j : ℕ) :
    factorialCoeff A j ≤ Real.exp A := by
  have H : HasSum (factorialCoeff A) (Real.exp A) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp A
  rw [← H.tsum_eq]
  exact H.summable.le_tsum j (fun k _ => by unfold factorialCoeff; positivity)

noncomputable def trigRational (d j : ℕ) : ℝ :=
  (-1)^j*factorialCoeff 4 (2*j+d)

theorem abs_trigRational (d j : ℕ) : |trigRational d j| ≤ Real.exp 4 := by
  unfold trigRational
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by unfold factorialCoeff; positivity)]
  exact abs_factorialCoeff_exp 4 (by norm_num) _

theorem normalized_trig_horner (d N : ℕ) (v : ℝ) :
    v^d*realHorner (v^2) (List.ofFn fun j : Fin N => trigRational d j.val) =
      ∑ j ∈ Finset.range N, trigTerm (4*v) d j := by
  rw [realHorner_coefficients,Finset.mul_sum]
  have E : (∑ i : Fin N, v^d*(trigRational d i.val*(v^2)^i.val)) =
       ∑ i ∈ Finset.range N, v^d*(trigRational d i*(v^2)^i) :=
    Fin.sum_univ_eq_sum_range (fun j => v^d*(trigRational d j*(v^2)^j)) N
  rw [E]
  apply Finset.sum_congr rfl
  intro j _
  unfold trigRational factorialCoeff trigTerm
  rw [mul_pow,pow_add,← pow_mul]
  ring


private noncomputable def smoothstep (v : ℝ) : ℝ := v^3*(10-15*v+6*v^2)

theorem ramp_clip_exact (v : ℝ) : ramp v = smoothstep (max 0 (min 1 v)) := by
  by_cases hv : v ≤ 0
  · rw [min_eq_right (hv.trans zero_le_one),max_eq_left hv]
    rcases hv.eq_or_lt with rfl|h
    · norm_num [ramp,posPow,smoothstep]
    · simp [ramp,posPow,smoothstep,not_le.mpr h,show ¬0 ≤ v-1 by linarith]
  · have h₀ : 0 ≤ v := le_of_not_ge hv
    by_cases h₁ : v ≤ 1
    · rw [min_eq_right h₁,max_eq_right h₀]
      rcases h₁.eq_or_lt with rfl|h
      · norm_num [ramp,posPow,smoothstep]
      · simp [ramp,posPow,smoothstep,h₀,show ¬0 ≤ v-1 by linarith]
        ring
    · rw [min_eq_left (le_of_not_ge h₁),max_eq_right zero_le_one]
      simp only [ramp,posPow,smoothstep,if_pos h₀,if_pos (show 0 ≤ v-1 by linarith)]
      ring

theorem decoded_scale (p : ℕ) : decode p (scale p) = 1 := by
  unfold decode
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  exact div_self hp.ne'

theorem decode_nat_mul (p : ℕ) (n : ℕ) (a : ℤ) :
    decode p ((n:ℤ)*a) = (n:ℝ)*decode p a := by
  unfold decode
  push_cast
  ring

theorem decode_upperRamp_error (p : ℕ) (u : ℤ) :
    let V := max 0 (min 1 (decode p u))
    |decode p (upperRamp p u)-smoothstep V| ≤ 69*(scale p:ℝ)⁻¹ := by
  intro V
  let v := clip 0 (scale p) u
  let v₂ := square p v
  let v₃ := multiply p v v₂
  let P := 10*scale p-15*v+6*v₂
  let ε := (scale p:ℝ)⁻¹
  have hV : decode p v = V := by
    dsimp [v,V]
    rw [decode_clip,decoded_scale]
    simp [decode]
  have hV₀ : 0 ≤ V := le_max_left _ _
  have hV₁ : V ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have he₂ := decode_mul_error p v v
  change |decode p v₂-decode p v*decode p v| ≤ ε at he₂
  rw [hV,← pow_two] at he₂
  have hv₂ : 0 ≤ decode p v₂ ∧ decode p v₂ ≤ 1 := by
    constructor
    · have h : 0 ≤ v₂ := by unfold v₂ square multiply; exact Int.ediv_nonneg (mul_self_nonneg _) (scale_pos p).le
      simpa [decode] using (decode_mono p h)
    · dsimp [v₂,square]
      rw [decode_multiply_round]
      refine (decoded_encode_error p _).1.trans ?_
      rw [hV,← pow_two]
      simpa using pow_le_pow_left₀ hV₀ hV₁ 2
  have he₃ := decode_mul_error p v v₂
  change |decode p v₃-decode p v*decode p v₂| ≤ ε at he₃
  rw [hV] at he₃
  have H₃ : |decode p v₃-V^3| ≤ 2*ε := by
    rw [show decode p v₃-V^3 = (decode p v₃-V*decode p v₂)+V*(decode p v₂-V^2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hV₀]
    have h := mul_le_mul hV₁ he₂ (abs_nonneg _) zero_le_one
    linarith
  have hDecode : decode p P = 10-15*V+6*decode p v₂ := by
    change decode p ((10:ℕ)*scale p-(15:ℕ)*v+(6:ℕ)*v₂) = _
    rw [decode_add,decode_sub,decode_nat_mul,decode_nat_mul,decode_nat_mul,decoded_scale,hV]
    norm_num
  have HP : |decode p P-(10-15*V+6*V^2)| ≤ 6*ε := by
    rw [hDecode,show 10-15*V+6*decode p v₂-(10-15*V+6*V^2) = 6*(decode p v₂-V^2) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    exact mul_le_mul_of_nonneg_left he₂ (by norm_num)
  have HPoly : |10-15*V+6*V^2| ≤ 31 := by
    apply abs_le.mpr
    have H₀ : 0 ≤ V^2 := sq_nonneg V
    have H₁ : V^2 ≤ 1 := by simpa using pow_le_pow_left₀ hV₀ hV₁ 2
    constructor <;> linarith
  have Hcube : |decode p v₃| ≤ 1 := by
    have h : 0 ≤ decode p v₃ := by
      have hv : 0 ≤ v := le_max_left _ _
      have h₂ : 0 ≤ v₂ := Int.ediv_nonneg (mul_self_nonneg _) (scale_pos p).le
      have hy : 0 ≤ v₃ := Int.ediv_nonneg (mul_nonneg hv h₂) (scale_pos p).le
      simpa [decode] using (decode_mono p hy)
    rw [abs_of_nonneg h]
    dsimp [v₃]
    rw [decode_multiply_round]
    exact (decoded_encode_error p _).1.trans (by
      rw [hV]; nlinarith [mul_le_mul hV₁ hv₂.2 hv₂.1 zero_le_one])
  have HR : |decode p v₃*decode p P-V^3*(10-15*V+6*V^2)| ≤ 68*ε := by
    refine (oscillator_mul_stability _ _ _ _).trans ?_
    have he : 0 ≤ ε := inv_nonneg.mpr (by exact_mod_cast (scale_pos p).le)
    have h1 := mul_le_mul Hcube HP (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul HPoly H₃ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 31)
    norm_num at h1
    linarith
  have hm := decode_mul_error p v₃ P
  change |decode p (multiply p v₃ P)-V^3*(10-15*V+6*V^2)| ≤ _
  rw [show decode p (multiply p v₃ P)-V^3*(10-15*V+6*V^2) =
      (decode p (multiply p v₃ P)-decode p v₃*decode p P)+
        (decode p v₃*decode p P-V^3*(10-15*V+6*V^2)) by ring]
  exact (abs_add_le _ _).trans (by dsimp [ε] at HR; linarith [hm,HR])

private theorem smoothstep_lipschitz (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |smoothstep x-smoothstep y| ≤ 120*|x-y| := by
  have H (n : ℕ) : |x^n-y^n| ≤ n*|x-y| := by
    refine (abs_pow_sub_pow_le x y n).trans ?_
    have hl : 0 ≤ max |x| |y| := le_max_of_le_left (abs_nonneg x)
    have hu : max |x| |y| ≤ 1 := max_le hx hy
    have H' : (max |x| |y|)^(n-1) ≤ 1 := pow_le_one₀ hl hu
    have h := mul_le_mul_of_nonneg_left H' (show 0 ≤ |x-y| * n by positivity)
    simpa [mul_comm] using h
  have E : smoothstep x-smoothstep y =
      (10*(x^3-y^3)-15*(x^4-y^4))+6*(x^5-y^5) := by unfold smoothstep; ring
  rw [E]
  refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl) |>.trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10),
    abs_of_pos (by norm_num : (0:ℝ) < 15),abs_of_pos (by norm_num : (0:ℝ) < 6)]
  have h₃ := H 3
  have h₄ := H 4
  have h₅ := H 5
  norm_num at h₃ h₄ h₅
  linarith

theorem decoded_window_accuracy (p : ℕ) (u : ℤ) (x : ℝ)
    (hu : |decode p u| ≤ 1) (hx : |x| ≤ 1) :
    |decode p (window p u)-(1-ramp ((100*x^2-64)/17))| ≤
      909*(scale p:ℝ)⁻¹ + 1440*|decode p u-x| := by
  let ε := (scale p:ℝ)⁻¹
  let e := |decode p u-x|
  let V : ℤ := (100*square p u-64*scale p)/17
  let w : ℝ := (100*x^2-64)/17
  let clipR (x : ℝ) := max 0 (min 1 x)
  have he : 0 ≤ ε := inv_nonneg.mpr (by exact_mod_cast (scale_pos p).le)
  have hPow : |(decode p u)^2-x^2| ≤ 2*e := by
    refine (abs_pow_sub_pow_le _ _ 2).trans ?_
    have H : max |decode p u| |x| ≤ 1 := max_le hu hx
    dsimp [e]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left H (abs_nonneg (decode p u-x))]
  have hSq : |decode p (square p u)-x^2| ≤ ε+2*e := by
    have H := decode_mul_error p u u
    rw [← pow_two] at H
    change |decode p (square p u)-(decode p u)^2| ≤ ε at H
    have E : decode p (square p u)-x^2 =
        (decode p (square p u)-(decode p u)^2)+((decode p u)^2-x^2) := by ring
    rw [E]
    exact (abs_add_le _ _).trans (add_le_add H hPow)
  have hR : |decode p V-(100*decode p (square p u)-64)/17| ≤ ε := by
    have E : decode p (100*square p u-64*scale p) = 100*decode p (square p u)-64 := by
      change decode p ((100:ℕ)*square p u-(64:ℕ)*scale p) = _
      rw [decode_sub,decode_nat_mul,decode_nat_mul,decoded_scale]
      norm_num
    change |decode p ((100*square p u-64*scale p)/17)-_| ≤ _
    rw [decode_div_const_round _ _ _ (by norm_num),E]
    exact decode_encode_abs_error p _
  have hArg : |decode p V-w| ≤ 7*ε+12*e := by
    have E : decode p V-w = (decode p V-(100*decode p (square p u)-64)/17)+
        (100/17)*(decode p (square p u)-x^2) := by dsimp [w]; ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100/17)]
    have H := mul_le_mul_of_nonneg_left hSq (show 0 ≤ (100/17:ℝ) by norm_num)
    linarith [hR,H,abs_nonneg (decode p u-x)]
  have hClip : |clipR (decode p V)-clipR w| ≤ 7*ε+12*e := by
    have H := abs_clip_error 0 1 (decode p V) 0 1 w
    simp only [sub_self,abs_zero,add_zero,zero_add] at H
    exact H.trans hArg
  have hB (x : ℝ) : |clipR x| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨(by norm_num : -(1:ℝ) ≤ 0).trans (le_max_left _ _),
      max_le zero_le_one (min_le_left _ _)⟩
  have he' := decode_upperRamp_error p V
  change |decode p (upperRamp p V)-smoothstep (clipR (decode p V))| ≤ 69*ε at he'
  have H := (smoothstep_lipschitz _ _ (hB _) (hB _)).trans
    (mul_le_mul_of_nonneg_left hClip (show 0 ≤ (120:ℝ) by norm_num))
  change |decode p (scale p-upperRamp p V)-(1-ramp w)| ≤ _
  rw [decode_sub,decoded_scale,ramp_clip_exact w]
  change |1-decode p (upperRamp p V)-(1-smoothstep (clipR w))| ≤ _
  rw [show 1-decode p (upperRamp p V)-(1-smoothstep (clipR w)) =
      -(decode p (upperRamp p V)-smoothstep (clipR w)) by ring,abs_neg]
  rw [show decode p (upperRamp p V)-smoothstep (clipR w) =
      (decode p (upperRamp p V)-smoothstep (clipR (decode p V)))+
        (smoothstep (clipR (decode p V))-smoothstep (clipR w)) by ring]
  exact (abs_add_le _ _).trans (by dsimp [ε,e] at *; linarith)


open Set
theorem oscillator_arcsin_half_angle (x : ℝ) (hx : |x| ≤ 9/10) :
    let a := Real.sqrt (1-x^2)
    let t := x/(1+a)
    |t| ≤ 9/10 ∧ Real.arcsin x = 2*Real.arctan t := by
  intro a t
  have hx₂ : x^2 < 1 := by
    have H := mul_self_le_mul_self (abs_nonneg x) hx
    rw [← pow_two,sq_abs] at H
    nlinarith
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha₂ : a^2 = 1-x^2 := Real.sq_sqrt (by linarith)
  have ht : |t| ≤ 9/10 := by
    unfold t
    rw [abs_div,abs_of_pos (by positivity : 0 < 1+a)]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hx
  refine ⟨ht,?_⟩
  have hxx : x ∈ Ioo (-(1:ℝ)) 1 := by
    have H := abs_le.mp hx
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  have htt := abs_le.mp ht
  rw [Real.two_mul_arctan (by linarith [htt.1]) (by linarith [htt.2]), Real.arcsin_eq_arctan hxx]
  congr 1
  unfold t
  have hd : 1+a ≠ 0 := by positivity
  have he : 1-(x/(1+a))^2 ≠ 0 := by
    intro H
    have H' := ha₂
    field_simp [hd] at H
    nlinarith
  have E : (1+a)^2-x^2 = 2*a*(1+a) := by nlinarith
  change x/a = _
  rw [show 1-(x/(1+a))^2 = ((1+a)^2-x^2)/(1+a)^2 by
    field_simp [hd] <;> ring,E]
  field_simp [ha.ne',hd] <;> ring

private theorem arctan_lipschitz (a b : ℝ) : |Real.arctan a-Real.arctan b| ≤ |a-b| := by
  have H (x : ℝ) : ‖deriv Real.arctan x‖ ≤ 1 := by
    rw [Real.deriv_arctan,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_self zero_le_one (by nlinarith [sq_nonneg x])
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (Real.hasDerivAt_arctan x).differentiableAt) (fun x _ => H x)
    (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem decoded_bulk_sqrt_error (p : ℕ) (u : ℤ) (hu : |decode p u| ≤ 9/10) :
    let g := squareRoot p (scale p-square p u)
    let g' := Real.sqrt (1-(decode p u)^2)
    |decode p g-g'| ≤ 4*(scale p:ℝ)⁻¹ ∧ 2/5 ≤ g' := by
  intro g g'
  let a := 1-(decode p u)^2
  let A := scale p-square p u
  let ε := (scale p:ℝ)⁻¹
  have hu₂ : (decode p u)^2 ≤ (9/10:ℝ)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hA : (2/5:ℝ)^2 ≤ a := by unfold a; nlinarith
  have hA0 : 0 ≤ a := (sq_nonneg _).trans hA
  have hLo : (2/5:ℝ) ≤ g' := by
    change (2/5:ℝ) ≤ Real.sqrt a
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hA0]
  have eA : decode p A=1-decode p (square p u) := by
    change decode p (scale p-square p u) = _
    rw [decode_sub,decoded_scale]
  have hA' : |a-decode p A| ≤ ε := by
    rw [eA,show a-(1-decode p (square p u)) = decode p (square p u)-(decode p u)^2 by
      unfold a; ring]
    simpa only [square,pow_two,ε] using decode_mul_error p u u
  have hAd : 0 ≤ decode p A := by
    rw [eA]
    have H := (decoded_encode_error p (decode p u*decode p u)).1
    rw [← decode_multiply_round,← pow_two] at H
    change decode p (square p u) ≤ _ at H
    linarith
  have hAi : 0 ≤ A := by
    have H : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
    have E := (le_div_iff₀ H).mp hAd
    simp only [zero_mul] at E
    exact_mod_cast E
  have hr := decode_sqrt_error p A hAi
  have hr' : |decode p g-Real.sqrt (decode p A)| ≤ ε := by
    rw [abs_of_nonpos (sub_nonpos.mpr hr.1)]
    linarith [hr.2]
  have hs := oscillator_sqrt_stability a (decode p A) (2/5) (by norm_num) hA hAd
  change |g'-Real.sqrt (decode p A)| ≤ _ at hs
  rw [abs_sub_comm g'] at hs
  have hd : |Real.sqrt (decode p A)-g'| ≤ (5/2)*ε := by
    have H := div_le_div_of_nonneg_right hA' (by norm_num : (0:ℝ) ≤ 2/5)
    linarith
  refine ⟨?_,hLo⟩
  rw [show decode p g-g' =
    (decode p g-Real.sqrt (decode p A))+(Real.sqrt (decode p A)-g') by ring]
  exact (abs_add_le _ _).trans (by dsimp [ε] at *; linarith [hr',hd])

theorem decoded_half_angle_accuracy (p : ℕ) (u : ℤ) (hu : |decode p u| ≤ 9/10)
    (hε : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let g := squareRoot p (scale p-square p u)
    let g' := Real.sqrt (1-(decode p u)^2)
    let t := ratio p u (scale p+g)
    |decode p t| ≤ 9/10 ∧ |decode p t-decode p u/(1+g')| ≤ 5*(scale p:ℝ)⁻¹ := by
  intro g g' t
  let ε := (scale p:ℝ)⁻¹
  obtain ⟨hE,hg'⟩ := decoded_bulk_sqrt_error p u hu
  change |decode p g-g'| ≤ 4*ε at hE
  have hg : (1/3:ℝ) ≤ decode p g := by
    have H := (abs_le.mp hE).1
    dsimp [ε] at hE H
    linarith
  have hh : decode p (scale p+g) = 1+decode p g := by rw [decode_add,decoded_scale]
  have hi : 0 < scale p+g := by
    have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
    have H : 0 < decode p (scale p+g) := by rw [hh]; linarith
    have H' := (div_pos_iff_of_pos_right hp).mp H
    exact_mod_cast H'
  have ht := decode_ratio_error p u (scale p+g) hi
  change |decode p t-decode p u/decode p (scale p+g)| ≤ ε at ht
  rw [hh] at ht
  have hd := oscillator_div_stability (decode p u) (1+decode p g) (decode p u) (1+g')
      1 zero_lt_one (by linarith) (by linarith)
  have he' : |decode p u/(1+decode p g)-decode p u/(1+g')| ≤ 4*ε := by
    simp only [sub_self,abs_zero,zero_div,zero_add,one_pow,div_one,add_sub_add_left_eq_sub] at hd
    rw [abs_sub_comm g'] at hd
    exact hd.trans (by
      have Q := mul_le_mul (hu.trans (by norm_num : (9/10:ℝ) ≤ 1)) hE (abs_nonneg _) zero_le_one
      linarith)
  have hT : |decode p t-decode p u/(1+g')| ≤ 5*ε := by
    rw [show decode p t-decode p u/(1+g') =
      (decode p t-decode p u/(1+decode p g))+
      (decode p u/(1+decode p g)-decode p u/(1+g')) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨?_,hT⟩
  have Habs : |decode p u/(1+g')| ≤ 9/14 := by
    rw [abs_div,abs_of_pos (by linarith : 0 < 1+g')]
    apply (div_le_iff₀ (by linarith : 0 < 1+g')).mpr
    linarith
  have e : decode p t = (decode p t-decode p u/(1+g'))+decode p u/(1+g') := by ring
  nth_rw 1 [e]
  exact (abs_add_le _ _).trans (by dsimp [ε] at hT; linarith [hT,Habs])

theorem decoded_bulk_angle_error (q p N K : ℕ) (γ : ℝ) (lam u : ℤ)
    (hu : |decode p u| ≤ 9/10) (hlam : 0 ≤ decode p lam)
    (hε : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let U := decode p u
    let lamR := decode p lam
    let ε := (scale p:ℝ)⁻¹
    let g := squareRoot p (scale p-square p u)
    let t := ratio p u (scale p+g)
    let θ := multiply p lam (multiply p u g+2*arctanWord p (constants q p N K γ) t)
    |decode p θ-lamR*(U*Real.sqrt (1-U^2)+Real.arcsin U)| ≤
      ε+lamR*((15+2*((N:ℝ)*((N:ℝ)+2)+1))*ε+10*(81/100:ℝ)^N) := by
  intro U lamR ε g t θ
  let G := Real.sqrt (1-U^2)
  let T := U/(1+G)
  let C := constants q p N K γ
  let A := arctanWord p C t
  obtain ⟨hg,_⟩ := decoded_bulk_sqrt_error p u hu
  obtain ⟨ht,ht'⟩ := decoded_half_angle_accuracy p u hu hε
  change |decode p g-G| ≤ 4*ε at hg
  change |decode p t-T| ≤ 5*ε at ht'
  have hg1 : |U| ≤ 1 := hu.trans (by norm_num)
  have hA := arctanWord_accuracy q p N K γ t ht
  change |decode p A-Real.arctan (decode p t)| ≤
    ((N:ℝ)*((N:ℝ)+2)+1)*ε+5*(81/100:ℝ)^N at hA
  have E := (oscillator_arcsin_half_angle U hu).2
  change Real.arcsin U = 2*Real.arctan T at E
  have hT := (arctan_lipschitz (decode p t) T).trans ht'
  have hArc : |2*decode p A-Real.arcsin U| ≤
      (10+2*((N:ℝ)*((N:ℝ)+2)+1))*ε+10*(81/100:ℝ)^N := by
    rw [E,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have H : decode p A-Real.arctan T =
      (decode p A-Real.arctan (decode p t))+(Real.arctan (decode p t)-Real.arctan T) := by ring
    rw [H]
    have HH := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hA hT))
      (show 0 ≤ (2:ℝ) by norm_num)
    linarith
  have hProd : |decode p (multiply p u g)-U*G| ≤ 5*ε := by
    have H := decode_mul_error p u g
    change |decode p (multiply p u g)-U*decode p g| ≤ ε at H
    rw [show decode p (multiply p u g)-U*G =
      (decode p (multiply p u g)-U*decode p g)+U*(decode p g-G) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hh := mul_le_mul hg1 hg (abs_nonneg _) zero_le_one
    linarith
  let word := multiply p u g+2*A
  have hW : |decode p word-(U*G+Real.arcsin U)| ≤
      (15+2*((N:ℝ)*((N:ℝ)+2)+1))*ε+10*(81/100:ℝ)^N := by
    dsimp only [word]
    rw [decode_add,decode_two_mul,show decode p (multiply p u g)+2*decode p A-
      (U*G+Real.arcsin U)=(decode p (multiply p u g)-U*G)+(2*decode p A-Real.arcsin U) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hM : |decode p θ-lamR*decode p word| ≤ ε := decode_mul_error p lam word
  change |decode p θ-lamR*(U*G+Real.arcsin U)| ≤ _
  rw [show decode p θ-lamR*(U*G+Real.arcsin U) =
      (decode p θ-lamR*decode p word)+lamR*(decode p word-(U*G+Real.arcsin U)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hlam]
  exact add_le_add hM (mul_le_mul_of_nonneg_left hW hlam)

end HermiteIntegerEvaluator


open HermiteIntegerEvaluator
set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decoded_mul_compound (p : ℕ) (a b : ℤ) (x y : ℝ)
    (A Y ea eb : ℝ) (ha : |decode p a| ≤ A) (hy : |y| ≤ Y)
    (he : |decode p a-x| ≤ ea) (hf : |decode p b-y| ≤ eb) :
    |decode p (multiply p a b)-x*y| ≤ (scale p:ℝ)⁻¹ + A*eb+Y*ea := by
  have H := decode_mul_error p a b
  have F := oscillator_mul_stability (decode p a) (decode p b) x y
  have eA := mul_le_mul ha hf (abs_nonneg _) ((abs_nonneg _).trans ha)
  have eB := mul_le_mul hy he (abs_nonneg _) ((abs_nonneg _).trans hy)
  rw [show decode p (multiply p a b)-x*y =
    (decode p (multiply p a b)-decode p a*decode p b) +
      (decode p a*decode p b-x*y) by ring]
  exact (abs_add_le ..).trans (by linarith)

theorem decoded_two_products (p : ℕ) (a b c : ℤ) (x y z : ℝ)
    (A B Y Z ea eb ec : ℝ)
    (ha : |decode p a| ≤ A) (hb : |decode p b| ≤ B) (hy : |y| ≤ Y) (hz : |z| ≤ Z)
    (hA : |decode p a-x| ≤ ea) (hB : |decode p b-y| ≤ eb) (hC : |decode p c-z| ≤ ec) :
    |decode p (multiply p a (multiply p b c))-x*(y*z)| ≤
      (scale p:ℝ)⁻¹+A*((scale p:ℝ)⁻¹+B*ec+Z*eb)+(Y*Z)*ea := by
  have H : |y*z| ≤ Y*Z := by
    rw [abs_mul]
    exact mul_le_mul hy hz (abs_nonneg _) ((abs_nonneg _).trans hy)
  apply decoded_mul_compound p a (multiply p b c) x (y*z) A (Y*Z) ea _ ha H hA
  exact decoded_mul_compound p b c y z B Z eb ec hb hz hB hC

end HermiteIntegerEvaluator


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal

set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decoded_amplitude_product (p : ℕ) (u f : ℤ)
    (X A W F Fbound eF : ℝ) (hu : |decode p u| ≤ 1) (hX : |X| ≤ 1)
    (hW : |1-ramp ((100*X^2-64)/17)| ≤ W) (hF : |F| ≤ Fbound)
    (hErr : |decode p f-F| ≤ eF) :
    let a := encode p A
    let ew := 909*(scale p:ℝ)⁻¹ + 1440*|decode p u-X|
    let ε := (scale p:ℝ)⁻¹
    |decode p (multiply p a (multiply p (window p u) f)) -
      A*((1-ramp ((100*X^2-64)/17))*F)| ≤
      ε+(|A|+ε)*(ε+(W+ew)*eF+Fbound*ew)+(W*Fbound)*ε := by
  intro a ew ε
  have ha := decode_encode_abs_error p A
  change |decode p a-A| ≤ ε at ha
  have hb : |decode p a| ≤ |A|+ε := by
    rw [show decode p a=(decode p a-A)+A by ring]
    exact (abs_add_le ..).trans (by linarith)
  have hew := decoded_window_accuracy p u X hu hX
  change |decode p (window p u)-(1-ramp ((100*X^2-64)/17))| ≤ ew at hew
  have hbw : |decode p (window p u)| ≤ W+ew := by
    rw [show decode p (window p u) =
      (decode p (window p u)-(1-ramp ((100*X^2-64)/17)))+(1-ramp ((100*X^2-64)/17)) by ring]
    exact (abs_add_le ..).trans (by linarith)
  exact decoded_two_products p a (window p u) f A (1-ramp ((100*X^2-64)/17)) F
    (|A|+ε) (W+ew) W Fbound ε ew eF hb hbw hW hF ha hew hErr

end HermiteIntegerEvaluator


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal

set_option autoImplicit false

namespace HermiteIntegerEvaluator

private theorem publicRamp_left (x : ℝ) (hx : x ≤ 0) : ramp x = 0 := by
  rcases lt_or_eq_of_le hx with h | rfl
  · simp [ramp,posPow,if_neg (not_le_of_gt h),if_neg (show ¬0 ≤ x-1 by linarith),if_neg (show ¬1 ≤ x by linarith)]
  · norm_num [ramp,posPow]

private theorem publicRamp_right (x : ℝ) (hx : 1 ≤ x) : ramp x = 1 := by
  simp only [ramp,posPow,if_pos (show 0 ≤ x by linarith),if_pos (show 0 ≤ x-1 by linarith)]
  ring

private theorem publicRamp_unit (x : ℝ) : ramp x ∈ Set.Icc 0 1 := by
  by_cases hx : x ≤ 0
  · rw [publicRamp_left _ hx]
    exact ⟨le_rfl,by norm_num⟩
  by_cases h₁ : 1 ≤ x
  · rw [publicRamp_right _ h₁]
    exact ⟨by norm_num,le_rfl⟩
  have hx' : 0 ≤ x := by linarith
  have hx₁ : 0 ≤ 1-x := by linarith
  have E : ramp x = x^3*(1+3*(1-x)+6*(1-x)^2) := by
    simp only [ramp,posPow,if_pos hx',if_neg (show ¬ 0 ≤ x-1 by linarith)]
    ring
  have F : 1-ramp x = (1-x)^3*(1+3*x+6*x^2) := by rw [E]; ring
  exact ⟨E ▸ (by positivity), sub_nonneg.mp (F ▸ (by positivity))⟩


theorem raw_amplitude_error_of_body (K q p : ℕ) (C : Constants) (k : ℕ)
    (γ : ℝ) (z : Qubits q)
    (hScale : ∀ w, C.packetScale w = encode p (γ*Real.sqrt ((2:ℝ)^w*gridSpacing (2^q)))) :
    let lam := (2*(k:ℤ)+1)*(scale p/2)
    let d := squareRoot p lam
    let xW := ((bitsValue z:ℤ)-(2^(q-1):ℕ))*C.gridStep
    let u := clip (-C.boundU) C.boundU (ratio p xW (2*d))
    let g := squareRoot p (scale p-square p u)
    let t := ratio p u (scale p+g)
    let θ := multiply p lam (multiply p u g+2*arctanWord p C t)
    let v := -(multiply p lam (square p u))/C.lowExpScale
    let f := if k<K then multiply p (horner p u (C.lowCoefficients k)) (horner p v C.expCoefficients)
      else ratio p (signedTrig p C k θ) (squareRoot p (multiply p d g))
    let D := Real.sqrt (bulkLambda k)
    let X := clippedU (scalarGrid z/(2*D))
    let G := Real.sqrt (1-X^2)
    let F := if k<K then section5_hermite_wave k (2*D*X)
      else parityTrig k (bulkLambda k*(X*G+Real.arcsin X))/Real.sqrt (D*G)
    let w := (q+(k+1).log2)/2+2
    let A := γ*Real.sqrt ((2:ℝ)^w*gridSpacing (2^q))
    let ew := 909*(scale p:ℝ)⁻¹ + 1440*|decode p u-X|
    let ε := (scale p:ℝ)⁻¹
    ∀ B eF : ℝ, |decode p u| ≤ 1 → |F| ≤ B → |decode p f-F| ≤ eF →
      |decode p (raw K q p C k (bitsValue z)) -
        Real.sqrt ((2:ℝ)^w*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z))| ≤
        ε+(|A|+ε)*(ε+(1+ew)*eF+B*ew)+B*ε := by
  intro lam d xW u g t θ v f D X G F w A ew ε B eF hu hB hf
  have hX : |X| ≤ 1 := by
    change |max (-(9/10:ℝ)) (min (9/10) (scalarGrid z/(2*D)))| ≤ 1
    exact abs_le.mpr ⟨le_trans (by norm_num) (le_max_left _ _),
      max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩
  have hW : |1-ramp ((100*X^2-64)/17)| ≤ 1 := by
    have H := publicRamp_unit ((100*X^2-64)/17)
    exact abs_le.mpr ⟨by linarith [H.2],by linarith [H.1]⟩
  have H := decoded_amplitude_product p u f X A 1 F B eF hu hX hW hB hf
  dsimp only at H
  have Hraw : raw K q p C k (bitsValue z) =
      multiply p (encode p A) (multiply p (window p u) f) := by
    unfold raw
    dsimp only [lam,d,xW,u,g,t,θ,v,f,w]
    rw [hScale]
  have P := oscillator_profile_normalized K k (scalarGrid z)
  have he : bulkProfile K k (scalarGrid z) = (1-ramp ((100*X^2-64)/17))*F := by
    exact P
  rw [Hraw,he,show Real.sqrt ((2:ℝ)^w*gridSpacing (2^q)) *
      (γ*((1-ramp ((100*X^2-64)/17))*F)) = A*((1-ramp ((100*X^2-64)/17))*F) by
        unfold A; ring]
  simpa only [one_mul] using H

end HermiteIntegerEvaluator

open HermiteIntegerEvaluator

set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decode_nonneg_iff (p : ℕ) (n : ℤ) : 0 ≤ decode p n ↔ 0 ≤ n := by
  have H : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  unfold decode
  rw [le_div_iff₀ H,zero_mul]
  exact_mod_cast Iff.rfl (a := 0 ≤ n)

theorem decode_pos_iff (p : ℕ) (n : ℤ) : 0 < decode p n ↔ 0 < n := by
  have H : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  unfold decode
  rw [lt_div_iff₀ H,zero_mul]
  exact_mod_cast Iff.rfl (a := 0 < n)

theorem decoded_sqrt_abs_error (p : ℕ) (w : ℤ) (hw : 0 ≤ w) :
    |decode p (squareRoot p w)-Real.sqrt (decode p w)| ≤ (scale p:ℝ)⁻¹ := by
  obtain ⟨hl,hu⟩ := decode_sqrt_error p w hw
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

theorem decoded_bulk_denominator (p : ℕ) (d g : ℤ) (D G : ℝ)
    (hd : 1/2 ≤ decode p d) (hg : 9/25 ≤ decode p g) (hD : 1/2 ≤ D) (hG : 2/5 ≤ G)
    (he : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let w := multiply p d g
    let s := squareRoot p w
    let S := Real.sqrt (D*G)
    0 ≤ w ∧ 0 < s ∧ 1/3 ≤ decode p s ∧ 1/3 ≤ S ∧
      |decode p s-S| ≤ 4*(scale p:ℝ)⁻¹ +
        3*(|decode p d| * |decode p g-G|+|G| * |decode p d-D|) := by
  intro w s S
  let e := (scale p:ℝ)⁻¹
  have hwr : |decode p w-decode p d*decode p g| ≤ e := decode_mul_error _ _ _
  have hMul : (9/50:ℝ) ≤ decode p d*decode p g := by
    calc
      _ = (1/2:ℝ)*(9/25) := by norm_num
      _ ≤ _ := mul_le_mul hd hg (by norm_num) (by linarith)
  have hw : (17/100:ℝ) ≤ decode p w := by
    have H := (abs_le.mp hwr).1
    dsimp [e] at H
    linarith
  have hwi : 0 ≤ w := (decode_nonneg_iff p w).mp (by linarith)
  have hsqrt := decoded_sqrt_abs_error p w hwi
  have hA : (2/5:ℝ) ≤ Real.sqrt (decode p w) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hS0 : (1/5:ℝ) ≤ D*G := by
    calc
      _ = (1/2:ℝ)*(2/5) := by norm_num
      _ ≤ _ := mul_le_mul hD hG (by norm_num) (by linarith)
  have hS : 1/3 ≤ S := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs : 1/3 ≤ decode p s := by
    have H := (abs_le.mp hsqrt).1
    linarith
  have hsi : 0 < s := (decode_pos_iff p s).mp (by linarith [hs])
  refine ⟨hwi,hsi,hs,hS,?_⟩
  have hProd := oscillator_mul_stability (decode p d) (decode p g) D G
  have hTotal : |D*G-decode p w| ≤ e +
      (|decode p d| * |decode p g-G|+|G| * |decode p d-D|) := by
    rw [abs_sub_comm,show decode p w-D*G =
      (decode p w-decode p d*decode p g)+(decode p d*decode p g-D*G) by ring]
    exact (abs_add_le ..).trans (add_le_add hwr hProd)
  have hRoot := oscillator_sqrt_stability (D*G) (decode p w) (1/3) (by norm_num)
    (by nlinarith) (by linarith)
  change |S-Real.sqrt (decode p w)| ≤ _ at hRoot
  rw [abs_sub_comm] at hRoot
  have H := div_le_div_of_nonneg_right hTotal (by norm_num : (0:ℝ) ≤ 1/3)
  rw [show decode p s-S = (decode p s-Real.sqrt (decode p w))+
    (Real.sqrt (decode p w)-S) by ring]
  exact (abs_add_le ..).trans (by dsimp [e] at H; linarith)

end HermiteIntegerEvaluator

open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
set_option autoImplicit false
namespace HermiteIntegerEvaluator

theorem exact_degree_lambda (p k : ℕ) (hp : 1 ≤ p) :
    decode p ((2*(k:ℤ)+1)*(scale p/2)) = bulkLambda k := by
  obtain ⟨p',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have he : scale (p'+1) = scale p'*2 := by simp [scale,pow_succ]
  have hdiv : scale (p'+1)/2 = scale p' := by rw [he]; omega
  have hn : (scale p':ℝ) ≠ 0 := by
    have H : (0:ℝ) < scale p' := by exact_mod_cast scale_pos p'
    exact H.ne'
  unfold decode bulkLambda
  rw [hdiv,he]
  push_cast
  field_simp [hn]
  <;> ring

private theorem grid_spacing_bound (q : ℕ) : gridSpacing (2^q) ≤ 4 := by
  unfold gridSpacing
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have h₀ : (1:ℝ) ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  exact (div_le_self (by positivity) h₀).trans (by linarith [Real.pi_lt_four])

private theorem grid_offset_bound (q : ℕ) (z : Qubits q) :
    |(bitsValue z:ℝ)-(2^(q-1):ℕ)| ≤ (2:ℝ)^q := by
  have h₀ : bitsValue z < 2^q := by
    have h := (bitsEquivFin q z).isLt
    simpa only [bitsEquivFin_apply,bitsValue,bitsToNat] using h
  have h₁ : 2^(q-1) ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h₂ : (bitsValue z:ℝ) ≤ (2:ℝ)^q := by exact_mod_cast h₀.le
  have h₃ : ((2^(q-1):ℕ):ℝ) ≤ (2:ℝ)^q := by exact_mod_cast h₁
  apply abs_le.mpr
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) (bitsValue z)),
    Nat.cast_nonneg (α := ℝ) (2^(q-1))]

theorem scalar_grid_word_error (q p : ℕ) (z : Qubits q) :
    let j := bitsValue z
    let xW := ((j:ℤ)-(2^(q-1):ℕ))*encode p (gridSpacing (2^q))
    |decode p xW-scalarGrid z| ≤ (2:ℝ)^q*(scale p:ℝ)⁻¹ := by
  intro j xW
  let c : ℝ := ((2^(q-1):ℕ):ℝ)
  let d := gridSpacing (2^q)
  have Ex : scalarGrid z = ((j:ℝ)-c)*d := by
    unfold scalarGrid c d j gridSpacing
    push_cast
    rfl
  have Ew : decode p xW = ((j:ℝ)-c)*decode p (encode p d) := by
    unfold decode xW c d
    push_cast
    ring
  rw [Ex,Ew,← mul_sub,abs_mul]
  exact mul_le_mul (grid_offset_bound q z) (decode_encode_abs_error p d)
    (abs_nonneg _) (by positivity)

theorem scalar_grid_range (q : ℕ) (z : Qubits q) :
    |scalarGrid z| ≤ 4*(2:ℝ)^q := by
  let c : ℝ := ((2^(q-1):ℕ):ℝ)
  let d := gridSpacing (2^q)
  have Ex : scalarGrid z = ((bitsValue z:ℝ)-c)*d := by
    unfold scalarGrid c d gridSpacing
    push_cast
    rfl
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  rw [Ex,abs_mul,abs_of_nonneg hd,mul_comm 4]
  exact mul_le_mul (grid_offset_bound q z) (grid_spacing_bound q)
    hd (by positivity)

end HermiteIntegerEvaluator


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem decoded_clipped_tag (q p k : ℕ) (z : Qubits q) (hp : 1 ≤ p)
    (he : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let lam := (2*(k:ℤ)+1)*(scale p/2)
    let d := squareRoot p lam
    let xW := ((bitsValue z:ℤ)-(2^(q-1):ℕ))*encode p (gridSpacing (2^q))
    let uW := clip (-encode p (9/10)) (encode p (9/10)) (ratio p xW (2*d))
    let D := Real.sqrt (bulkLambda k)
    let U := max (-(9/10:ℝ)) (min (9/10) (scalarGrid z/(2*D)))
    0 ≤ lam ∧ 1/2 ≤ decode p d ∧ |decode p d-D| ≤ (scale p:ℝ)⁻¹ ∧
      |decode p uW| ≤ 9/10 ∧ |decode p uW-U| ≤ 12*(2:ℝ)^q*(scale p:ℝ)⁻¹ := by
  intro lam d xW uW D U
  have E : decode p lam = bulkLambda k := exact_degree_lambda p k hp
  have hl : 0 ≤ lam := (decode_nonneg_iff p lam).mp (by rw [E]; unfold bulkLambda; positivity)
  have hd := decoded_sqrt_abs_error p lam hl
  change |decode p d - Real.sqrt (decode p lam)| ≤ _ at hd
  rw [E] at hd
  have hD : 7/10 ≤ D := Real.le_sqrt_of_sq_le (by unfold bulkLambda; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hd' : 1/2 ≤ decode p d := by linarith [(abs_le.mp hd).1]
  have hu := decoded_input_coordinate p xW d (scalarGrid z) D hd' (by linarith)
  change |decode p uW-U| ≤ _ at hu
  have hx := scalar_grid_word_error q p z
  change |decode p xW-scalarGrid z| ≤ _ at hx
  have hX := scalar_grid_range q z
  have hh : 2*|scalarGrid z| * |decode p d-D| ≤ 8*(2:ℝ)^q*(scale p:ℝ)⁻¹ := by
    have H := mul_le_mul hX hd (abs_nonneg _) (by positivity)
    linarith
  have h1 : (1:ℝ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hε : 0 ≤ (scale p:ℝ)⁻¹ := by have H := scale_pos p; positivity
  have hQ := mul_le_mul_of_nonneg_right h1 hε
  refine ⟨hl,hd',hd,?_,by linarith⟩
  let A := decode p (encode p (9/10))
  have EA : A ≤ 9/10 ∧ 9/10-A < (scale p:ℝ)⁻¹ := decoded_encode_error p _
  have hA : 0 ≤ A := by linarith [EA.2]
  change |decode p (clip (-encode p (9/10)) (encode p (9/10)) (ratio p xW (2*d)))| ≤ _
  rw [decode_clip,decode_neg]
  change |max (-A) (min A (decode p (ratio p xW (2*d))))| ≤ _
  apply abs_le.mpr
  exact ⟨(neg_le_neg EA.1).trans (le_max_left _ _),
    (max_le (by linarith) (min_le_left _ _)).trans EA.1⟩

end HermiteIntegerEvaluator


open Section5Verified.HermiteProposal Aux_w_53_hermite
open scoped BigOperators
set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem realLowCoefficient_length (q p N K k : ℕ) (γ : ℝ) :
    ((constants q p N K γ).lowCoefficients k).length = k+1 := by
  simp [constants, Polynomial.natDegree_hermite]

theorem realLowCoefficient_encoded (q p N K k j : ℕ) (γ : ℝ) (hj : j < k+1) :
    ((constants q p N K γ).lowCoefficients k).getD j 0 =
      encode p (realLowCoefficient k j) := by
  have H (f : Fin (k+1) → ℤ) : (List.ofFn f).getD j 0 = f ⟨j,hj⟩ := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hj]
    rfl
  simp only [constants, Polynomial.natDegree_hermite]
  rw [H]
  rfl

theorem realLowCoefficient_outside (q p N K k j : ℕ) (γ : ℝ) (hj : k+1 ≤ j) :
    ((constants q p N K γ).lowCoefficients k).getD j 0 = 0 := by
  have H : ((constants q p N K γ).lowCoefficients k).length ≤ j := by
    rwa [realLowCoefficient_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none H]
  rfl

theorem low_hermite_wave_formula (k : ℕ) (u : ℝ) :
    section5_hermite_wave k (2*Real.sqrt (bulkLambda k)*u) =
      (∑ j ∈ Finset.range (k+1), realLowCoefficient k j * u^j) *
        Real.exp (-(bulkLambda k*u^2)) := by
  let d := Real.sqrt (bulkLambda k)
  let x := 2*d*u
  have hp : 0 ≤ bulkLambda k := by unfold bulkLambda; positivity
  have he : -(x^2/2) = 2*(-(bulkLambda k*u^2)) := by
    dsimp [x]
    rw [mul_pow,mul_pow,show d^2 = bulkLambda k from Real.sq_sqrt hp]
    ring
  have hExp : Real.sqrt (Real.exp (-(x^2/2))) = Real.exp (-(bulkLambda k*u^2)) := by
    rw [he, two_mul, Real.exp_add, ← pow_two, Real.sqrt_sq (Real.exp_pos _).le]
  have hGaussian : Real.sqrt (phi x) =
      (Real.sqrt (Real.sqrt (2*Real.pi)))⁻¹ * Real.exp (-(bulkLambda k*u^2)) := by
    rw [phi_def,Real.sqrt_mul (by positivity),Real.sqrt_inv,hExp]
  have hPoly : Hpoly k x = ∑ j ∈ Finset.range (k+1),
      ((Polynomial.hermite k).coeff j:ℤ)*(2*d)^j*u^j := by
    unfold Hpoly
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,Polynomial.natDegree_hermite]
    apply Finset.sum_congr rfl
    intro j hj
    change ((Polynomial.hermite k).coeff j:ℝ)*x^j = _
    rw [show x^j = (2*d)^j*u^j from mul_pow _ _ _]
    ring
  change section5_hermite_wave k x = _
  rw [section5_hermite_wave,hGaussian,h1D,hPoly]
  have H : (∑ j ∈ Finset.range (k+1), realLowCoefficient k j * u^j) =
      lowNormalization k * (∑ j ∈ Finset.range (k+1),
        ((Polynomial.hermite k).coeff j:ℤ)*(2*d)^j*u^j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold realLowCoefficient d
    ring
  rw [H]
  unfold lowNormalization
  ring

end HermiteIntegerEvaluator


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal

set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem hermite_degree_width (q k : ℕ) (hq : 4 ≤ q) (hk : k+1 ≤ 2^(q-4)) :
    (q+(k+1).log2)/2+2 ≤ q := by
  have H := Nat.pow_log_le_self 2 (show k+1 ≠ 0 by omega)
  rw [← Nat.log2_eq_log_two] at H
  have H' := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (H.trans hk)
  omega

theorem packet_scale_bound (q w : ℕ) (hw : w ≤ q) (γ : ℝ) (hγ : 0 ≤ γ) :
    |γ*Real.sqrt ((2:ℝ)^w*gridSpacing (2^q))| ≤ 2*γ*(2:ℝ)^q := by
  have hQ : 1 ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  have hc : (2:ℝ)^w ≤ (2:ℝ)^q := pow_le_pow_right₀ (by norm_num) hw
  have hG : gridSpacing (2^q) ≤ 4 := by
    unfold gridSpacing
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (div_le_self (by positivity) hQ).trans (by linarith [Real.pi_lt_four])
  have hs : Real.sqrt ((2:ℝ)^w*gridSpacing (2^q)) ≤ 2*(2:ℝ)^q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have H := mul_le_mul hc hG (Real.sqrt_nonneg _) (by positivity)
    have J := mul_le_mul_of_nonneg_right hQ (show 0 ≤ (2:ℝ)^q by positivity)
    nlinarith
  rw [abs_mul,abs_of_nonneg hγ,abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [mul_assoc,mul_left_comm γ] using mul_le_mul_of_nonneg_left hs hγ

theorem normalized_bulk_angle_abs (u : ℝ) (hu : |u| ≤ 9/10) :
    |u*Real.sqrt (1-u^2)+Real.arcsin u| ≤ 3 := by
  have hG : |Real.sqrt (1-u^2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg u])
  have hA : |Real.arcsin u| ≤ 2 := by
    apply abs_le.mpr
    exact ⟨by linarith [Real.neg_pi_div_two_le_arcsin u, Real.pi_lt_four],
      by linarith [Real.arcsin_le_pi_div_two u, Real.pi_lt_four]⟩
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have H := mul_le_mul hu hG (abs_nonneg _) (by norm_num)
  linarith

theorem normalized_bulk_quotient_abs (k : ℕ) (lam D u : ℝ) (hD : 1/2 ≤ D) (hu : |u| ≤ 9/10) :
    |parityTrig k (lam*(u*Real.sqrt (1-u^2)+Real.arcsin u))/Real.sqrt (D*Real.sqrt (1-u^2))| ≤ 3 := by
  let G := Real.sqrt (1-u^2)
  have hG : 2/5 ≤ G := by
    have H : u^2 ≤ (9/10:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hS : 1/3 ≤ Real.sqrt (D*G) := by
    have H := mul_le_mul hD hG (by norm_num) (by linarith)
    exact Real.le_sqrt_of_sq_le (by linarith)
  have HS : 0 < Real.sqrt (D*G) := by linarith
  rw [abs_div,abs_of_pos HS]
  apply (div_le_iff₀ HS).mpr
  have H (x : ℝ) : |parityTrig k x| ≤ 1 := by
    unfold parityTrig
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    split_ifs
    · exact Real.abs_cos_le_one x
    · exact Real.abs_sin_le_one x
  exact (H _).trans (by linarith)

end HermiteIntegerEvaluator

namespace HermiteIntegerEvaluator
theorem finite_low_coefficient_sum (K : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k < K,
      ((List.ofFn (fun j : Fin (k+1) => realLowCoefficient k j.val)).map abs).sum ≤ R := by
  let f (k : ℕ) := ((List.ofFn (fun j : Fin (k+1) => realLowCoefficient k j.val)).map abs).sum
  have H (k : ℕ) : 0 ≤ f k := by
    unfold f
    exact List.sum_nonneg (by intro a ha; exact (List.mem_map.mp ha).choose_spec.2 ▸ abs_nonneg _)
  refine ⟨∑ k ∈ Finset.range K, f k,Finset.sum_nonneg (fun _ _ => H _),?_⟩
  intro k hk
  exact Finset.single_le_sum (f := f) (fun _ _ => H _) (Finset.mem_range.mpr hk)

end HermiteIntegerEvaluator



open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal

set_option autoImplicit false
set_option maxHeartbeats 1500000

open QuantumLTF.Membership.Supplement
namespace HermiteIntegerEvaluator

theorem uniform_raw_amplitude_error (K q p L N k : ℕ) (γ C : ℝ) (z : Qubits q)
    (hq : 4 ≤ q) (hk : k+1 ≤ 2^(q-4)) (hp : 1 ≤ p)
    (hε : (scale p:ℝ)⁻¹ ≤ 1/100)
    (hL : (2:ℝ)*(K+1) ≤ L) (hL' : 8 ≤ L) (hγ : 0 ≤ γ)
    (hC : 1 ≤ C) (hK : (K:ℝ)+1 ≤ C) (hγC : γ ≤ C)
    (hCE : Real.exp ((K:ℝ)+1) ≤ C) (hCE' : Real.exp 4 ≤ C)
    (hCT : factorialCoeff ((K:ℝ)+1) L ≤ C) (hCT' : factorialCoeff 4 L ≤ C)
    (hCoeff : ∀ j < K,
      ((List.ofFn (fun i : Fin (j+1) => realLowCoefficient j i.val)).map abs).sum ≤ C) :
    let n := L+N
    let ε := (scale p:ℝ)⁻¹
    let Z := (2:ℝ)^q
    let U := Z^2*((n:ℝ)+1)^2*ε
    let V := 10*Z*(81/100:ℝ)^n
    let τ := (1/2:ℝ)^N
    let eF := 6000*C^3*U+6*C^2*τ+6*V
    let ew := 18200*Z*ε
    let w := (q+(k+1).log2)/2+2
    30*C^2*U+2*C*τ ≤ 1 →
    |decode p (raw K q p (constants q p n K γ) k (bitsValue z)) -
      Real.sqrt (((2:ℝ)^w)*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z))| ≤
      ε+(2*C*Z+ε)*(ε+(1+ew)*eF+3*C*ew)+3*C*ε := by
  intro n ε Z U V τ eF ew w hE
  let A := constants q p n K γ
  let lam := (2*(k:ℤ)+1)*(scale p/2)
  let d := squareRoot p lam
  let xW := ((bitsValue z:ℤ)-(2^(q-1):ℕ))*A.gridStep
  let u := clip (-A.boundU) A.boundU (ratio p xW (2*d))
  let D := Real.sqrt (bulkLambda k)
  let X := clippedU (scalarGrid z/(2*D))
  let G := Real.sqrt (1-X^2)
  let Δ := |decode p u-X|
  let g := squareRoot p (scale p-square p u)
  let t := ratio p u (scale p+g)
  let θ := multiply p lam (multiply p u g+2*arctanWord p A t)
  let ideal := bulkLambda k*(X*G+Real.arcsin X)
  let F := if k<K then section5_hermite_wave k (2*D*X) else parityTrig k ideal/Real.sqrt (D*G)
  let f := if k<K then
    multiply p (horner p u (A.lowCoefficients k))
      (horner p (-(multiply p lam (square p u))/A.lowExpScale) A.expCoefficients)
    else ratio p (signedTrig p A k θ) (squareRoot p (multiply p d g))
  have he : 0 ≤ ε := by have H := scale_pos p; dsimp [ε]; positivity
  have he₁ : ε ≤ 1 := hε.trans (by norm_num)
  have hZ : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hZ₀ : 0 ≤ Z := by linarith
  have hC₀ : 0 ≤ C := by linarith
  have hU₀ : 0 ≤ U := by unfold U; positivity
  have hV₀ : 0 ≤ V := by unfold V; positivity
  have hτ : 0 ≤ τ := by unfold τ; positivity
  obtain ⟨hl,hd,hdErr,hu,hDelta⟩ := decoded_clipped_tag q p k z hp hε
  change |decode p u-X| ≤ 12*Z*ε at hDelta
  have hX : |X| ≤ 9/10 := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hD₀ : 1/2 ≤ D := Real.le_sqrt_of_sq_le (by unfold bulkLambda; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hμ : decode p lam = bulkLambda k := exact_degree_lambda p k hp
  have hμ₀ : 0 ≤ decode p lam := by rw [hμ]; unfold bulkLambda; positivity
  have hμZ : decode p lam ≤ Z := by
    rw [hμ]
    have H : ((k:ℝ)+1) ≤ (2:ℝ)^(q-4) := by exact_mod_cast hk
    have H' : (2:ℝ)^(q-4) ≤ Z := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold bulkLambda
    linarith
  have hDZ : D ≤ Z := by
    apply Real.sqrt_le_iff.mpr
    rw [hμ] at hμZ
    exact ⟨hZ₀,hμZ.trans (by nlinarith)⟩
  have hdZ : |decode p d| ≤ 2*Z := by
    rw [abs_of_nonneg (by linarith [hd])]
    linarith [(abs_le.mp hdErr).2]
  have hFabs : |F| ≤ 3*C := by
    by_cases h : k<K
    · unfold F
      rw [if_pos h,low_hermite_wave_formula,abs_mul,abs_of_pos (Real.exp_pos _)]
      let coeff : List ℝ := List.ofFn (fun i : Fin (k+1) => realLowCoefficient k i.val)
      have HS : realHorner X coeff =
          ∑ i ∈ Finset.range (k+1), realLowCoefficient k i*X^i := by
        unfold coeff
        rw [realHorner_coefficients]
        exact Fin.sum_univ_eq_sum_range (fun j => realLowCoefficient k j*X^j) _
      have HP := (abs_realHorner X (hX.trans (by norm_num)) coeff).trans (hCoeff k h)
      rw [HS] at HP
      have E : Real.exp (-(bulkLambda k*X^2)) ≤ 1 := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (by unfold bulkLambda; positivity) (sq_nonneg _)))
      have H := mul_le_mul HP E (Real.exp_pos _).le hC₀
      linarith
    · unfold F
      rw [if_neg h]
      exact (normalized_bulk_quotient_abs k (bulkLambda k) D X hD₀ hX).trans (by linarith)
  have hC2 : C ≤ C^2 := by nlinarith
  have hC3 : C ≤ C^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hC2 hC₀]
  have hBody : |decode p f-F| ≤ eF := by
    by_cases h : k<K
    · have H := qht_fixed_point_low_branch_accuracy q p L N K k γ lam u X C Z hl hμ h hu hX hL hε
        hC hK hZ hCE hCT (hCoeff k h) hDelta hE
      unfold f F
      rw [if_pos h,if_pos h]
      refine H.trans ?_
      unfold eF
      nlinarith only [hV₀, mul_nonneg (show 0 ≤ C^3 by positivity) hU₀,
        mul_nonneg (sq_nonneg C) hτ]
    · have H := qht_fixed_point_high_branch_accuracy q p L N K k γ lam d u D X C Z hD₀ hd hdZ hu hX hμ₀ hμZ hZ
        hC hCE' hCT' hL' hε hDelta hdErr
      rw [hμ] at H
      unfold f F
      rw [if_neg h,if_neg h]
      refine H.trans ?_
      dsimp only [eF]
      nlinarith only [mul_le_mul_of_nonneg_right hC2 hτ, mul_le_mul_of_nonneg_right hC3 hU₀]
  have hRaw := raw_amplitude_error_of_body K q p A k γ z (fun _ => rfl)
    (3*C) eF (hu.trans (by norm_num)) hFabs hBody
  have hAS := packet_scale_bound q w (hermite_degree_width q k hq hk) γ hγ
  have hA : |γ*Real.sqrt ((2:ℝ)^w*gridSpacing (2^q))| ≤ 2*C*Z :=
    hAS.trans (by nlinarith [mul_le_mul_of_nonneg_right hγC hZ₀])
  have hEW : 909*ε+1440*Δ ≤ ew := by
    have H := mul_le_mul_of_nonneg_right hZ he
    unfold ew
    nlinarith
  refine hRaw.trans ?_
  gcongr

end HermiteIntegerEvaluator


set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem oscillator_uniform_raw_budget (Z n ε τ ρ C : ℝ)
    (hZ : 1 ≤ Z) (hn : 0 ≤ n) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (ht : 0 ≤ τ) (hρ : 0 ≤ ρ)
    (hC : 1 ≤ C) :
    let U := Z^2*(n+1)^2*ε
    let V := 10*Z*ρ
    let ew := 18200*Z*ε
    let eF := 6000*C^3*U+6*C^2*τ+6*V
    let main := 300000*C^4*Z^3*(n+1)^2*ε
    let tail₁ := 400*C^3*Z^3*τ
    let tail₂ := 400*C^3*Z^3*ρ
    main ≤ 1 →
    (30*C^2*U+2*C*τ ≤ main+tail₁) ∧ ew ≤ 1 ∧
    ε+(2*C*Z+ε)*(ε+(1+ew)*eF+3*C*ew)+3*C*ε ≤ main+tail₁+tail₂ := by
  intro U V ew eF main tail₁ tail₂ hMain
  have hC₀ : 0 ≤ C := by linarith
  have hZ₀ : 0 ≤ Z := by linarith
  have hU₀ : 0 ≤ U := by unfold U; positivity
  have hV₀ : 0 ≤ V := by unfold V; positivity
  have heF₀ : 0 ≤ eF := by unfold eF; positivity
  have hew₀ : 0 ≤ ew := by unfold ew; positivity
  have hN : 1 ≤ (n+1)^2 := by nlinarith
  have hZ₂ : 1 ≤ Z^2 := by nlinarith
  have hCZ : 1 ≤ C*Z := by nlinarith [mul_nonneg (show 0 ≤ C-1 by linarith) (show 0 ≤ Z-1 by linarith)]
  have hZ23 : Z^2 ≤ Z^3 := by nlinarith [mul_le_mul_of_nonneg_right hZ (sq_nonneg Z)]
  have hC2 : C ≤ C^2 := by nlinarith
  have hC3 : C^2 ≤ C^3 := by nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg C)]
  have hC4 : C^3 ≤ C^4 := by nlinarith [mul_le_mul_of_nonneg_right hC (show 0 ≤ C^3 by positivity)]
  have hZU : Z*ε ≤ U := by
    have H : Z ≤ Z^2 := by nlinarith
    unfold U
    calc
      _ = Z*1*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul H hN zero_le_one (sq_nonneg _)) he
  have hE : ε ≤ U := (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ he : ε ≤ Z*ε).trans hZU
  have hUmain : 18200*U ≤ main := by
    unfold main U
    have H : 18200*Z^2 ≤ 300000*C^4*Z^3 := by
      have HC : 1 ≤ C^4 := one_le_pow₀ hC
      exact (mul_le_mul (by linarith : (18200:ℝ) ≤ 300000*C^4) hZ23 (sq_nonneg _) (by positivity))
    calc
      _ = (18200*Z^2)*(n+1)^2*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (sq_nonneg _)) he
  have hew₁ : ew ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left hZU (show (0:ℝ) ≤ 18200 by norm_num)
    calc
      ew = 18200*(Z*ε) := by unfold ew; ring
      _ ≤ _ := H.trans (hUmain.trans hMain)
  have heCoeff : 2*C*Z+ε ≤ 3*C*Z := by linarith
  have hTail₁ : 2*C*τ ≤ tail₁ := by
    have H : C ≤ C^3*Z^3 := by
      have J := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hZ) (show 0 ≤ C^3 by positivity)
      linarith [hC2.trans hC3]
    unfold tail₁
    nlinarith only [mul_le_mul_of_nonneg_right H ht,mul_nonneg (show 0 ≤ C^3*Z^3 by positivity) ht]
  have hMain₁ : 30*C^2*U ≤ main := by
    have HC : C^2 ≤ C^4 := hC3.trans hC4
    have H : 30*C^2 ≤ 300000*C^4 := by nlinarith
    unfold main U
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul H hZ23 (sq_nonneg _) (by positivity))
      (show 0 ≤ (n+1)^2*ε by positivity)]
  refine ⟨add_le_add hMain₁ hTail₁,hew₁,?_⟩
  have e0 : ε+(1+ew)*eF+3*C*ew ≤ 2*eF+(1+54600*C)*U := by
    have H := mul_le_mul_of_nonneg_right (show 1+ew ≤ 2 by linarith) heF₀
    have J := mul_le_mul_of_nonneg_left hZU (show 0 ≤ 54600*C by positivity)
    unfold ew at H ⊢
    nlinarith only [H,J,hE]
  have in0 : 0 ≤ ε+(1+ew)*eF+3*C*ew := by positivity
  have E := mul_le_mul heCoeff e0 in0 (show 0 ≤ 3*C*Z by positivity)
  have E' : ε+(2*C*Z+ε)*(ε+(1+ew)*eF+3*C*ew)+3*C*ε ≤
      (1+3*C)*U+3*C*Z*(2*eF+(1+54600*C)*U) := by
    have H := mul_le_mul_of_nonneg_left hE (show 0 ≤ 3*C by positivity)
    linarith
  apply E'.trans
  unfold eF V
  have hMC : (1+3*C)*U+3*C*Z*(12000*C^3*U+(1+54600*C)*U) ≤ main := by
    have H : 1 ≤ C^4*Z := by
      have J := mul_le_mul (one_le_pow₀ (n := 4) hC) hZ zero_le_one (by positivity)
      nlinarith
    have H1 : C ≤ C^4*Z := by
      have J := mul_le_mul_of_nonneg_left hZ (show 0 ≤ C^4 by positivity)
      nlinarith [hC2,hC3,hC4]
    have H2 := mul_le_mul_of_nonneg_right (hC2.trans (hC3.trans hC4)) hZ₀
    have H3 := mul_le_mul_of_nonneg_right (hC2.trans hC3) hZ₀
    have H4 := mul_le_mul_of_nonneg_right H hU₀
    have H5 := mul_le_mul_of_nonneg_right H1 hU₀
    have H6 := mul_le_mul_of_nonneg_right H2 hU₀
    have H7 := mul_le_mul_of_nonneg_right H3 hU₀
    have EW : main = 300000*(C^4*Z*U) := by unfold main U; ring
    rw [EW]
    nlinarith only [H4,H5,H6,H7,mul_nonneg (show 0 ≤ C^4*Z by positivity) hU₀,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC3.trans hC4) hZ₀) hU₀,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC2.trans (hC3.trans hC4)) hZ₀) hU₀,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC2.trans (hC3.trans hC4)) hZ₀) hU₀]
  have hT1 : 36*C^3*Z*τ ≤ tail₁ := by
    have J : Z ≤ Z^3 := by nlinarith [hZ23,show Z ≤ Z^2 by nlinarith]
    have HH := mul_le_mul_of_nonneg_left J (show 0 ≤ C^3*τ by positivity)
    unfold tail₁
    nlinarith only [HH,mul_nonneg (show 0 ≤ C^3*Z^3 by positivity) ht]
  have hT2 : 360*C*Z^2*ρ ≤ tail₂ := by
    have H := mul_le_mul (hC2.trans hC3) hZ23 (sq_nonneg _) (show 0 ≤ C^3 by positivity)
    have J := mul_le_mul_of_nonneg_right H hρ
    unfold tail₂
    nlinarith only [J,mul_nonneg (show 0 ≤ C^3*Z^3 by positivity) hρ]
  nlinarith only [hMC,hT1,hT2]

set_option autoImplicit false

theorem oscillator_exponential_precision_choice (B ε : ℝ) (hε : 0 < ε) (d k : ℕ) :
    ∃ c : ℕ, ∀ q : ℕ, 1 ≤ q →
      B*((q:ℝ)+1)^k*(2:ℝ)^(d*q)*((2:ℝ)^((d+k+1)*q+c))⁻¹ ≤ ε*((2:ℝ)^q)⁻¹ := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (B/ε) (show (1:ℝ) < 2 by norm_num)
  refine ⟨c,fun q hq => ?_⟩
  have Hc : B ≤ ε*(2:ℝ)^c := by
    have H := (div_lt_iff₀ hε).mp hc
    linarith
  have Hq : (q:ℝ)+1 ≤ (2:ℝ)^q := by
    clear hq
    induction q with
    | zero => norm_num
    | succ q ih =>
        rw [pow_succ]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) q]
  have Hk : ((q:ℝ)+1)^k ≤ (2:ℝ)^(k*q) := by
    rw [mul_comm k q,pow_mul]
    exact pow_le_pow_left₀ (by positivity) Hq k
  have hPow (q' : ℕ) : 0 < (2:ℝ)^q' := by positivity
  have H := mul_le_mul Hc Hk (by positivity) (by positivity)
  have he : (2:ℝ)^((d+k+1)*q+c) =
      (2:ℝ)^(d*q)*(2:ℝ)^(k*q)*(2:ℝ)^q*(2:ℝ)^c := by
    rw [Nat.add_mul,Nat.add_mul,one_mul,pow_add,pow_add,pow_add]
  rw [← div_eq_mul_inv,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (hPow _) (hPow q)).mpr
  rw [he]
  calc
    _ = ((2:ℝ)^(d*q)*(2:ℝ)^q)*(B*((q:ℝ)+1)^k) := by ring
    _ ≤ ((2:ℝ)^(d*q)*(2:ℝ)^q)*(ε*(2:ℝ)^c*(2:ℝ)^(k*q)) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by ring

theorem oscillator_arctan_geometric_precision (n : ℕ) :
    (81/100:ℝ)^(4*n) ≤ (1/2:ℝ)^n := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem oscillator_split_precision (B ε : ℝ) (hε : 0 < ε) (d k : ℕ) :
    ∃ a b c e : ℕ, ∀ q : ℕ, 1 ≤ q →
      let N := 4*(a*q+b)
      let p := c*q+e
      2 ≤ N ∧ 2 ≤ p ∧
        B*((q:ℝ)+1)^k*(2:ℝ)^(d*q)*(81/100:ℝ)^N ≤ ε*((2:ℝ)^q)⁻¹ ∧
        B*((q:ℝ)+1)^k*(2:ℝ)^(d*q)*((2:ℝ)^p)⁻¹ ≤ ε*((2:ℝ)^q)⁻¹ := by
  let A := d+k+2
  obtain ⟨b,hb⟩ := oscillator_exponential_precision_choice (max B 0) ε hε d k
  refine ⟨A,b,A,b,fun q hq => ?_⟩
  intro N p
  have hA : 2 ≤ A := by dsimp [A]; omega
  have hN : 2 ≤ N := by
    have H := Nat.mul_le_mul hA hq
    unfold N
    omega
  have hp : 2 ≤ p := by
    have H := Nat.mul_le_mul hA hq
    unfold p
    omega
  have H : ((2:ℝ)^p)⁻¹ ≤ ((2:ℝ)^((d+k+1)*q+b))⁻¹ := by
    apply inv_le_inv₀ (by positivity) (by positivity) |>.mpr
    apply pow_le_pow_right₀ (by norm_num)
    have hh : d+k+1 ≤ A := by dsimp [A]; omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_right q hh) _
  have K : 0 ≤ max B 0*((q:ℝ)+1)^k*(2:ℝ)^(d*q) := by positivity
  have HB : B*((q:ℝ)+1)^k*(2:ℝ)^(d*q) ≤
      max B 0*((q:ℝ)+1)^k*(2:ℝ)^(d*q) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  refine ⟨hN,hp,?_,?_⟩
  · have L := oscillator_arctan_geometric_precision p
    have W : (1/2:ℝ)^p = ((2:ℝ)^p)⁻¹ := by simp [one_div,inv_pow]
    change (81/100:ℝ)^N ≤ _ at L
    rw [W] at L
    exact (mul_le_mul HB L (by positivity) K).trans
      ((mul_le_mul_of_nonneg_left H K).trans (hb q hq))
  · exact (mul_le_mul HB H (by positivity) K).trans (hb q hq)


set_option autoImplicit false

theorem oscillator_affine_taylor_budget
    (C T η : ℝ) (hη : 0 < η) (s d L : ℕ) :
    ∃ (a b c e F : ℕ), ∀ q : ℕ, 1 ≤ q →
      let h := a*q+b
      let n := L+4*h
      let p := c*q+e
      2 ≤ p ∧ n ≤ F*(q+1) ∧
        C*(2:ℝ)^(s*q)*((n:ℝ)+1)^d*((2:ℝ)^p)⁻¹ ≤ η*((2:ℝ)^q)⁻¹ ∧
        T*(2:ℝ)^(s*q)*(81/100:ℝ)^n ≤ η*((2:ℝ)^q)⁻¹ ∧
        T*(2:ℝ)^(s*q)*(1/2:ℝ)^(4*h) ≤ η*((2:ℝ)^q)⁻¹ := by
  obtain ⟨b,hb⟩ := oscillator_exponential_precision_choice (max T 0) η hη s 0
  let a := s+1
  let F := L+4*(a+b)
  obtain ⟨e,he⟩ := oscillator_exponential_precision_choice
    (max C 0*((F:ℝ)+1)^d) η hη s d
  let c := s+d+2
  refine ⟨a,b,c,e,F,fun q hq => ?_⟩
  intro h n p
  have E : n = L+4*(a*q+b) := rfl
  have hN : n ≤ F*(q+1) := by
    rw [E]
    unfold F
    have H := Nat.mul_le_mul_right (q+1) (show a ≤ a+b by omega)
    have J := Nat.mul_le_mul_right (q+1) (show b ≤ a+b by omega)
    nlinarith
  have hP : 2 ≤ p := by
    have H : 2 ≤ c := by unfold c; omega
    have J := Nat.mul_le_mul H hq
    unfold p
    omega
  have HN : (n:ℝ)+1 ≤ ((F:ℝ)+1)*((q:ℝ)+1) := by
    have H : (n:ℝ) ≤ (F:ℝ)*((q:ℝ)+1) := by exact_mod_cast hN
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have Hpow := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity) HN d
  rw [mul_pow] at Hpow
  have HP : ((2:ℝ)^p)⁻¹ ≤ ((2:ℝ)^((s+d+1)*q+e))⁻¹ := by
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact pow_le_pow_right₀ (by norm_num) (by unfold p c; nlinarith)
  have hc : C*(2:ℝ)^(s*q) ≤ max C 0*(2:ℝ)^(s*q) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have Hmain := mul_le_mul (mul_le_mul hc Hpow (by positivity) (by positivity)) HP
    (by positivity) (by positivity)
  have HR : (81/100:ℝ)^n ≤ ((2:ℝ)^h)⁻¹ := by
    have HH : (81/100:ℝ)^n ≤ (81/100:ℝ)^(4*h) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold n; omega)
    exact HH.trans (by simpa only [one_div, inv_pow] using oscillator_arctan_geometric_precision h)
  have HT : (1/2:ℝ)^(4*h) ≤ ((2:ℝ)^h)⁻¹ := by
    have HH : (1/2:ℝ)^(4*h) ≤ (1/2:ℝ)^h :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa only [one_div, inv_pow] using HH
  have HTc : T*(2:ℝ)^(s*q) ≤ max T 0*(2:ℝ)^(s*q) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨hP,hN,Hmain.trans ?_,?_,?_⟩
  · have H := he q hq
    calc
      _ = max C 0*((F:ℝ)+1)^d*((q:ℝ)+1)^d*(2:ℝ)^(s*q)*
          ((2:ℝ)^((s+d+1)*q+e))⁻¹ := by ring
      _ ≤ _ := H
  · exact (mul_le_mul HTc HR (by positivity) (by positivity)).trans (by simpa [h,a] using hb q hq)
  · exact (mul_le_mul HTc HT (by positivity) (by positivity)).trans (by simpa [h,a] using hb q hq)


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
set_option autoImplicit false
set_option maxHeartbeats 850000

def bucketBits (q k : ℕ) : ℕ := (q+(k+1).log2)/2+2

private def bucketHalf (q k : ℕ) : ℕ := 2^(bucketBits q k-1)

private def inCenteredBucket (q k : ℕ) (z : Qubits q) : Prop :=
  2^(q-1) ≤ bitsValue z+bucketHalf q k ∧ bitsValue z < 2^(q-1)+bucketHalf q k

private theorem bucket_size (q k : ℕ) (hq : 4 ≤ q) (hk : k+1 ≤ 2^(q-4)) :
    2 ≤ bucketBits q k ∧ bucketBits q k ≤ q := by
  have H := Nat.pow_log_le_self 2 (show k+1 ≠ 0 by omega)
  rw [← Nat.log2_eq_log_two] at H
  have H' := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (H.trans hk)
  unfold bucketBits
  omega

private theorem bucket_radius (q k : ℕ) :
    let h := (bucketHalf q k : ℝ)
    let Δ := gridSpacing (2^q)
    (9/5)*Real.sqrt (bulkLambda k) ≤ h*Δ ∧
      (h*Δ)^2 ≤ 16*Real.pi*((k:ℝ)+1) := by
  intro h Δ
  let l := (k+1).log2
  let M := (2:ℝ)^q
  have hm : 0 < M := by dsimp [M]; positivity
  have hD : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hh : 0 < h := by unfold h bucketHalf; positivity
  have hn : (0:ℝ) ≤ k := by positivity
  have Hlog : (2:ℝ)^l ≤ (k:ℝ)+1 := by
    have H := Nat.pow_log_le_self 2 (show k+1 ≠ 0 by omega)
    rw [← Nat.log2_eq_log_two] at H
    exact_mod_cast H
  have Hlog' : (k:ℝ)+1 ≤ 2*(2:ℝ)^l := by
    have H := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le
    rw [← Nat.log2_eq_log_two,pow_succ,mul_comm] at H
    exact_mod_cast H
  have hw₁ : q+l+1 ≤ 2*(bucketBits q k-1) := by unfold bucketBits l; omega
  have hw₂ : 2*(bucketBits q k-1) ≤ q+l+2 := by unfold bucketBits l; omega
  have hsq : h^2 = (2:ℝ)^(2*(bucketBits q k-1)) := by
    unfold h bucketHalf
    push_cast
    rw [← pow_mul,mul_comm]
  have hΔsq : Δ^2 = 4*Real.pi/M := by
    unfold Δ gridSpacing M
    push_cast
    rw [Real.sq_sqrt (by positivity)]
  have h₁ : M*(2:ℝ)^l*2 ≤ h^2 := by
    rw [hsq,← pow_add,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hw₁
  have h₂ : h^2 ≤ M*(2:ℝ)^l*4 := by
    rw [hsq,← pow_add,show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hw₂
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by unfold bulkLambda; positivity),hΔsq]
    have Hl := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 4*Real.pi/M by positivity)
    have hE : M*(2:ℝ)^l*2*(4*Real.pi/M) = (8*Real.pi)*(2:ℝ)^l := by field_simp [hm.ne']; ring
    rw [hE] at Hl
    have HE := mul_le_mul_of_nonneg_left Hlog' (show 0 ≤ 4*Real.pi by positivity)
    have HP : (81/25:ℝ)*bulkLambda k ≤ 4*Real.pi*((k:ℝ)+1) := by
      unfold bulkLambda
      nlinarith [Real.pi_gt_three,mul_nonneg (show 0 ≤ Real.pi-3 by linarith [Real.pi_gt_three]) hn]
    norm_num
    exact HP.trans (HE.trans (by convert Hl using 1 <;> ring))
  · rw [mul_pow,hΔsq]
    have Hu := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 4*Real.pi/M by positivity)
    have E : M*(2:ℝ)^l*4*(4*Real.pi/M) = (16*Real.pi)*(2:ℝ)^l := by field_simp [hm.ne']; ring
    rw [E] at Hu
    exact Hu.trans (mul_le_mul_of_nonneg_left Hlog (by positivity))

private theorem bucket_covers_profile (q k K : ℕ) (z : Qubits q) (hz : ¬inCenteredBucket q k z) :
    bulkProfile K k (scalarGrid z) = 0 := by
  let h := (bucketHalf q k:ℝ)
  let Δ := gridSpacing (2^q)
  let j := (bitsValue z:ℝ)
  let m := ((2^(q-1):ℕ):ℝ)
  have d : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have H : h ≤ |j-m| := by
    by_cases H₀ : 2^(q-1) ≤ bitsValue z + bucketHalf q k
    · have h₁ : 2^(q-1)+bucketHalf q k ≤ bitsValue z :=
        le_of_not_gt (fun h => hz ⟨H₀,h⟩)
      have H' : m+h ≤ j := by dsimp [m,h,j]; exact_mod_cast h₁
      exact (by linarith : h ≤ j-m).trans (le_abs_self _)
    · have H' : j+h ≤ m := by
        dsimp [m,h,j]
        exact_mod_cast (show bitsValue z+bucketHalf q k ≤ 2^(q-1) by omega)
      exact (by linarith : h ≤ -(j-m)).trans (neg_le_abs _)
  have E : scalarGrid z = (j-m)*Δ := by
    unfold scalarGrid Δ gridSpacing j m
    push_cast
    rfl
  have H' : (9/5)*Real.sqrt (bulkLambda k) ≤ |scalarGrid z| := by
    rw [E,abs_mul,abs_of_pos d]
    exact (bucket_radius q k).1.trans (mul_le_mul_of_nonneg_right H d.le)
  unfold bulkProfile bulkWindow cutoff
  have hP : ramp ((scalarGrid z^2-((8/5)*Real.sqrt (bulkLambda k))^2)/
    (((9/5)*Real.sqrt (bulkLambda k))^2-((8/5)*Real.sqrt (bulkLambda k))^2)) = 1 := by
    have hr : 0 < Real.sqrt (bulkLambda k) := Real.sqrt_pos.mpr (by unfold bulkLambda; positivity)
    have Hsq := pow_le_pow_left₀ (show 0 ≤ (9/5)*Real.sqrt (bulkLambda k) by positivity) H' 2
    rw [sq_abs] at Hsq
    have H₁ : ((8/5)*Real.sqrt (bulkLambda k))^2 < ((9/5)*Real.sqrt (bulkLambda k))^2 := by
      gcongr <;> norm_num
    have u : 1 ≤ (scalarGrid z^2-((8/5)*Real.sqrt (bulkLambda k))^2)/
        (((9/5)*Real.sqrt (bulkLambda k))^2-((8/5)*Real.sqrt (bulkLambda k))^2) := by
      apply (le_div_iff₀ (sub_pos.mpr H₁)).mpr
      linarith
    have E (x : ℝ) (hx : 1 ≤ x) : ramp x = 1 := by
      simp only [ramp,posPow,if_pos (show 0 ≤ x by linarith),if_pos (show 0 ≤ x-1 by linarith)]
      ring
    exact E _ u
  rw [hP,sub_self,zero_mul]

theorem bucket_amplitude_bound (K q k : ℕ) (B : ℝ) (hB : 0 < B)
    (h : ∀ x, |bulkProfile K k x| ≤ B/Real.sqrt (Real.sqrt (bulkLambda k))) (x : ℝ) :
    |Real.sqrt (((2:ℝ)^(bucketBits q k))*gridSpacing (2^q))*bulkProfile K k x| ≤ 5*B := by
  let A := Real.sqrt (((2:ℝ)^(bucketBits q k))*gridSpacing (2^q))
  let r := Real.sqrt (Real.sqrt (bulkLambda k))
  have hr : 0 < r := by unfold r bulkLambda; positivity
  have HL : 0 < bulkLambda k := by unfold bulkLambda; positivity
  have hr₂ : r^2 = Real.sqrt (bulkLambda k) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hP : (2:ℝ)^(bucketBits q k) = 2*(bucketHalf q k:ℝ) := by
    unfold bucketHalf
    push_cast
    conv_lhs => rw [show bucketBits q k = (bucketBits q k-1)+1 by unfold bucketBits; omega]
    rw [pow_succ,mul_comm]
  have HA : A ≤ 5*r := by
    have H₀ : A^2 = ((2:ℝ)^(bucketBits q k))*gridSpacing (2^q) := Real.sq_sqrt (by
      have : 0 ≤ gridSpacing (2^q) := Real.sqrt_nonneg _
      positivity)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [H₀,mul_pow,hr₂,hP]
    apply (sq_le_sq₀ (by
      have : 0 ≤ gridSpacing (2^q) := Real.sqrt_nonneg _
      positivity) (by positivity)).mp
    have H := (bucket_radius q k).2
    have H' : ((2*(bucketHalf q k:ℝ))*gridSpacing (2^q))^2 = 4*((bucketHalf q k:ℝ)*gridSpacing (2^q))^2 := by ring
    rw [H',mul_pow (5^2:ℝ),Real.sq_sqrt HL.le]
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hn : 0 ≤ (k:ℝ) := by positivity
    unfold bulkLambda
    nlinarith [mul_le_mul_of_nonneg_right hpi (show 0 ≤ (k:ℝ)+1 by positivity)]
  change |A*bulkProfile K k x| ≤ _
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul HA (h x) (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hr.ne']; ring)


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal

set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem packet_target_half (K q k : ℕ) (B γ x : ℝ) (hB : 0 < B) (hγ : 0 ≤ γ)
    (hγB : γ ≤ 1/(10*B))
    (h : ∀ t, |bulkProfile K k t| ≤ B/Real.sqrt (Real.sqrt (bulkLambda k))) :
    |Real.sqrt (((2:ℝ)^((q+(k+1).log2)/2+2))*gridSpacing (2^q))*(γ*bulkProfile K k x)| ≤ 1/2 := by
  let a := Real.sqrt (((2:ℝ)^((q+(k+1).log2)/2+2))*gridSpacing (2^q))
  have H := bucket_amplitude_bound K q k B hB h x
  change |a*bulkProfile K k x| ≤ 5*B at H
  rw [show a*(γ*bulkProfile K k x) = γ*(a*bulkProfile K k x) by ring,abs_mul,abs_of_nonneg hγ]
  have J := mul_le_mul hγB H (abs_nonneg _) (by positivity)
  have E : 1/(10*B)*(5*B) = (1/2:ℝ) := by field_simp [hB.ne']; ring
  exact J.trans_eq E

theorem threshold_accuracy_of_raw (K q p : ℕ) (C : Constants) (k j : ℕ)
    (a E : ℝ) (hp : 2 ≤ p) (hAm : |a| ≤ 1/2)
    (hUnit : (scale p:ℝ)⁻¹ ≤ E/4)
    (hRaw : |decode p (raw K q p C k j)-a| ≤ min (1/4) (E/2)) :
    threshold K q p C k j ≤ 2^p ∧
      |2*(threshold K q p C k j:ℝ)/(2:ℝ)^p-1-a| ≤ E := by
  refine ⟨(threshold_range ..).le,?_⟩
  have H := threshold_value_error K q p C k j hp a hAm
    (hRaw.trans (min_le_left _ _))
  have HH := hRaw.trans (min_le_right _ _)
  have H' : (scale p:ℝ) = (2:ℝ)^p := by unfold scale; push_cast; rfl
  rw [← H']
  exact H.trans (by rw [div_eq_mul_inv]; linarith)

end HermiteIntegerEvaluator


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace HermiteIntegerEvaluator

end HermiteIntegerEvaluator
open HermiteIntegerEvaluator

theorem solution (K : ℕ) (B η γ : ℝ)
    (hB : 0 < B) (hη : 0 < η) (hγ : 0 < γ) (hγB : γ ≤ 1/(10*B))
    (hProfile : ∀ k x, |bulkProfile K k x| ≤ B/Real.sqrt (Real.sqrt (bulkLambda k))) :
    ∃ (L a b c e F : ℕ), ∀ q : ℕ, 4 ≤ q →
      let N := 4*(a*q+b)
      let n := L+N
      let p := c*q+e
      let C := constants q p n K γ
      2 ≤ p ∧ n ≤ F*(q+1) ∧ 8 ≤ n ∧ (scale p:ℝ)⁻¹ ≤ 1/100 ∧
        ∀ (k : ℕ) (z : Qubits q), k+1 ≤ 2^(q-4) →
          let w := (q+(k+1).log2)/2+2
          let T := threshold K q p C k (bitsValue z)
          T ≤ 2^p ∧
          |2*(T:ℝ)/(2:ℝ)^p-1-
              Real.sqrt ((2:ℝ)^w*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z))| ≤
             γ*η*((2:ℝ)^q)⁻¹ := by
  let L := max 8 (2*(K+1))
  have hL : (2:ℝ)*(K+1) ≤ L := by
    exact_mod_cast (show 2*(K+1) ≤ L from le_max_right _ _)
  have hL' : 8 ≤ L := le_max_left _ _
  obtain ⟨R,hR₀,hR⟩ := finite_low_coefficient_sum K
  let C := 1+((K:ℝ)+1)+γ+Real.exp ((K:ℝ)+1)+Real.exp 4+
    factorialCoeff ((K:ℝ)+1) L+factorialCoeff 4 L+R
  have H1 : 0 ≤ factorialCoeff ((K:ℝ)+1) L := by unfold factorialCoeff; positivity
  have H2 : 0 ≤ factorialCoeff 4 L := by unfold factorialCoeff; positivity
  have hC : 1 ≤ C := by unfold C; linarith [Real.exp_pos ((K:ℝ)+1), Real.exp_pos 4, Nat.cast_nonneg (α := ℝ) K]
  have hK : (K:ℝ)+1 ≤ C := by unfold C; linarith [Real.exp_pos ((K:ℝ)+1),Real.exp_pos 4]
  have hγC : γ ≤ C := by unfold C; linarith [Real.exp_pos ((K:ℝ)+1),Real.exp_pos 4]
  have hCE : Real.exp ((K:ℝ)+1) ≤ C := by unfold C; linarith [Real.exp_pos 4]
  have hCE' : Real.exp 4 ≤ C := by unfold C; linarith [Real.exp_pos ((K:ℝ)+1)]
  have hCT : factorialCoeff ((K:ℝ)+1) L ≤ C := by unfold C; linarith [Real.exp_pos ((K:ℝ)+1),Real.exp_pos 4]
  have hCT' : factorialCoeff 4 L ≤ C := by unfold C; linarith [Real.exp_pos ((K:ℝ)+1),Real.exp_pos 4]
  have hCR : R ≤ C := by unfold C; linarith [Real.exp_pos ((K:ℝ)+1),Real.exp_pos 4]
  let η₀ := min (γ*η/8) (1/100)
  have hη₀ : 0 < η₀ := by unfold η₀; positivity
  obtain ⟨a,b,c,e,F,hBudget⟩ := oscillator_affine_taylor_budget
    (300000*C^4) (400*C^3) η₀ hη₀ 3 2 L
  refine ⟨L,a,b,c,e,F,fun q hq => ?_⟩
  intro N n p P
  let Z := (2:ℝ)^q
  let ε := (scale p:ℝ)⁻¹
  let U := Z^2*((n:ℝ)+1)^2*ε
  let τ := (1/2:ℝ)^N
  let ρ := (81/100:ℝ)^n
  let main := 300000*C^4*Z^3*((n:ℝ)+1)^2*ε
  let tail₁ := 400*C^3*Z^3*τ
  let tail₂ := 400*C^3*Z^3*ρ
  have hScale : (scale p:ℝ) = (2:ℝ)^p := by unfold scale; push_cast; rfl
  have E : Z^3 = (2:ℝ)^(3*q) := by unfold Z; rw [← pow_mul,Nat.mul_comm]
  obtain ⟨hp,hN,hM,hρ,hτ⟩ := hBudget q (by omega)
  change 2 ≤ p at hp
  have hMain : main ≤ η₀*Z⁻¹ := by
    unfold main ε
    rw [hScale,E]
    exact hM
  have hT1 : tail₁ ≤ η₀*Z⁻¹ := by unfold tail₁ τ N; rw [E]; exact hτ
  have hT2 : tail₂ ≤ η₀*Z⁻¹ := by unfold tail₂ ρ; rw [E]; exact hρ
  have hZ : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hε₀ : 0 ≤ ε := by unfold ε; rw [hScale]; positivity
  have Hε : ε ≤ main := by
    unfold main
    have H3 : 1 ≤ Z^3 := one_le_pow₀ hZ
    have HC : 1 ≤ C^4 := one_le_pow₀ hC
    have Hn : 1 ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      _ = 1*1*1*ε := by ring
      _ ≤ _ := by
        have S : 1 ≤ 300000*C^4 := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul S H3 zero_le_one (by positivity)) Hn zero_le_one (by positivity)) hε₀
  have hηZ : η₀*Z⁻¹ ≤ 1/100 := by
    have H : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ
    calc
      _ ≤ (1/100)*1 := mul_le_mul (min_le_right _ _) H (by positivity) (by norm_num)
      _ = _ := by ring
  have hε : ε ≤ 1/100 := Hε.trans (hMain.trans hηZ)
  have HB := oscillator_uniform_raw_budget Z n ε τ ρ C hZ (by positivity) hε₀
    (hε.trans (by norm_num)) (by unfold τ; positivity) (by unfold ρ; positivity) hC
    (hMain.trans (hηZ.trans (by norm_num)))
  have hE : 30*C^2*U+2*C*τ ≤ 1 := HB.1.trans (by linarith [hMain.trans hηZ,hT1.trans hηZ])
  refine ⟨hp,hN,by unfold n; omega,hε,?_⟩
  intro k z hk
  let w := (q+(k+1).log2)/2+2
  let amp := Real.sqrt ((2:ℝ)^w*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z))
  have hAmp : |amp| ≤ 1/2 := packet_target_half K q k B γ (scalarGrid z) hB hγ.le hγB (hProfile k)
  have Hraw := uniform_raw_amplitude_error K q p L N k γ C z hq hk (by omega)
    hε hL hL' hγ.le hC hK hγC hCE hCE' hCT hCT' (fun j hj => (hR j hj).trans hCR) hE
  have Hbound : |decode p (raw K q p P k (bitsValue z))-amp| ≤ 3*(η₀*Z⁻¹) :=
    (Hraw.trans HB.2.2).trans (by linarith)
  have hηmul : η₀*Z⁻¹ ≤ (γ*η*Z⁻¹)/8 := by
    have H := mul_le_mul_of_nonneg_right (min_le_left (γ*η/8) (1/100)) (show 0 ≤ Z⁻¹ by positivity)
    linarith
  exact threshold_accuracy_of_raw K q p P k (bitsValue z) amp (γ*η*Z⁻¹) hp hAmp
    (by linarith [Hε.trans hMain]) (Hbound.trans (le_min (by linarith) (by linarith)))


