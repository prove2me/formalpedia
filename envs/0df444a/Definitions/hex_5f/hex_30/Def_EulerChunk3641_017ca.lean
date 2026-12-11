-- Prove2me | Definitions.hex_5f.hex_30.Def_EulerChunk3641_017ca
-- name    : EulerChunk3641_017ca
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:12:01.05038+00:00
-- url     : https://prove2.me/theorems/5f30ab03-13cd-55f5-ba5e-f9e9918eab4b
-- title:
--   EulerChunk3641_017ca
-- statement:
--   EulerChunk3641_017ca is a chunk of the Euler development, importing only the published server module Def_EulerChunk3641_017bb. It gives a fixed-radius estimate for each surviving grade of the literal packet residual. $$\|r_k\| \le C$$ Each surviving grade satisfies a fixed-radius bound. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017bb (job 76b01a1f PUBLISHED run448); body verbatim from canonical chunk_017ca modulo imports, all 105 canonical imports stripped including the trailing 017bb line.

import Definitions.hex_a3.hex_f3.Def_EulerChunk3641_017bb
section EulerChunkUnit

/-! Each surviving grade of the literal packet residual has a fixed-radius estimate. -/

noncomputable section

namespace EulerPacketCylinderField.PrefixBound

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerPacketShiftArithmetic EulerParameterWordGevrey

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile}
  {F : PrefixFields P T (N+1) a} {hT : 0 ≤ T}
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} (B : PrefixBound F hT S R)
  {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)

include B

theorem tail_grade_bound (hTime : 0 < T) (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hTime.le (F.corrector N (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a N).highPressure))
    (hCtB : (Ct.normalized hT (S.high N) (S.high_pos N)).WordBound 6 R 1 (highShift N))
    (hpB : (pressure.normalized hT (S.high N) (S.high_pos N)).WordBound 6 R 1 (highShift N))
    (ha : a 0=0) (hb : (a 1).mean=0) (n : ℕ) (hn : N+1 ≤ n) :
    (F.tailGradeField C hTime Ct hCt pressure ha n hn).WordBound 6 R
      ((1+18*((N+2 : ℕ) : ℝ)^2)*BC.termCost*S.H0^(2*n+2)) (110*(n+1)) := by
  have hc : (a 0).corrector=0 := by rw [ha]; rfl
  have hL := B.tail_linear_bound BC hTime hN hR hRc Ct hCt pressure hCtB hpB n
  have hQ := B.tail_nonlinear_bound BC hN hR hRc hc hb n
  have hs := hL.add hQ
  have he : BC.termCost*S.H0^(2*n+2)+18*((N+2 : ℕ) : ℝ)^2*BC.termCost*S.H0^(2*n+2) =
      (1+18*((N+2 : ℕ) : ℝ)^2)*BC.termCost*S.H0^(2*n+2) := by ring
  rw [he] at hs
  exact hs.of_path_eq (F.tailGradeField C hTime Ct hCt pressure ha n hn)
    (F.tailGradeField_path C hTime Ct hCt pressure ha n hn)

end EulerPacketCylinderField.PrefixBound
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniform profile budgets bound each literal residual grade of the finite packet. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileRegularity

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerParameterWordGevrey

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile} {support : Set Space}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}

theorem prefixThrough_bound
    (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i) :
    PrefixBound (prefixThrough hT G) hT.le S R where
  high i hi hip := (hG i (by omega) hip).high
  mean i hi hip := (hG i (by omega) (by omega)).mean
  corrector i hi hip := (hG i (by omega) hip).corrector

variable {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)

theorem tail_grade_bound
    (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (ha : a 0=0) (hb : (a 1).mean=0) (n : ℕ) (hn : N+1 ≤ n) :
    (tailGradeField hT G C ha n hn).WordBound 6 R
      ((1+18*((N+2 : ℕ) : ℝ)^2)*BC.termCost*S.H0^(2*n+2)) (110*(n+1)) :=
  (prefixThrough_bound hT G hG).tail_grade_bound BC hT hN hR hRc
    (G N le_rfl).correctorDerivative (G N le_rfl).corrector_time (G N le_rfl).pressure
    (hG N le_rfl hN).correctorDerivative (hG N le_rfl hN).pressure ha hb n hn

theorem literal_tail_grade_bound
    (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (ha : a 0=0) (hb : (a 1).mean=0) (n : ℕ) (hn : N+1 ≤ n) :
    (literalTailGradeField hT G C ha n hn).WordBound 6 R
      ((1+18*((N+2 : ℕ) : ℝ)^2)*BC.termCost*S.H0^(2*n+2)) (110*(n+1)) :=
  (tail_grade_bound hT G BC hG hN hR hRc ha hb n hn).of_path_eq
    (literalTailGradeField hT G C ha n hn) (literalTailGradeField_path hT G C ha n hn)

end EulerPacketCylinderField.ProfileRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-! A single polynomial base absorbs the finite residual multiplicity and
the fixed profile envelope, before the geometric tail is summed. -/

namespace EulerPacketCoarseMajorant


def tailBase (R H C : ℝ) (N : ℕ) : ℝ :=
  (1+C*(1+18*((N+2 : ℕ) : ℝ)^2))*H^2*gradeBase R N

theorem tailBase_nonneg (R H C : ℝ) (hC : 0 ≤ C) (N : ℕ) :
    0 ≤ tailBase R H C N := by
  unfold tailBase
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg H)) (gradeBase_nonneg R N)

theorem tailBase_ge_one (R H C : ℝ) (hR : 1 ≤ R) (hH : 1 ≤ H)
    (hC : 0 ≤ C) (N : ℕ) (hN : 1 ≤ N) : 1 ≤ tailBase R H C N := by
  have hf : (1 : ℝ) ≤ 1+C*(1+18*((N+2 : ℕ) : ℝ)^2) := by
    have h : 0 ≤ C*(1+18*((N+2 : ℕ) : ℝ)^2) := by positivity
    linarith only [h]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hH)) (gradeBase_ge_one R hR N hN)

/-- The envelope is absorbed once into the base, with no dependence on
the surviving grade in that base. -/
theorem tailBase_absorption (R H C : ℝ) (hC : 0 ≤ C) (N n : ℕ) :
    (1+18*((N+2 : ℕ) : ℝ)^2)*C*H^(2*n+2)*(gradeBase R N)^(n+1) ≤
      (tailBase R H C N)^(n+1) := by
  let A : ℝ := 1+C*(1+18*((N+2 : ℕ) : ℝ)^2)
  have hA : 1 ≤ A := by
    have h : 0 ≤ C*(1+18*((N+2 : ℕ) : ℝ)^2) := by positivity
    dsimp [A]
    linarith only [h]
  have hf : (1+18*((N+2 : ℕ) : ℝ)^2)*C ≤ A^(n+1) := by
    calc
      _ ≤ A := by dsimp [A]; nlinarith
      _ ≤ A*A^n := le_mul_of_one_le_right (le_trans zero_le_one hA) (one_le_pow₀ hA)
      _ = A^(n+1) := (pow_succ' A n).symm
  have hH : H^(2*n+2) = (H^2)^(n+1) := by
    rw [← pow_mul]
    congr 1
  calc
    _ = ((1+18*((N+2 : ℕ) : ℝ)^2)*C)*
        ((H^2)^(n+1)*(gradeBase R N)^(n+1)) := by rw [hH]; ring
    _ ≤ A^(n+1)*((H^2)^(n+1)*(gradeBase R N)^(n+1)) :=
      mul_le_mul_of_nonneg_right hf
        (mul_nonneg (pow_nonneg (sq_nonneg H) _) (pow_nonneg (gradeBase_nonneg R N) _))
    _ = (tailBase R H C N)^(n+1) := by
      unfold tailBase
      rw [mul_pow, mul_pow]
      change A^(n+1)*((H^2)^(n+1)*(gradeBase R N)^(n+1)) =
        (A^(n+1)*(H^2)^(n+1))*(gradeBase R N)^(n+1)
      ring

def tailPolynomialConstant (R H C : ℝ) : ℝ :=
  (1+163*C)*H^2*(4*R*550^2)^110

theorem tailPolynomialConstant_nonneg (R H C : ℝ) (hC : 0 ≤ C) :
    0 ≤ tailPolynomialConstant R H C := by
  unfold tailPolynomialConstant
  positivity

theorem gradeBase_polynomial (R : ℝ) (N : ℕ) :
    gradeBase R N = (4*R*550^2)^110*(N : ℝ)^220 := by
  unfold gradeBase
  rw [show 4*R*(550*(N : ℝ))^2 = (4*R*550^2)*(N : ℝ)^2 by ring, mul_pow, ← pow_mul]

/-- Finite multiplicity raises the degree of the base from 220 to 222. -/
theorem tailBase_polynomial_bound (R H C : ℝ) (hC : 0 ≤ C) (N : ℕ) (hN : 1 ≤ N) :
    tailBase R H C N ≤ tailPolynomialConstant R H C*(N : ℝ)^222 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn2 : (1 : ℝ) ≤ (N : ℝ)^2 := one_le_pow₀ hn
  have hnplus : (N : ℝ)+2 ≤ 3*(N : ℝ) := by linarith
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ (N : ℝ)+2 by positivity) hnplus 2
  have hf : (1 : ℝ)+18*((N+2 : ℕ) : ℝ)^2 ≤ 163*(N : ℝ)^2 := by
    push_cast
    nlinarith only [hp, hn2]
  have hm := mul_le_mul_of_nonneg_left hf hC
  have hfactor : (1 : ℝ)+C*(1+18*((N+2 : ℕ) : ℝ)^2) ≤
      (1+163*C)*(N : ℝ)^2 := by nlinarith only [hm, hn2]
  calc
    _ ≤ ((1+163*C)*(N : ℝ)^2)*H^2*gradeBase R N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (sq_nonneg H))
        (gradeBase_nonneg R N)
    _ = tailPolynomialConstant R H C*(N : ℝ)^222 := by
      rw [gradeBase_polynomial]
      unfold tailPolynomialConstant
      rw [show 222 = 2+220 from rfl, pow_add]
      ring

end EulerPacketCoarseMajorant
end EulerChunkUnit

section EulerChunkUnit

/-! Bounds for the surviving grades of the actual finite packet residual. -/

noncomputable section

namespace EulerPacketTailBound

open Finset

theorem sum_geometric_le_two (q : ℝ) (hq : 0 ≤ q) (hqhalf : q ≤ 1/2) (N : ℕ) :
    (∑ i ∈ range N, q^i) ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_range_succ']
      simp only [pow_succ, pow_zero]
      rw [← sum_mul]
      have h := mul_le_mul_of_nonneg_right ih hq
      linarith

theorem sum_geometric_Ico_le (q : ℝ) (hq : 0 ≤ q) (hqhalf : q ≤ 1/2) (a b : ℕ) :
    (∑ i ∈ Ico a b, q^i) ≤ 2*q^a := by
  rw [sum_Ico_eq_sum_range]
  simp only [pow_add]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_geometric_le_two q hq hqhalf (b-a))
    (pow_nonneg hq a)).trans_eq (mul_comm _ _)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem finite_tail_norm_le (κ B : ℝ) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hsmall : κ*B ≤ 1/2) (N : ℕ) (c : ℕ → E)
    (hc : ∀ n ∈ Ico (N+1) (2*N+3), ‖c n‖ ≤ B^(n+1)) :
    ‖∑ n ∈ Ico (N+1) (2*N+3), κ^n • c n‖ ≤ 2*B*(κ*B)^(N+1) := by
  calc
    _ ≤ ∑ n ∈ Ico (N+1) (2*N+3), ‖κ^n • c n‖ := norm_sum_le _ _
    _ = ∑ n ∈ Ico (N+1) (2*N+3), κ^n*‖c n‖ := by
      simp only [norm_smul, norm_pow, Real.norm_of_nonneg hκ]
    _ ≤ ∑ n ∈ Ico (N+1) (2*N+3), κ^n*B^(n+1) :=
      sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hc n hn) (pow_nonneg hκ n))
    _ = B*(∑ n ∈ Ico (N+1) (2*N+3), (κ*B)^n) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      simp only [pow_succ, mul_pow]
      ring
    _ ≤ B*(2*(κ*B)^(N+1)) := mul_le_mul_of_nonneg_left
      (sum_geometric_Ico_le (κ*B) (mul_nonneg hκ hB) hsmall (N+1) (2*N+3)) hB
    _ = _ := by ring

/-- Includes the source's final k times inverse-frame normalization. -/
theorem normalized_tail_norm_le (k B C : ℝ) (hk : 0 ≤ k) (hB : 0 ≤ B)
    (hsmall : B/k ≤ 1/2) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ C) (N : ℕ) (c : ℕ → E)
    (hc : ∀ n ∈ Ico (N+1) (2*N+3), ‖c n‖ ≤ B^(n+1)) :
    ‖k • L (∑ n ∈ Ico (N+1) (2*N+3), (k⁻¹)^n • c n)‖ ≤
      2*C*k*B*(B/k)^(N+1) := by
  have hC : 0 ≤ C := (norm_nonneg L).trans hL
  have hq : k⁻¹*B=B/k := by ring
  have htail := finite_tail_norm_le k⁻¹ B (inv_nonneg.mpr hk) hB
    (by simpa only [hq] using hsmall) N c hc
  rw [hq] at htail
  rw [norm_smul, Real.norm_of_nonneg hk]
  calc
    _ ≤ k*(C*‖∑ n ∈ Ico (N+1) (2*N+3), (k⁻¹)^n • c n‖) :=
      mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) hk
    _ ≤ k*(C*(2*B*(B/k)^(N+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail hC) hk
    _ = _ := by ring

end EulerPacketTailBound
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual finite residual tail inherits the geometric-series word bound. -/

noncomputable section

namespace EulerPacketCylinderField

open Set Finset EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

theorem weighted_tail_sum_le (κ B : ℝ) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hsmall : κ*B ≤ 1/2) (N : ℕ) :
    (∑ n ∈ tailGrades N, κ^n*B^(n+1)) ≤ 2*B*(κ*B)^(N+1) := by
  calc
    _ = B*(∑ n ∈ Ico (N+1) (2*N+3), (κ*B)^n) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      simp only [pow_succ,mul_pow]
      ring
    _ ≤ B*(2*(κ*B)^(N+1)) := mul_le_mul_of_nonneg_left
      (EulerPacketTailBound.sum_geometric_Ico_le (κ*B) (mul_nonneg hκ hB) hsmall _ _) hB
    _ = _ := by ring

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {N : ℕ} {a : ℕ → Profile}

theorem PrefixFields.tailSum_bound_of_grades (F : PrefixFields P T (N+1) a)
    (C : CoefficientData P T O) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector N (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a N).highPressure)) (ha : a 0=0)
    (q : ℕ) (R κ B : ℝ) (hR : 0 ≤ R) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hsmall : κ*B ≤ 1/2)
    (hgrade : ∀ n (hn : N+1 ≤ n), n ≤ 2*N+2 →
      (F.tailGradeField C hT Ct hCt pressure ha n hn).WordBound q R (B^(n+1)) 0) :
    (F.tailSumField C hT Ct hCt pressure ha κ).WordBound q R (2*B*(κ*B)^(N+1)) 0 := by
  let W := fun r : {n // n ∈ tailGrades N} =>
    (F.tailGradeField C hT Ct hCt pressure ha r.1 (Finset.mem_Ico.mp r.2).1).smul (κ^r.1)
  have hw : ∀ r ∈ (tailGrades N).attach,
      (W r).WordBound q R (κ^r.1*B^(r.1+1)) 0 := by
    intro r _
    have hm := Finset.mem_Ico.mp r.2
    have hb := (hgrade r.1 hm.1 (by omega)).smul (κ^r.1)
    simpa only [abs_of_nonneg (pow_nonneg hκ r.1)] using hb
  have hs := Field.wordBound_finsetSum (tailGrades N).attach _ W
    (fun r => κ^r.1*B^(r.1+1)) hw
  have hsum : (∑ r ∈ (tailGrades N).attach, κ^r.1*B^(r.1+1)) =
      ∑ n ∈ tailGrades N, κ^n*B^(n+1) :=
    Finset.sum_attach (tailGrades N) (fun n => κ^n*B^(n+1))
  rw [hsum] at hs
  exact (hs.mono_amplitude hR (weighted_tail_sum_le κ B hκ hB hsmall N)).of_path_eq
    (F.tailSumField C hT Ct hCt pressure ha κ) rfl

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The source's exponential tail follows quantitatively from its polynomial grade base. -/

noncomputable section

namespace EulerPacketTailBound

open Real

theorem grade_ratio_le_decay (k B : ℝ) (hk : 0 < k) (hB : B ≤ k^(1/100 : ℝ)) :
    B/k ≤ k^(-99/100 : ℝ) := by
  calc
    B/k ≤ k^(1/100 : ℝ)/k := div_le_div_of_nonneg_right hB hk.le
    _ = k^(-99/100 : ℝ) := by
      rw [← Real.rpow_sub_one hk.ne']
      norm_num

theorem grade_ratio_le_half (k B : ℝ) (hk : 4 ≤ k) (hB : B ≤ k^(1/100 : ℝ)) :
    B/k ≤ 1/2 := by
  have hk0 : 0 < k := by linarith
  have hsqrt : (2 : ℝ) ≤ Real.sqrt k := by
    have h := Real.sqrt_le_sqrt hk
    norm_num at h
    exact h
  calc
    B/k ≤ k^(-99/100 : ℝ) := grade_ratio_le_decay k B hk0 hB
    _ ≤ k^(-(1/2) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = (Real.sqrt k)⁻¹ := by rw [Real.rpow_neg hk0.le, ← Real.sqrt_eq_rpow]
    _ ≤ 1/2 := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<2) hsqrt

theorem normalized_tail_exponential (k B C X : ℝ) (hk : 4 ≤ k) (hB0 : 0 ≤ B)
    (hC0 : 0 ≤ C) (hB : B ≤ k^(1/100 : ℝ)) (hC : C ≤ k^(1/100 : ℝ))
    (N : ℕ) (hX : 6 ≤ X) (hN : X-1 ≤ (N : ℝ)) :
    2*C*k*B*(B/k)^(N+1) ≤ Real.exp (-(7/10)*X*Real.log k) := by
  have hk0 : 0 < k := by linarith
  have htwo : (2 : ℝ) ≤ k^(1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h := Real.sqrt_le_sqrt hk
    norm_num at h
    exact h
  have hCB : C*k*B ≤ k^(102/100 : ℝ) := by
    calc
      C*k*B ≤ k^(1/100 : ℝ)*k*k^(1/100 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC hk0.le) hB hB0 (by positivity)
      _ = k^(1/100 : ℝ)*k^(1 : ℝ)*k^(1/100 : ℝ) := by rw [Real.rpow_one]
      _ = k^(102/100 : ℝ) := by
        rw [← Real.rpow_add hk0, ← Real.rpow_add hk0]
        norm_num
  have hp := pow_le_pow_left₀ (div_nonneg hB0 hk0.le)
    (grade_ratio_le_decay k B hk0 hB) (N+1)
  calc
    2*C*k*B*(B/k)^(N+1) = (2*(C*k*B))*(B/k)^(N+1) := by ring
    _ ≤ (k^(1/2 : ℝ)*k^(102/100 : ℝ))*(k^(-99/100 : ℝ))^(N+1) :=
      mul_le_mul (mul_le_mul htwo hCB (by positivity) (by positivity)) hp
        (by positivity) (by positivity)
    _ = k^((53/100)-(99/100)*(N : ℝ)) := by
      rw [← Real.rpow_mul_natCast hk0.le, ← Real.rpow_add hk0, ← Real.rpow_add hk0]
      congr 1
      push_cast
      ring
    _ ≤ k^(-(7/10)*X) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = Real.exp (-(7/10)*X*Real.log k) := by
      rw [Real.rpow_def_of_pos hk0]
      congr 1
      ring

end EulerPacketTailBound
end
end EulerChunkUnit


