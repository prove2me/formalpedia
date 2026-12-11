-- Prove2me | Definitions.hex_23.hex_f9.Def_EulerChunk3641_017db
-- name    : EulerChunk3641_017db
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:19:11.108913+00:00
-- url     : https://prove2.me/theorems/23f98901-3e67-5227-8cc5-c3e1de7120c6
-- title:
--   EulerChunk3641_017db
-- statement:
--   EulerChunk3641_017db is a chunk of the Euler development, importing only the published server module Def_EulerChunk3641_017da. It gives the next unit of the Euler packet development in canonical order idx111. $$\mathrm{section\ EulerChunkUnit}$$ The unit's statements are preserved verbatim from the canonical chunk. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017da (job 7bbf1aed PUBLISHED run451); body verbatim from canonical chunk_017db modulo imports, all 108 canonical imports stripped including trailing 017da line; scoped *_path := rfl / Field.congr hog grep zero; maxHeartbeats absent.

import Definitions.hex_00.hex_04.Def_EulerChunk3641_017da
section EulerChunkUnit

/-! Uniform estimates for finite coefficient assembly, including zero and terminal grades. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set EulerPacketProfileRecursion EulerFiniteGrades EulerPacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)]

theorem wordBound_truncateFamily (M : ℕ) (f : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (q : ℕ) (R : ℝ) (A : ℕ → ℝ) (d : ℕ → ℕ)
    (hR : 0 ≤ R) (hA : ∀ i, 0 ≤ A i)
    (hG : ∀ i (hi : i ≤ M), (G i hi).WordBound q R (A i) (d i)) (n : ℕ) :
    (truncateFamily M f G n).WordBound q R (A n) (d n) := by
  by_cases hn : n ≤ M
  · simp only [truncateFamily,dif_pos hn]
    exact hG n hn
  · simp only [truncateFamily,dif_neg hn]
    exact (wordBound_zero P T q R (d n)).mono_amplitude hR (hA n)

theorem wordBound_assembleFamily (M : ℕ) (f c : ℕ → VectorField)
    (G : ∀ i, i ≤ M → Field P T (f i)) (H : ∀ i, i ≤ M → Field P T (c i))
    (R A : ℝ) (hR : 1 ≤ R) (hA : 1 ≤ A)
    (hG : ∀ i (hi : i ≤ M), (G i hi).WordBound 6 R (2*A^(2*i)) (highShift i))
    (hH : ∀ i (hi : i ≤ M), (H i hi).WordBound 6 R (A^(2*i)) (highShift i)) (n : ℕ) :
    (assembleFamily M f c G H n).WordBound 6 R (3*A^(2*n)) (highShift n) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hg := wordBound_truncateFamily M f G 6 R (fun i => 2*A^(2*i)) highShift
    (zero_le_one.trans hR) (fun i => mul_nonneg (by norm_num) (pow_nonneg hA0 _)) hG
  have hh := wordBound_truncateFamily M c H 6 R (fun i => A^(2*i)) highShift
    (zero_le_one.trans hR) (fun i => pow_nonneg hA0 _) hH
  cases n with
  | zero =>
      exact (hg 0).mono_amplitude (zero_le_one.trans hR) (by norm_num)
  | succ n =>
      have hshift : highShift n ≤ highShift (n+1) := by unfold highShift; omega
      have hp : A^(2*n) ≤ A^(2*(n+1)) := pow_le_pow_right₀ hA (by omega)
      have hnext := (hh n).mono_shift hR (pow_nonneg hA0 _) hshift
      have hs := (hg (n+1)).add hnext
      exact hs.mono_amplitude (zero_le_one.trans hR) (by nlinarith)

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! The finite approximate velocity and its genuine time derivative share the profile bounds. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile EulerPacketShiftArithmetic

theorem rawTimeDerivative_zero (T : ℝ) : rawTimeDerivative T 0=0 := by
  funext z
  simp [rawTimeDerivative]

namespace ProfileRegularity

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile} {support : Set Space}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hR : 1 ≤ R) (ha : a 0=0)

include hG hR ha

theorem velocityGrade_bound (n : ℕ) :
    (velocityGradeField hT G n).WordBound 6 R (3*S.H0^(2*n)) (highShift n) := by
  apply Field.wordBound_assembleFamily N _ _ _ _ R S.H0 hR S.H0_one_le
  · intro i hi
    by_cases hi0 : i=0
    · subst i
      have hz : ∀ (t : Icc (0 : ℝ) T) x θ,
          ((a 0).high+(a 0).mean) (t,(x,θ))=0 := by
        intro t x θ
        rw [ha]
        change (0 : Space)+0=0
        exact zero_add 0
      exact (Field.wordBound_of_zero ((G 0 hi).high.add (G 0 hi).mean) hz 6 R (highShift 0)).mono_amplitude
        (zero_le_one.trans hR) (by norm_num)
    · have h := hG i hi (by omega)
      have hm := h.mean_unnormalized.mono_shift hR (pow_nonneg S.H0_pos.le _)
        (show meanShift i ≤ highShift i by unfold meanShift highShift; omega)
      simpa only [two_mul] using (h.high_unnormalized (by omega)).add hm
  · intro i hi
    by_cases hi0 : i=0
    · subst i
      exact (Field.wordBound_of_zero (G 0 hi).corrector
        (fun _ _ _ => by rw [ha]; rfl) 6 R (highShift 0)).mono_amplitude
          (zero_le_one.trans hR) (by norm_num)
    · exact (hG i hi (by omega)).corrector_unnormalized (by omega)

theorem velocityGradeDerivative_bound (n : ℕ) :
    (velocityGradeDerivativeField hT G n).WordBound 6 R (3*S.H0^(2*n)) (highShift n) := by
  apply Field.wordBound_assembleFamily N _ _ _ _ R S.H0 hR S.H0_one_le
  · intro i hi
    by_cases hi0 : i=0
    · subst i
      have hf : (a 0).high+(a 0).mean=0 := by
        rw [ha]
        change (0 : VectorField)+0=0
        exact zero_add 0
      have hz : ∀ (t : Icc (0 : ℝ) T) x θ,
          rawTimeDerivative T ((a 0).high+(a 0).mean) (t,(x,θ))=0 := by
        intro t x θ
        rw [hf,rawTimeDerivative_zero]
        rfl
      exact (Field.wordBound_of_zero _ hz 6 R (highShift 0)).mono_amplitude
        (zero_le_one.trans hR) (by norm_num)
    · have h := hG i hi (by omega)
      have hm := h.meanDerivative_unnormalized.mono_shift hR (pow_nonneg S.H0_pos.le _)
        (show meanShift i ≤ highShift i by unfold meanShift highShift; omega)
      have hs := (h.highDerivative_unnormalized (by omega)).add hm
      have hs' : ((G i hi).highDerivative.add (G i hi).meanDerivative).WordBound
          6 R (2*S.H0^(2*i)) (highShift i) := by simpa only [two_mul] using hs
      exact hs'.of_path_eq _ rfl
  · intro i hi
    by_cases hi0 : i=0
    · subst i
      have hf : (a 0).corrector=0 := by rw [ha]; rfl
      have hz : ∀ (t : Icc (0 : ℝ) T) x θ,
          rawTimeDerivative T (a 0).corrector (t,(x,θ))=0 := by
        intro t x θ
        rw [hf,rawTimeDerivative_zero]
        rfl
      exact (Field.wordBound_of_zero _ hz 6 R (highShift 0)).mono_amplitude
        (zero_le_one.trans hR) (by norm_num)
    · exact ((hG i hi (by omega)).correctorDerivative_unnormalized (by omega)).of_path_eq _ rfl

end ProfileRegularity
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Low packet grades retain fixed polynomial costs; higher grades use one common tail base. -/

noncomputable section

namespace EulerPacketCylinderField

open EulerPacketProfileRecursion EulerPacketShiftArithmetic EulerPacketCoarseMajorant EulerGevrey

def fixedVelocityGradeCost (R H : ℝ) (n : ℕ) : ℝ :=
  (3*H^(2*n))*((4*R)^(highShift n)*((highShift n).factorial : ℝ)^2)

theorem fixedVelocityGradeCost_nonneg (R H : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ fixedVelocityGradeCost R H n := by
  unfold fixedVelocityGradeCost
  rw [pow_mul H 2 n]
  positivity

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d n : ℕ} {R A H : ℝ}

theorem WordBound.split_fixed_shift (hG : G.WordBound q R A d) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    G.WordBound q (4*R) (A*((4*R)^d*(d.factorial : ℝ)^2)) 0 := by
  intro j
  exact (hG j).trans ((mul_le_mul_of_nonneg_left (majorant_coarse_split R hR d j) hA).trans_eq
    (by ring))

theorem WordBound.fixed_velocity_grade (hG : G.WordBound q R (3*H^(2*n)) (highShift n))
    (hR : 0 ≤ R) (hH : 0 ≤ H) :
    G.WordBound q (4*R) (fixedVelocityGradeCost R H n) 0 :=
  hG.split_fixed_shift hR (mul_nonneg (by norm_num) (pow_nonneg hH _))

theorem WordBound.coarse_velocity_grade (hG : G.WordBound q R (3*H^(2*n)) (highShift n))
    (hR : 1 ≤ R) (hH : 1 ≤ H) (C : ℝ) (hC : 1 ≤ C) (N : ℕ) (hN : 1 ≤ N)
    (hn : n ≤ 2*N+2) : G.WordBound q (4*R) ((tailBase R H C N)^(n+1)) 0 := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hNN : (2 : ℝ) ≤ ((N+2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N+2 by omega)
  have hP : (3 : ℝ) ≤ 1+18*((N+2 : ℕ) : ℝ)^2 := by nlinarith
  have hPC : (3 : ℝ) ≤ (1+18*((N+2 : ℕ) : ℝ)^2)*C :=
    hP.trans (le_mul_of_one_le_right (by positivity) hC)
  have ha : 3*H^(2*n) ≤ (1+18*((N+2 : ℕ) : ℝ)^2)*C*H^(2*n+2) := by
    calc
      _ ≤ 3*H^(2*n+2) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hPC (pow_nonneg hH0 _)
  have hA : 0 ≤ (1+18*((N+2 : ℕ) : ℝ)^2)*C*H^(2*n+2) := by positivity
  have h := (hG.mono_amplitude (zero_le_one.trans hR) ha).coarse_grade hR hA N n hN hn
    (show highShift n ≤ 110*(n+1) by unfold highShift; omega)
  exact h.mono_amplitude (by linarith) (tailBase_absorption R H C hC0 N n)

end Field
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! A finite packet sum keeps its first two grades separate from the geometric tail. -/

noncomputable section

namespace EulerPacketCylinderField

open Set Finset EulerPacketProfileRecursion EulerPacketTailBound

theorem weighted_low_high_sum_le (N : ℕ) (hN : 1 ≤ N) (κ B C₁ C₂ : ℝ)
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hsmall : κ*B ≤ 1/2) (A : ℕ → ℝ)
    (hzero : A 0=0) (hone : A 1 ≤ C₁) (htwo : A 2 ≤ C₂)
    (htail : ∀ n, 3 ≤ n → n ≤ N+1 → A n ≤ B^(n+1)) :
    (∑ n ∈ range (N+2), κ^n*A n) ≤ κ*C₁+κ^2*C₂+2*B*(κ*B)^3 := by
  have hlow : (∑ n ∈ range 3, κ^n*A n) ≤ κ*C₁+κ^2*C₂ := by
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,hzero,mul_zero,zero_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hone hκ)
      (mul_le_mul_of_nonneg_left htwo (sq_nonneg κ))
  have hhigh : (∑ n ∈ Ico 3 (N+2), κ^n*A n) ≤ 2*B*(κ*B)^3 := by
    calc
      _ ≤ ∑ n ∈ Ico 3 (N+2), κ^n*B^(n+1) := sum_le_sum (fun n hn =>
        mul_le_mul_of_nonneg_left (htail n (mem_Ico.mp hn).1 (by have := (mem_Ico.mp hn).2; omega))
          (pow_nonneg hκ _))
      _ = B*(∑ n ∈ Ico 3 (N+2), (κ*B)^n) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        simp only [pow_succ,mul_pow]
        ring
      _ ≤ B*(2*(κ*B)^3) := mul_le_mul_of_nonneg_left
        (sum_geometric_Ico_le (κ*B) (mul_nonneg hκ hB) hsmall _ _) hB
      _ = _ := by ring
  rw [← sum_range_add_sum_Ico _ (show 3 ≤ N+2 by omega)]
  exact add_le_add hlow hhigh

def lowHighEnvelope (B C₁ C₂ : ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else if n=1 then C₁ else if n=2 then C₂ else B^(n+1)

namespace Field

variable {P T : ℝ} [Fact (0 < P)]

theorem wordBound_evaluateFamily (M : ℕ) (κ : ℝ) (f : ℕ → VectorField)
    (G : ∀ i, Field P T (f i)) (q : ℕ) (R : ℝ) (A : ℕ → ℝ) (d : ℕ) (hκ : 0 ≤ κ)
    (hG : ∀ i ∈ range (M+1), (G i).WordBound q R (A i) d) :
    (evaluateFamily M κ f G).WordBound q R (∑ i ∈ range (M+1), κ^i*A i) d := by
  have h := wordBound_finsetSum (range (M+1)) (fun i => κ^i • f i) (fun i => (G i).smul (κ^i))
    (fun i => κ^i*A i) (fun i hi => by
      simpa only [abs_of_nonneg (pow_nonneg hκ i)] using (hG i hi).smul (κ^i))
  exact h.of_path_eq _ rfl

theorem wordBound_evaluate_low_high (N : ℕ) (hN : 1 ≤ N) (κ B C₁ C₂ : ℝ)
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hsmall : κ*B ≤ 1/2)
    (f : ℕ → VectorField) (G : ∀ i, Field P T (f i)) (q : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (hzero : ∀ (t : Icc (0 : ℝ) T) x θ, f 0 (t,(x,θ))=0)
    (hone : (G 1).WordBound q R C₁ 0) (htwo : (G 2).WordBound q R C₂ 0)
    (htail : ∀ n, 3 ≤ n → n ≤ N+1 → (G n).WordBound q R (B^(n+1)) 0) :
    (evaluateFamily (N+1) κ f G).WordBound q R (κ*C₁+κ^2*C₂+2*B*(κ*B)^3) 0 := by
  have hG : ∀ i ∈ range (N+1+1), (G i).WordBound q R (lowHighEnvelope B C₁ C₂ i) 0 := by
    intro i hi
    by_cases hi0 : i=0
    · subst i
      simpa only [lowHighEnvelope,ite_true] using wordBound_of_zero (G 0) hzero q R 0
    · by_cases hi1 : i=1
      · subst i
        simpa only [lowHighEnvelope,show ¬(1:ℕ)=0 by omega,ite_false,ite_true] using hone
      · by_cases hi2 : i=2
        · subst i
          simpa only [lowHighEnvelope,show ¬(2:ℕ)=0 by omega,show ¬(2:ℕ)=1 by omega,
            ite_false,ite_true] using htwo
        · simpa only [lowHighEnvelope,if_neg hi0,if_neg hi1,if_neg hi2] using
            htail i (by omega) (by have := mem_range.mp hi; omega)
  have hs := wordBound_evaluateFamily (N+1) κ f G q R (lowHighEnvelope B C₁ C₂) 0 hκ hG
  apply hs.mono_amplitude hR
  exact weighted_low_high_sum_le N hN κ B C₁ C₂ hκ hB hsmall (lowHighEnvelope B C₁ C₂)
    (by simp [lowHighEnvelope]) (by simp [lowHighEnvelope]) (by simp [lowHighEnvelope])
    (fun n hn _ => by simp [lowHighEnvelope,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega])

end Field
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Quantitative bounds for the literal finite approximate velocity and its time derivative. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileRegularity

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerFiniteGrades EulerPacketCoarseMajorant

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile} {support : Set Space}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hR : 1 ≤ R) (ha : a 0=0) (hN : 1 ≤ N) (C : ℝ) (hC : 1 ≤ C)

include hG hR ha hN hC

theorem velocity_bound (κ : ℝ) (hκ : 0 ≤ κ)
    (hsmall : κ*tailBase R S.H0 C N ≤ 1/2) :
    (velocityField hT G κ).WordBound 6 (4*R)
      (κ*fixedVelocityGradeCost R S.H0 1+κ^2*fixedVelocityGradeCost R S.H0 2+
        2*tailBase R S.H0 C N*(κ*tailBase R S.H0 C N)^3) 0 := by
  have hf : (a 0).high+(a 0).mean=0 := by
    rw [ha]
    change (0 : VectorField)+0=0
    exact zero_add 0
  have hz : assembledVelocity N a 0=0 := assemble_zero N _ _ hf
  exact Field.wordBound_evaluate_low_high N hN κ (tailBase R S.H0 C N)
    (fixedVelocityGradeCost R S.H0 1) (fixedVelocityGradeCost R S.H0 2) hκ
    (tailBase_nonneg R S.H0 C (zero_le_one.trans hC) N) hsmall
    (assembledVelocity N a) (velocityGradeField hT G) 6 (4*R) (by linarith)
    (fun _ _ _ => by rw [hz]; rfl)
    ((velocityGrade_bound hT G hG hR ha 1).fixed_velocity_grade (zero_le_one.trans hR) S.H0_pos.le)
    ((velocityGrade_bound hT G hG hR ha 2).fixed_velocity_grade (zero_le_one.trans hR) S.H0_pos.le)
    (fun n _ hn => (velocityGrade_bound hT G hG hR ha n).coarse_velocity_grade
      hR S.H0_one_le C hC N hN (by omega))

theorem velocityDerivative_bound (κ : ℝ) (hκ : 0 ≤ κ)
    (hsmall : κ*tailBase R S.H0 C N ≤ 1/2) :
    (velocityDerivativeField hT G κ).WordBound 6 (4*R)
      (κ*fixedVelocityGradeCost R S.H0 1+κ^2*fixedVelocityGradeCost R S.H0 2+
        2*tailBase R S.H0 C N*(κ*tailBase R S.H0 C N)^3) 0 := by
  have hf : (a 0).high+(a 0).mean=0 := by
    rw [ha]
    change (0 : VectorField)+0=0
    exact zero_add 0
  have hf' : rawTimeDerivative T ((a 0).high+(a 0).mean)=0 := by
    rw [hf,rawTimeDerivative_zero]
  have hz : velocityTimeCoefficients (T := T) (N := N) (a := a) 0=0 := assemble_zero N _ _ hf'
  exact Field.wordBound_evaluate_low_high N hN κ (tailBase R S.H0 C N)
    (fixedVelocityGradeCost R S.H0 1) (fixedVelocityGradeCost R S.H0 2) hκ
    (tailBase_nonneg R S.H0 C (zero_le_one.trans hC) N) hsmall
    (velocityTimeCoefficients (T := T) (N := N) (a := a)) (velocityGradeDerivativeField hT G)
    6 (4*R) (by linarith) (fun _ _ _ => by rw [hz]; rfl)
    ((velocityGradeDerivative_bound hT G hG hR ha 1).fixed_velocity_grade (zero_le_one.trans hR) S.H0_pos.le)
    ((velocityGradeDerivative_bound hT G hG hR ha 2).fixed_velocity_grade (zero_le_one.trans hR) S.H0_pos.le)
    (fun n _ hn => (velocityGradeDerivative_bound hT G hG hR ha n).coarse_velocity_grade
      hR S.H0_one_le C hC N hN (by omega))

end EulerPacketCylinderField.ProfileRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Frequency guards turn the finite geometric remainder into fixed polynomial bounds. -/

namespace EulerPacketFiniteFrequency


theorem fourth_power_le_frequency (k B : ℝ) (hk : 1 ≤ k) (hB0 : 0 ≤ B)
    (hB : B ≤ k^(1/100 : ℝ)) : B^4 ≤ k := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  calc
    _ ≤ (k^(1/100 : ℝ))^4 := pow_le_pow_left₀ hB0 hB 4
    _ = k^((1/100 : ℝ)*4) := (Real.rpow_mul_natCast hk0 _ _).symm
    _ ≤ k^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
    _ = k := Real.rpow_one k

theorem normalized_low_high_le (k B C₁ C₂ : ℝ) (hk : 2 ≤ k) (hC₂ : 0 ≤ C₂)
    (hB4 : B^4 ≤ k) :
    k*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) ≤ C₁+C₂+1 := by
  have hk0 : 0 < k := by linarith
  have he : k*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) = C₁+C₂/k+2*B^4/k^2 := by
    field_simp
  have hc : C₂/k ≤ C₂ := (div_le_iff₀ hk0).mpr (by nlinarith)
  have ht : 2*B^4/k^2 ≤ 1 := (div_le_one (sq_pos_of_pos hk0)).mpr (by nlinarith)
  rw [he]
  linarith

theorem remainder_low_high_le (k B C₂ : ℝ) (hk : 0 < k) (hB4 : B^4 ≤ k) :
    (k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3 ≤ (C₂+2)/k^2 := by
  have he : (k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3 = (C₂+2*B^4/k)/k^2 := by
    field_simp
  have ht : 2*B^4/k ≤ 2 := (div_le_iff₀ hk).mpr (by nlinarith)
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg k)

end EulerPacketFiniteFrequency
end EulerChunkUnit


