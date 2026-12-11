-- Prove2me | Definitions.hex_56.hex_a4.Def_EulerChunk3641_017bax4r
-- name    : EulerChunk3641_017bax4r
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:04:16.064371+00:00
-- url     : https://prove2.me/theorems/56a4fdd2-69da-553a-ae1d-21f67bf05bc6
-- title:
--   EulerChunk3641_017bax4r
-- statement:
--   EulerChunk3641_017bax4r is a chunk of the Euler development, importing only the published server module Def_EulerChunk3641_017bax3r. It gives the tail-grade, literal tail-grade and residual fields for the joined source construction, with the joinedLiteralTailGradeField_path equality proved by an exact ProfileRegularity lemma application in place of the whnf-hog rfl proof of the original 017bax4 chunk, statements byte-identical. $$\\mathrm{joinedLiteralTailGradeField}(G).\\mathrm{path}=\\mathrm{joinedTailGradeField}(G).\\mathrm{path}$$ This equality identifies the joined literal tail grade field path with the joined tail grade field path. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017bax3r (job b520f1a5 PUBLISHED run445).

import Definitions.hex_01.hex_e9.Def_EulerChunk3641_017bax3r
section EulerChunkUnit

/-! Actual tail-grade and full residual fields for the joined source construction. -/

noncomputable section

namespace EulerPacketCylinderField

open Set Finset EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)

def joinedTailGradeField (N n : ℕ) (hn : N+1 ≤ n) :
    Field P M.T (fun z => recursiveGrade (joinedSourceOperators P M D τ hτ hτT B) N
      (joinedSourceProfiles P M D τ hτ hτT B primary) z n) :=
  ProfileRegularity.tailGradeField M.T_pos
    (fun i _ => joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary i)
    (joinedSourceCoefficientData P M D τ hτ hτT B hT) (profiles_zero _ _) n hn

def joinedLiteralTailGradeField (N n : ℕ) (hn : N+1 ≤ n) :
    Field P M.T (fun z => slicedMomentumGrade (Icc (0 : ℝ) M.T) (N+1)
      ((joinedSourceOperators P M D τ hτ hτT B).inverseFrame z)
      ((joinedSourceOperators P M D τ hτ hτT B).strain z)
      ((joinedSourceOperators P M D τ hτ hτT B).normal z)
      (assembledVelocity N (joinedSourceProfiles P M D τ hτ hτT B primary))
      (assembledPressure N (joinedSourceProfiles P M D τ hτ hτT B primary)) z n) :=
  ProfileRegularity.literalTailGradeField M.T_pos
    (fun i _ => joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary i)
    (joinedSourceCoefficientData P M D τ hτ hτT B hT) (profiles_zero _ _) n hn

theorem joinedLiteralTailGradeField_path (N n : ℕ) (hn : N+1 ≤ n) :
    (joinedLiteralTailGradeField P M D hT τ hτ hτT B primary hprimary N n hn).path =
      (joinedTailGradeField P M D hT τ hτ hτT B primary hprimary N n hn).path := by
  exact ProfileRegularity.literalTailGradeField_path M.T_pos
    (fun i _ => joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary i)
    (joinedSourceCoefficientData P M D τ hτ hτT B hT) (profiles_zero _ _) n hn

def joinedTailSumField (N : ℕ) (κ : ℝ) :
    Field P M.T (fun z => ∑ n ∈ Ico (N+1) (2*N+3), κ^n •
      recursiveGrade (joinedSourceOperators P M D τ hτ hτT B) N
        (joinedSourceProfiles P M D τ hτ hτT B primary) z n) :=
  ProfileRegularity.tailSumField M.T_pos
    (fun i _ => joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary i)
    (joinedSourceCoefficientData P M D τ hτ hτT B hT) (profiles_zero _ _) κ

omit primary hprimary in
def joinedResidualField (A : VectorField) (π : ScalarField)
    (hprimary : ProfileRegularity P M.T M.T_pos.le D.support
      (primaryProfile (joinedSourceOperators P M D τ hτ hτT B) A π))
    (hπ : ∀ t : Icc (0 : ℝ) M.T, ContDiff ℝ ∞ (fun y : Space × ℝ => π (t,y)))
    (htan : ∀ (t : Icc (0 : ℝ) M.T) x θ, inner ℝ (D.normalField (t,(x,θ))) (A (t,(x,θ))) = 0)
    (hprimaryEquation : ∀ (t : Icc (0 : ℝ) M.T) x θ,
      linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) M.T) A (t,(x,θ))) +
        fastPressure (D.normalField (t,(x,θ))) (pressureJet π (t,(x,θ))) = 0)
    (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) (hκ : κ ≠ 0) :
    Field P M.T (fun z => slicedMomentumResidual (Icc (0 : ℝ) M.T) κ
      ((joinedSourceOperators P M D τ hτ hτT B).inverseFrame z)
      ((joinedSourceOperators P M D τ hτ hτT B).strain z)
      ((joinedSourceOperators P M D τ hτ hτT B).normal z)
      (fieldSum (N+1) κ (assembledVelocity N (joinedPrimaryProfiles P M D τ hτ hτT B A π)))
      (fieldSum (N+1) κ (assembledPressure N (joinedPrimaryProfiles P M D τ hτ hτT B A π))) z) :=
  (joinedTailSumField P M D hT τ hτ hτT B
    (primaryProfile (joinedSourceOperators P M D τ hτ hτT B) A π) hprimary N κ).congr
    (joinedSource_residual_tail P M D hT τ hτ hτT B A π hprimary hπ htan hprimaryEquation Cagree N hN κ hκ)

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! A polynomial base controls every surviving finite packet grade after the final factorial split. -/

namespace EulerPacketCoarseMajorant

open EulerGevrey


/-- Its N-degree is 220, leaving room in the source's exponent 300 for finite sums. -/
def gradeBase (R : ℝ) (N : ℕ) : ℝ := (4*R*(550*(N : ℝ))^2)^110

theorem gradeBase_nonneg (R : ℝ) (N : ℕ) : 0 ≤ gradeBase R N := by
  unfold gradeBase
  positivity

theorem gradeBase_ge_one (R : ℝ) (hR : 1 ≤ R) (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ gradeBase R N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbase : (1 : ℝ) ≤ 4*R*(550*(N : ℝ))^2 := by nlinarith
  exact one_le_pow₀ hbase

theorem factorial_le_grade_power (N p d : ℕ) (hN : 1 ≤ N) (hp : p ≤ 2*N+2)
    (hd : d ≤ 110*(p+1)) : (d.factorial : ℝ) ≤ (550*(N : ℝ))^d := by
  have hdN : d ≤ 550*N := by omega
  have h := (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hdN d)
  exact_mod_cast h

/-- The external derivative radius is enlarged once; all grade dependence is in one polynomial base. -/
theorem majorant_grade_bound (R : ℝ) (hR : 1 ≤ R) (N p d n : ℕ)
    (hN : 1 ≤ N) (hp : p ≤ 2*N+2) (hd : d ≤ 110*(p+1)) :
    majorant R d n ≤ (gradeBase R N)^(p+1)*majorant (4*R) 0 n := by
  have hB : (1 : ℝ) ≤ 550*(N : ℝ) := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hbase : (1 : ℝ) ≤ 4*R*(550*(N : ℝ))^2 := by nlinarith
  have hfac := factorial_le_grade_power N p d hN hp hd
  have hfac2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ (d.factorial : ℝ) by positivity) hfac 2
  have hfactor : (4*R)^d*(d.factorial : ℝ)^2 ≤ (gradeBase R N)^(p+1) := by
    calc
      _ ≤ (4*R)^d*((550*(N : ℝ))^d)^2 :=
        mul_le_mul_of_nonneg_left hfac2 (pow_nonneg (by linarith) _)
      _ = (4*R*(550*(N : ℝ))^2)^d := by
        have hpow : ((550*(N : ℝ))^d)^2=((550*(N : ℝ))^2)^d := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm d 2]
        rw [hpow]
        exact (mul_pow (4*R) ((550*(N : ℝ))^2) d).symm
      _ ≤ (4*R*(550*(N : ℝ))^2)^(110*(p+1)) := pow_le_pow_right₀ hbase hd
      _ = (gradeBase R N)^(p+1) := by rw [pow_mul]; rfl
  exact (majorant_coarse_split R (by linarith) d n).trans
    (mul_le_mul_of_nonneg_right hfactor (majorant_nonneg (4*R) (by linarith) 0 n))

end EulerPacketCoarseMajorant
end EulerChunkUnit

section EulerChunkUnit

/-! Removing the bounded time profile and performing the one final coarse factorial split. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set EulerPacketProfileRecursion EulerGevrey EulerPacketCoarseMajorant

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d : ℕ} {R A : ℝ}

theorem WordBound.remove_profile (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ t, g t ≤ C) : G.WordBound q R (C*A) d := by
  have h := hG.changeProfile hT (ContinuousMap.const (Icc (0 : ℝ) T) 1) (fun _ => zero_lt_one)
    C hC (by simpa only [ContinuousMap.const_apply,mul_one] using hbound)
  have hh := h.of_normalized_const hT 1 zero_lt_one
  simpa only [one_mul] using hh

theorem WordBound.coarse_grade (hG : G.WordBound q R A d) (hR : 1 ≤ R) (hA : 0 ≤ A)
    (N p : ℕ) (hN : 1 ≤ N) (hp : p ≤ 2*N+2) (hd : d ≤ 110*(p+1)) :
    G.WordBound q (4*R) (A*(gradeBase R N)^(p+1)) 0 := by
  intro n
  exact (hG n).trans ((mul_le_mul_of_nonneg_left (majorant_grade_bound R hR N p d n hN hp hd) hA).trans_eq
    (by ring))

end EulerPacketCylinderField.Field

namespace EulerPacketTimeProfile.Scales

variable {K : Type*} [TopologicalSpace K] (S : Scales K)

theorem mean_le_coarse (p : ℕ) (t : K) : S.mean p t ≤ S.H0^(2*p) :=
  pow_le_pow_right₀ S.H0_one_le (by omega : 2*p-2 ≤ 2*p)

theorem high_le_coarse (p : ℕ) (hp : 1 ≤ p) (t : K) : S.high p t ≤ S.H0^(2*p) := by
  change S.growth t*S.H0^(2*p-2) ≤ _
  calc
    _ ≤ S.H0*S.H0^(2*p-2) :=
      mul_le_mul_of_nonneg_right (S.growth_le t) (pow_nonneg S.H0_pos.le _)
    _ = S.H0^(2*p-2+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ S.H0_one_le (by omega)

end EulerPacketTimeProfile.Scales

namespace EulerPacketCylinderField.ProfileBudget

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile EulerPacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {support : Set Space} {a : Profile}
  {G : ProfileRegularity P T hT support a} {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} {p : ℕ}
  (B : ProfileBudget G S R p)

include B

theorem high_unnormalized (hp : 1 ≤ p) : G.high.WordBound 6 R (S.H0^(2*p)) (highShift p) := by
  simpa only [mul_one] using B.high.remove_profile hT (S.high p) (S.high_pos p)
    (S.H0^(2*p)) (pow_nonneg S.H0_pos.le _) (S.high_le_coarse p hp)

theorem highDerivative_unnormalized (hp : 1 ≤ p) :
    G.highDerivative.WordBound 6 R (S.H0^(2*p)) (highShift p) := by
  simpa only [mul_one] using B.highDerivative.remove_profile hT (S.high p) (S.high_pos p)
    (S.H0^(2*p)) (pow_nonneg S.H0_pos.le _) (S.high_le_coarse p hp)

theorem mean_unnormalized : G.mean.WordBound 6 R (S.H0^(2*p)) (meanShift p) := by
  simpa only [mul_one] using B.mean.remove_profile hT (S.mean p) (S.mean_pos p)
    (S.H0^(2*p)) (pow_nonneg S.H0_pos.le _) (S.mean_le_coarse p)

theorem meanDerivative_unnormalized : G.meanDerivative.WordBound 6 R (S.H0^(2*p)) (meanShift p) := by
  simpa only [mul_one] using B.meanDerivative.remove_profile hT (S.mean p) (S.mean_pos p)
    (S.H0^(2*p)) (pow_nonneg S.H0_pos.le _) (S.mean_le_coarse p)

theorem corrector_unnormalized (hp : 1 ≤ p) : G.corrector.WordBound 6 R (S.H0^(2*p)) (highShift p) := by
  simpa only [mul_one] using B.corrector.remove_profile hT (S.high p) (S.high_pos p)
    (S.H0^(2*p)) (pow_nonneg S.H0_pos.le _) (S.high_le_coarse p hp)

theorem correctorDerivative_unnormalized (hp : 1 ≤ p) :
    G.correctorDerivative.WordBound 6 R (S.H0^(2*p)) (highShift p) := by
  simpa only [mul_one] using B.correctorDerivative.remove_profile hT (S.high p) (S.high_pos p)
    (S.H0^(2*p)) (pow_nonneg S.H0_pos.le _) (S.high_le_coarse p hp)

theorem pressure_unnormalized (hp : 1 ≤ p) : G.pressure.WordBound 6 R (S.H0^(2*p)) (highShift p) := by
  simpa only [mul_one] using B.pressure.remove_profile hT (S.high p) (S.high_pos p)
    (S.H0^(2*p)) (pow_nonneg S.H0_pos.le _) (S.high_le_coarse p hp)

end EulerPacketCylinderField.ProfileBudget
end
end EulerChunkUnit


