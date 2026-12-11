-- Prove2me | Definitions.hex_d5.hex_d6.Def_EulerChunk3641_017ea
-- name    : EulerChunk3641_017ea
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:23:04.744229+00:00
-- url     : https://prove2.me/theorems/d5d697c6-5f18-5370-8749-87eaaebf1d69
-- title:
--   EulerChunk3641_017ea
-- statement:
--   EulerChunk3641_017ea is a chunk of the Euler development, importing only the published server module Def_EulerChunk3641_017db. It gives the next unit of the Euler packet development in canonical order idx112. $$\mathrm{section\ EulerChunkUnit}$$ The unit's statements are preserved verbatim from the canonical chunk. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017db (job e08dfd82 PUBLISHED run452); body verbatim from canonical chunk_017ea modulo imports, all 109 canonical imports stripped including trailing 017db/017ba/017bb lines; scoped *_path := rfl / Field.congr hog grep zero; maxHeartbeats absent.

import Definitions.hex_23.hex_f9.Def_EulerChunk3641_017db
section EulerChunkUnit

/-! Inverse-frame normalized approximation bounds are independent of truncation length. -/

noncomputable section

namespace EulerPacketCylinderField.CoefficientBudget

open EulerPacketProfileRecursion EulerParameterWordGevrey EulerPacketFiniteFrequency

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P T O}
  (BC : CoefficientBudget C) {raw : VectorField} (G : Field P T raw)

theorem normalized_approximation_bound {R k B C₁ C₂ : ℝ}
    (hG : G.WordBound 6 R (k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) 0)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (hk : 4 ≤ k) (hB0 : 0 ≤ B) (hB : B ≤ k^(1/100 : ℝ))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ((C.inverse.multiply G).smul k).WordBound 6 R (BC.multiplierCost*(C₁+C₂+1)) 0 := by
  have hk0 : 0 ≤ k := by linarith
  have hi : 0 ≤ k⁻¹ := inv_nonneg.mpr hk0
  have hA : 0 ≤ k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3 := by positivity
  have h := BC.normalized_inverse_bound G hG hA hRc k hk0
  have hb4 := fourth_power_le_frequency k B (by linarith) hB0 hB
  have hs := mul_le_mul_of_nonneg_left (normalized_low_high_le k B C₁ C₂ (by linarith) hC₂ hb4)
    BC.multiplierCost_nonneg
  have he : k*BC.multiplierCost*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3) =
      BC.multiplierCost*(k*(k⁻¹*C₁+(k⁻¹)^2*C₂+2*B*(k⁻¹*B)^3)) := by ring
  exact h.mono_amplitude hR (he.trans_le hs)

end EulerPacketCylinderField.CoefficientBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual inverse-frame approximate fields have bounds independent of packet length. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileRegularity

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerPacketCoarseMajorant EulerParameterWordGevrey

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile} {support : Set Space}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hR : 1 ≤ R) (ha : a 0=0) (hN : 1 ≤ N)
  {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)

include hG hR ha hN hRc

theorem normalizedVelocity_bound (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    ((C.inverse.multiply (velocityField hT G k⁻¹)).smul k).WordBound 6 (4*R)
      (BC.multiplierCost*(fixedVelocityGradeCost R S.H0 1+fixedVelocityGradeCost R S.H0 2+1)) 0 := by
  have hk0 : 0 ≤ k := by linarith
  have hsmall : k⁻¹*tailBase R S.H0 BC.termCost N ≤ 1/2 := by
    simpa only [div_eq_mul_inv,mul_comm] using
      EulerPacketTailBound.grade_ratio_le_half k (tailBase R S.H0 BC.termCost N) hk hbase
  have h := velocity_bound hT G hG hR ha hN BC.termCost BC.one_le_termCost
    k⁻¹ (inv_nonneg.mpr hk0) hsmall
  exact BC.normalized_approximation_bound (velocityField hT G k⁻¹) h (by linarith)
    (hRc.trans (by linarith)) hk (tailBase_nonneg R S.H0 BC.termCost BC.termCost_nonneg N) hbase
    (fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 1)
    (fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 2)

/-- This is the inverse-frame image of W_t. The derivative of the inverse
frame is a separate coefficient term in the time derivative of z_a. -/
theorem normalizedVelocityTimeTerm_bound (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    ((C.inverse.multiply (velocityDerivativeField hT G k⁻¹)).smul k).WordBound 6 (4*R)
      (BC.multiplierCost*(fixedVelocityGradeCost R S.H0 1+fixedVelocityGradeCost R S.H0 2+1)) 0 := by
  have hk0 : 0 ≤ k := by linarith
  have hsmall : k⁻¹*tailBase R S.H0 BC.termCost N ≤ 1/2 := by
    simpa only [div_eq_mul_inv,mul_comm] using
      EulerPacketTailBound.grade_ratio_le_half k (tailBase R S.H0 BC.termCost N) hk hbase
  have h := velocityDerivative_bound hT G hG hR ha hN BC.termCost BC.one_le_termCost
    k⁻¹ (inv_nonneg.mpr hk0) hsmall
  exact BC.normalized_approximation_bound (velocityDerivativeField hT G k⁻¹) h (by linarith)
    (hRc.trans (by linarith)) hk (tailBase_nonneg R S.H0 BC.termCost BC.termCost_nonneg N) hbase
    (fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 1)
    (fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 2)

end EulerPacketCylinderField.ProfileRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Removing the literal leading coefficient before bounding the packet remainder. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set Finset EulerPacketPointJets EulerPacketProfileRecursion EulerFiniteGrades

variable {P T : ℝ} [Fact (0 < P)]

def evaluateRemainder (M : ℕ) (hM : 1 ≤ M) (κ : ℝ) (f : ℕ → VectorField)
    (G : ∀ i, Field P T (f i)) : Field P T (fieldSum M κ f-κ • f 1) := by
  let W := Field.finsetSum ((range (M+1)).erase 1) (fun i => κ^i • f i) (fun i => (G i).smul (κ^i))
  refine W.congr ?_
  intro t x θ
  change fieldSum M κ f (t,(x,θ))-κ • f 1 (t,(x,θ)) = _
  have hm : 1 ∈ range (M+1) := mem_range.mpr (by omega)
  have he := Finset.sum_erase_add (range (M+1)) (fun i => κ^i • f i (t,(x,θ))) hm
  rw [pow_one] at he
  change (∑ i ∈ range (M+1), κ^i • f i (t,(x,θ)))-κ • f 1 (t,(x,θ)) = _
  simp only [Finset.sum_apply,Pi.smul_apply]
  exact (eq_sub_iff_add_eq.mpr he).symm

theorem wordBound_evaluateRemainder (N : ℕ) (hN : 1 ≤ N) (κ B C₂ : ℝ)
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hsmall : κ*B ≤ 1/2)
    (f : ℕ → VectorField) (G : ∀ i, Field P T (f i)) (q : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (hzero : ∀ (t : Icc (0 : ℝ) T) x θ, f 0 (t,(x,θ))=0)
    (htwo : (G 2).WordBound q R C₂ 0)
    (htail : ∀ n, 3 ≤ n → n ≤ N+1 → (G n).WordBound q R (B^(n+1)) 0) :
    (evaluateRemainder (N+1) (by omega) κ f G).WordBound q R (κ^2*C₂+2*B*(κ*B)^3) 0 := by
  have hG : ∀ i ∈ (range (N+1+1)).erase 1,
      (G i).WordBound q R (lowHighEnvelope B 0 C₂ i) 0 := by
    intro i hi
    have hi1 := (mem_erase.mp hi).1
    have him := mem_range.mp (mem_erase.mp hi).2
    by_cases hi0 : i=0
    · subst i
      simpa only [lowHighEnvelope,ite_true] using wordBound_of_zero (G 0) hzero q R 0
    · by_cases hi2 : i=2
      · subst i
        simpa only [lowHighEnvelope,show ¬(2:ℕ)=0 by omega,show ¬(2:ℕ)=1 by omega,
          ite_false,ite_true] using htwo
      · simpa only [lowHighEnvelope,if_neg hi0,if_neg hi1,if_neg hi2] using
          htail i (by omega) (by omega)
  have hs := wordBound_finsetSum ((range (N+1+1)).erase 1)
    (fun i => κ^i • f i) (fun i => (G i).smul (κ^i))
    (fun i => κ^i*lowHighEnvelope B 0 C₂ i) (fun i hi => by
      simpa only [abs_of_nonneg (pow_nonneg hκ i)] using (hG i hi).smul (κ^i))
  have he : (∑ i ∈ (range (N+1+1)).erase 1, κ^i*lowHighEnvelope B 0 C₂ i) =
      ∑ i ∈ range (N+1+1), κ^i*lowHighEnvelope B 0 C₂ i :=
    Finset.sum_erase (range (N+1+1)) (by simp [lowHighEnvelope])
  rw [he] at hs
  have hb := weighted_low_high_sum_le N hN κ B 0 C₂ hκ hB hsmall (lowHighEnvelope B 0 C₂)
    (by simp [lowHighEnvelope]) (by simp [lowHighEnvelope]) (by simp [lowHighEnvelope])
    (fun n hn _ => by simp [lowHighEnvelope,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega])
  simp only [mul_zero,zero_add] at hb
  exact (hs.mono_amplitude hR hb).of_path_eq _ rfl

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal packet differs from its primary wave by a quadratic-frequency remainder. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileRegularity

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerFiniteGrades EulerPacketCoarseMajorant EulerPacketFiniteFrequency

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile} {support : Set Space}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))

theorem assembledVelocity_one (hN : 1 ≤ N) (ha : a 0=0) (hb : (a 1).mean=0) :
    assembledVelocity N a 1=(a 1).high := by
  rw [assembledVelocity,assemble_interior N 1 le_rfl hN]
  simp only [Nat.sub_self,hb,ha]
  change (a 1).high+0+0=(a 1).high
  simp only [add_zero]

def primaryRemainderField (hN : 1 ≤ N) (ha : a 0=0) (hb : (a 1).mean=0) (κ : ℝ) :
    Field P T (fieldSum (N+1) κ (assembledVelocity N a)-κ • (a 1).high) :=
  (Field.evaluateRemainder (N+1) (by omega) κ (assembledVelocity N a) (velocityGradeField hT G)).congr
    (fun _ _ _ => by rw [assembledVelocity_one hN ha hb])

variable {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hR : 1 ≤ R) (ha : a 0=0) (hb : (a 1).mean=0) (hN : 1 ≤ N)
  {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)

include hG hR

theorem primaryRemainder_bound (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    (primaryRemainderField hT G hN ha hb k⁻¹).WordBound 6 (4*R)
      ((fixedVelocityGradeCost R S.H0 2+2)/k^2) 0 := by
  have hk0 : 0 < k := by linarith
  let B := tailBase R S.H0 BC.termCost N
  have hB : 0 ≤ B := tailBase_nonneg R S.H0 BC.termCost BC.termCost_nonneg N
  have hsmall : k⁻¹*B ≤ 1/2 := by
    simpa only [div_eq_mul_inv,mul_comm] using EulerPacketTailBound.grade_ratio_le_half k B hk hbase
  have hf : (a 0).high+(a 0).mean=0 := by
    rw [ha]
    change (0 : VectorField)+0=0
    exact zero_add 0
  have hz : assembledVelocity N a 0=0 := assemble_zero N _ _ hf
  have h := Field.wordBound_evaluateRemainder N hN k⁻¹ B (fixedVelocityGradeCost R S.H0 2)
    (inv_nonneg.mpr hk0.le) hB hsmall (assembledVelocity N a) (velocityGradeField hT G) 6 (4*R)
    (by linarith) (fun _ _ _ => by rw [hz]; rfl)
    ((velocityGrade_bound hT G hG hR ha 2).fixed_velocity_grade (zero_le_one.trans hR) S.H0_pos.le)
    (fun n _ hn => (velocityGrade_bound hT G hG hR ha n).coarse_velocity_grade
      hR S.H0_one_le BC.termCost BC.one_le_termCost N hN (by omega))
  exact (h.mono_amplitude (by linarith)
    (remainder_low_high_le k B (fixedVelocityGradeCost R S.H0 2) hk0
      (fourth_power_le_frequency k B (by linarith) hB hbase))).of_path_eq _ rfl

theorem normalizedRemainder_bound (hRc : EulerParameterWordGevrey.sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (k : ℝ) (hk : 4 ≤ k) (hbase : tailBase R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    ((C.inverse.multiply (primaryRemainderField hT G hN ha hb k⁻¹)).smul k).WordBound 6 (4*R)
      (BC.multiplierCost*(fixedVelocityGradeCost R S.H0 2+2)/k) 0 := by
  have hk0 : 0 < k := by linarith
  have hA : 0 ≤ (fixedVelocityGradeCost R S.H0 2+2)/k^2 :=
    div_nonneg (by have := fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 2; linarith)
      (sq_nonneg k)
  have h := BC.normalized_inverse_bound (primaryRemainderField hT G hN ha hb k⁻¹)
    (primaryRemainder_bound hT G hG hR ha hb hN BC k hk hbase) hA
    (hRc.trans (by linarith)) k hk0.le
  have he : k*BC.multiplierCost*((fixedVelocityGradeCost R S.H0 2+2)/k^2) =
      BC.multiplierCost*(fixedVelocityGradeCost R S.H0 2+2)/k := by field_simp
  simpa only [he] using h

end EulerPacketCylinderField.ProfileRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-! The transported primary has zero normal component, so the actual normal drift is small. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerPacketCoarseMajorant EulerParameterWordGevrey

theorem normalComponentMap_norm_le (m : Space) : ‖normalComponentMap m‖ ≤ ‖m‖ :=
  (normalComponentMap.le_opNorm m).trans
    ((mul_le_mul_of_nonneg_right normalComponentMap_norm (norm_nonneg m)).trans_eq (one_mul _))

namespace ProfileRegularity

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile} {support : Set Space}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hR : 1 ≤ R) (ha : a 0=0) (hb : (a 1).mean=0) (hN : 1 ≤ N)
  {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)

include hG hR ha hb hN hRc

theorem normalizedNormal_bound (m : Space) (hm : ‖m‖ ≤ 1)
    (htan : ∀ (t : Icc (0 : ℝ) T) x θ,
      inner ℝ m (O.inverseFrame (t,(x,θ)) ((a 1).high (t,(x,θ))))=0)
    (k : ℝ) (hk : 4 ≤ k) (hbase : tailBase R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    (((C.inverse.multiply (velocityField hT G k⁻¹)).smul k).map (normalComponentMap m)).WordBound
      6 (4*R) (BC.multiplierCost*(fixedVelocityGradeCost R S.H0 2+2)/k) 0 := by
  have hk0 : 0 < k := by linarith
  have hA : 0 ≤ BC.multiplierCost*(fixedVelocityGradeCost R S.H0 2+2)/k :=
    div_nonneg (mul_nonneg BC.multiplierCost_nonneg
      (by have := fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 2; linarith)) hk0.le
  have hE := (normalizedRemainder_bound hT G hG hR ha hb hN BC hRc k hk hbase).map (normalComponentMap m)
  have hE' := hE.mono_amplitude (by linarith : 0 ≤ 4*R)
    ((mul_le_mul_of_nonneg_right ((normalComponentMap_norm_le m).trans hm) hA).trans_eq (one_mul _))
  apply hE'.of_raw_eq (((C.inverse.multiply (velocityField hT G k⁻¹)).smul k).map (normalComponentMap m))
  intro t x θ
  have hz : normalComponentMap m (O.inverseFrame (t,(x,θ)) ((a 1).high (t,(x,θ))))=0 := by
    rw [normalComponentMap_apply,htan t x θ]
    exact map_zero _
  change normalComponentMap m (k • O.inverseFrame (t,(x,θ))
      (fieldSum (N+1) k⁻¹ (assembledVelocity N a) (t,(x,θ)))) =
    normalComponentMap m (k • O.inverseFrame (t,(x,θ))
      (fieldSum (N+1) k⁻¹ (assembledVelocity N a) (t,(x,θ))-k⁻¹ • (a 1).high (t,(x,θ))))
  simp only [map_smul,map_sub,hz,smul_zero,sub_zero]

end ProfileRegularity
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual joined packet has a bounded normalized velocity and a small normal drift. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerParameterWordGevrey EulerPacketCoarseMajorant

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hTime : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (W : EulerTransversePacketJoin.Budget.GradeGuards (P := P) L NB)
  (LM : EulerMeanPacketProvider.Budget M 6 L.R)
  (WM : EulerMeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (joinedSourceCoefficientData P M D τ hτ hτT B hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
  (S : Scales (Icc (0 : ℝ) M.T)) (α : ℝ) (hα : 0 < α)
  (hgrowth : timeProfileChange S.growth hTime = α • L.fullProfile)
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)
  (hprimaryBudget : ProfileBudget hprimary S L.R 1)
  (hprimaryMean : primary.mean=0)
  (hprimaryTangent : ∀ (t : Icc (0 : ℝ) M.T) x θ,
    inner ℝ (D.normalField (t,(x,θ))) (primary.high (t,(x,θ)))=0)

include NB W LM WM BC hRc hcost hα hgrowth hprimaryBudget hprimaryMean hprimaryTangent

theorem joinedPacket_normalized_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    ((joinedPacketPullbackField P M D hTime τ hτ hτT B primary hprimary N k⁻¹).smul k).WordBound
      6 (4*L.R) (BC.multiplierCost*(fixedVelocityGradeCost L.R S.H0 1+
        fixedVelocityGradeCost L.R S.H0 2+1)) 0 := by
  let a := joinedSourceProfiles P M D τ hτ hτT B primary
  let G : ∀ i, i ≤ N → ProfileRegularity P M.T M.T_pos.le D.support (a i) :=
    fun i _ => joinedSourceProfileWitness P M D hTime τ hτ hτT B primary hprimary i
  have hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S L.R i :=
    fun i _ hi => joinedSource_profile_budgets P M D hTime τ hτ hτT B L NB W LM WM BC
      hRc hcost S α hα hgrowth primary hprimary hprimaryBudget hprimaryMean hprimaryTangent i hi
  have h := ProfileRegularity.normalizedVelocity_bound M.T_pos G hG L.radius_bounds.1
    (profiles_zero _ _) hN BC hRc k hk hbase
  exact h.of_raw_eq _ (fun _ _ _ => rfl)

theorem joinedPacket_normal_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    (((joinedPacketPullbackField P M D hTime τ hτ hτT B primary hprimary N k⁻¹).smul k).map
      (normalComponentMap D.m₀)).WordBound 6 (4*L.R)
        (BC.multiplierCost*(fixedVelocityGradeCost L.R S.H0 2+2)/k) 0 := by
  let a := joinedSourceProfiles P M D τ hτ hτT B primary
  let G : ∀ i, i ≤ N → ProfileRegularity P M.T M.T_pos.le D.support (a i) :=
    fun i _ => joinedSourceProfileWitness P M D hTime τ hτ hτT B primary hprimary i
  have hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S L.R i :=
    fun i _ hi => joinedSource_profile_budgets P M D hTime τ hτ hτT B L NB W LM WM BC
      hRc hcost S α hα hgrowth primary hprimary hprimaryBudget hprimaryMean hprimaryTangent i hi
  have hb : (a 1).mean=0 := by
    simpa only [a,joinedSourceProfiles,profiles_one] using hprimaryMean
  have ht : ∀ (t : Icc (0 : ℝ) M.T) x θ,
      inner ℝ D.m₀ ((joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(x,θ))
        ((a 1).high (t,(x,θ))))=0 := by
    intro t x θ
    have h := hprimaryTangent t x θ
    change inner ℝ ((D.FInv.field (D.clamp t) x).adjoint D.m₀) (primary.high (t,(x,θ)))=0 at h
    rw [ContinuousLinearMap.adjoint_inner_left] at h
    change inner ℝ D.m₀ (D.FInv.field (D.clamp t) x ((a 1).high (t,(x,θ))))=0
    simpa only [a,joinedSourceProfiles,profiles_one] using h
  have h := ProfileRegularity.normalizedNormal_bound M.T_pos G hG L.radius_bounds.1
    (profiles_zero _ _) hb hN BC hRc D.m₀ D.m₀_unit.le ht k hk hbase
  exact h.of_raw_eq _ (fun _ _ _ => rfl)

end EulerPacketCylinderField
end
end EulerChunkUnit


