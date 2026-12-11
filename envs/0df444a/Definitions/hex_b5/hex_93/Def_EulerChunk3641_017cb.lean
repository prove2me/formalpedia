-- Prove2me | Definitions.hex_b5.hex_93.Def_EulerChunk3641_017cb
-- name    : EulerChunk3641_017cb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:13:59.198418+00:00
-- url     : https://prove2.me/theorems/b59336bf-a9af-53e0-9280-1cb07d4c86f5
-- title:
--   EulerChunk3641_017cb
-- statement:
--   EulerChunk3641_017cb is a chunk of the Euler development, importing only the published server module Def_EulerChunk3641_017ca. It gives inverse-frame normalization preserving the exponentially small residual estimate. $$\|r\| \le C\varepsilon$$ The residual estimate is preserved under inverse-frame normalization. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017ca (job c9f29856 PUBLISHED run449); body verbatim from canonical chunk_017cb modulo imports, all 106 canonical imports stripped including the trailing 017ca line; scoped *_path := rfl / Field.congr hog grep zero.

import Definitions.hex_5f.hex_30.Def_EulerChunk3641_017ca
section EulerChunkUnit

/-! Actual inverse-frame normalization preserves the exponentially small residual estimate. -/

noncomputable section

namespace EulerPacketCylinderField.CoefficientBudget

open EulerSmoothLimit EulerPacketProfileRecursion EulerParameterWordGevrey

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P T O}
  (BC : CoefficientBudget C) {raw : VectorField} (G : Field P T raw)

theorem normalized_inverse_bound {R A : ℝ} {d : ℕ}
    (hG : G.WordBound 6 R A d) (hA : 0 ≤ A)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (k : ℝ) (hk : 0 ≤ k) :
    ((C.inverse.multiply G).smul k).WordBound 6 R (k*BC.multiplierCost*A) d := by
  have h := (hG.multiply C.inverse BC.Rc BC.amplitude BC.Rc_nonneg BC.amplitude_nonneg
    hA hRc BC.inverse_bound).smul k
  simpa only [abs_of_nonneg hk,multiplierCost,mul_assoc] using h

theorem normalized_tail_exponential {R B k X : ℝ} (N : ℕ)
    (hG : G.WordBound 6 R (2*B*(k⁻¹*B)^(N+1)) 0)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (hR : 0 ≤ R) (hk : 4 ≤ k) (hB0 : 0 ≤ B)
    (hB : B ≤ k^(1/100 : ℝ)) (hC : BC.multiplierCost ≤ k^(1/100 : ℝ))
    (hX : 6 ≤ X) (hN : X-1 ≤ (N : ℝ)) :
    ((C.inverse.multiply G).smul k).WordBound 6 R
      (Real.exp (-(7/10)*X*Real.log k)) 0 := by
  have hk0 : 0 ≤ k := by linarith
  have hA : 0 ≤ 2*B*(k⁻¹*B)^(N+1) :=
    mul_nonneg (mul_nonneg (by norm_num) hB0) (pow_nonneg (mul_nonneg (inv_nonneg.mpr hk0) hB0) _)
  have h := BC.normalized_inverse_bound G hG hA hRc k hk0
  have he : k*BC.multiplierCost*(2*B*(k⁻¹*B)^(N+1)) =
      2*BC.multiplierCost*k*B*(B/k)^(N+1) := by rw [div_eq_mul_inv]; ring
  rw [he] at h
  exact h.mono_amplitude hR (EulerPacketTailBound.normalized_tail_exponential
    k B BC.multiplierCost X hk hB0 BC.multiplierCost_nonneg hB hC N hX hN)

end EulerPacketCylinderField.CoefficientBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual residual tail estimates after the single final factorial split. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileRegularity

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerParameterWordGevrey EulerPacketCoarseMajorant

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile} {support : Set Space}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)

theorem tail_grade_coarse_bound
    (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (ha : a 0=0) (hb : (a 1).mean=0) (n : ℕ) (hn : N+1 ≤ n) (hn' : n ≤ 2*N+2) :
    (tailGradeField hT G C ha n hn).WordBound 6 (4*R)
      ((tailBase R S.H0 BC.termCost N)^(n+1)) 0 := by
  have h := tail_grade_bound hT G BC hG hN hR hRc ha hb n hn
  have hA : 0 ≤ (1+18*((N+2 : ℕ) : ℝ)^2)*BC.termCost*S.H0^(2*n+2) :=
    mul_nonneg (mul_nonneg (by positivity) BC.termCost_nonneg) (pow_nonneg S.H0_pos.le _)
  have hc := h.coarse_grade hR hA N n hN hn' le_rfl
  exact hc.mono_amplitude (by linarith)
    (tailBase_absorption R S.H0 BC.termCost BC.termCost_nonneg N n)

theorem tail_sum_bound
    (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (ha : a 0=0) (hb : (a 1).mean=0) (κ : ℝ) (hκ : 0 ≤ κ)
    (hsmall : κ*tailBase R S.H0 BC.termCost N ≤ 1/2) :
    (tailSumField hT G C ha κ).WordBound 6 (4*R)
      (2*tailBase R S.H0 BC.termCost N*(κ*tailBase R S.H0 BC.termCost N)^(N+1)) 0 :=
  (prefixThrough hT G).tailSum_bound_of_grades C hT
    (G N le_rfl).correctorDerivative (G N le_rfl).corrector_time (G N le_rfl).pressure ha
    6 (4*R) κ (tailBase R S.H0 BC.termCost N) (by linarith) hκ
    (tailBase_nonneg R S.H0 BC.termCost BC.termCost_nonneg N) hsmall
    (fun n hn hn' => tail_grade_coarse_bound hT G BC hG hN hR hRc ha hb n hn hn')

theorem normalized_tail_bound
    (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (ha : a 0=0) (hb : (a 1).mean=0) (k X : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R S.H0 BC.termCost N ≤ k^(1/100 : ℝ))
    (hcoef : BC.multiplierCost ≤ k^(1/100 : ℝ))
    (hX : 6 ≤ X) (hNX : X-1 ≤ (N : ℝ)) :
    ((C.inverse.multiply (tailSumField hT G C ha k⁻¹)).smul k).WordBound 6 (4*R)
      (Real.exp (-(7/10)*X*Real.log k)) 0 := by
  have hk0 : 0 ≤ k := by linarith
  have hsmall : k⁻¹*tailBase R S.H0 BC.termCost N ≤ 1/2 := by
    simpa only [div_eq_mul_inv,mul_comm] using
      EulerPacketTailBound.grade_ratio_le_half k (tailBase R S.H0 BC.termCost N) hk hbase
  have hsum := tail_sum_bound hT G BC hG hN hR hRc ha hb k⁻¹ (inv_nonneg.mpr hk0) hsmall
  exact BC.normalized_tail_exponential (tailSumField hT G C ha k⁻¹) N hsum
    (hRc.trans (by linarith)) (by linarith) hk
    (tailBase_nonneg R S.H0 BC.termCost BC.termCost_nonneg N) hbase hcoef hX hNX

end EulerPacketCylinderField.ProfileRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exponential residual bounds for the actual recursively solved joined packet. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerParameterWordGevrey EulerPacketCoarseMajorant
open scoped ContDiff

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
  (hprimaryMean : primary.mean = 0)
  (hprimaryTangent : ∀ (t : Icc (0 : ℝ) M.T) x θ,
    inner ℝ (D.normalField (t,(x,θ))) (primary.high (t,(x,θ))) = 0)

include NB W LM WM BC hRc hcost hα hgrowth hprimaryBudget hprimaryMean hprimaryTangent

theorem joinedTailSum_normalized_bound (N : ℕ) (hN : 1 ≤ N) (k X : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ))
    (hcoef : BC.multiplierCost ≤ k^(1/100 : ℝ))
    (hX : 6 ≤ X) (hNX : X-1 ≤ (N : ℝ)) :
    (((joinedSourceCoefficientData P M D τ hτ hτT B hTime).inverse.multiply
      (joinedTailSumField P M D hTime τ hτ hτT B primary hprimary N k⁻¹)).smul k).WordBound
        6 (4*L.R) (Real.exp (-(7/10)*X*Real.log k)) 0 := by
  let a := joinedSourceProfiles P M D τ hτ hτT B primary
  let G : ∀ i, i ≤ N → ProfileRegularity P M.T M.T_pos.le D.support (a i) :=
    fun i _ => joinedSourceProfileWitness P M D hTime τ hτ hτT B primary hprimary i
  have hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S L.R i :=
    fun i _ hi => joinedSource_profile_budgets P M D hTime τ hτ hτT B L NB W LM WM BC
      hRc hcost S α hα hgrowth primary hprimary hprimaryBudget hprimaryMean hprimaryTangent i hi
  have ha : a 0=0 := profiles_zero _ _
  have hb : (a 1).mean=0 := by
    simpa only [a,joinedSourceProfiles,profiles_one] using hprimaryMean
  exact ProfileRegularity.normalized_tail_bound M.T_pos G BC hG hN L.radius_bounds.1 hRc ha hb
    k X hk hbase hcoef hX hNX

omit primary hprimary hprimaryBudget hprimaryMean hprimaryTangent in
/-- All later-grade bounds and equations are proved by the actual source
recursion. The remaining hypotheses are the fixed source and primary data,
and the explicit scalar frequency guards. -/
theorem joinedResidual_normalized_bound (A : VectorField) (π : ScalarField)
    (hp : ProfileRegularity P M.T M.T_pos.le D.support
      (primaryProfile (joinedSourceOperators P M D τ hτ hτT B) A π))
    (hpBudget : ProfileBudget hp S L.R 1)
    (hπ : ∀ t : Icc (0 : ℝ) M.T, ContDiff ℝ ∞ (fun y : Space × ℝ => π (t,y)))
    (htan : ∀ (t : Icc (0 : ℝ) M.T) x θ, inner ℝ (D.normalField (t,(x,θ))) (A (t,(x,θ))) = 0)
    (hpEquation : ∀ (t : Icc (0 : ℝ) M.T) x θ,
      linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) M.T) A (t,(x,θ)))+
        fastPressure (D.normalField (t,(x,θ))) (pressureJet π (t,(x,θ)))=0)
    (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k X : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ))
    (hcoef : BC.multiplierCost ≤ k^(1/100 : ℝ))
    (hX : 6 ≤ X) (hNX : X-1 ≤ (N : ℝ)) :
    (((joinedSourceCoefficientData P M D τ hτ hτT B hTime).inverse.multiply
      (joinedResidualField P M D hTime τ hτ hτT B A π hp hπ htan hpEquation Cagree N hN
        k⁻¹ (inv_ne_zero (by linarith)))).smul k).WordBound
          6 (4*L.R) (Real.exp (-(7/10)*X*Real.log k)) 0 := by
  have h := joinedTailSum_normalized_bound P M D hTime τ hτ hτT B L NB W LM WM BC
    hRc hcost S α hα hgrowth
    (primaryProfile (joinedSourceOperators P M D τ hτ hτT B) A π) hp hpBudget rfl htan
    N hN k X hk hbase hcoef hX hNX
  exact h.of_path_eq _ rfl

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual high/corrector pair, with all potential regularity derived from the high field. -/

noncomputable section

namespace EulerPacketConstructedPiola

open EulerSmoothLimit EulerPacketPiola EulerPacketPeriodicPotential EulerPacketCrossProduct
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  Set MeasureTheory InnerProductSpace
open scoped ContDiff

def normal (F : Space → Space ≃L[ℝ] Space) (m₀ : Space) (y : Space) : Space :=
  (F y).symm.toContinuousLinearMap.adjoint m₀

theorem normal_ne_zero (F : Space → Space ≃L[ℝ] Space) (m₀ : Space) (hm₀ : m₀ ≠ 0)
    (y : Space) : normal F m₀ y ≠ 0 := by
  intro hz
  have he := congrArg (fun v : Space => ⟪v,F y m₀⟫_ℝ) hz
  change ⟪(F y).symm.toContinuousLinearMap.adjoint m₀,F y m₀⟫_ℝ = ⟪0,F y m₀⟫_ℝ at he
  rw [ContinuousLinearMap.adjoint_inner_left] at he
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, inner_zero_left] at he
  exact hm₀ (inner_self_eq_zero.mp he)

variable (P : ℝ) [Fact (0 < P)]

def corrector (F : Space → Space ≃L[ℝ] Space) (m₀ : Space) (A : LiftDomain P → Space) :
    LiftDomain P → Space := liftedSlowCurl P F (field P (normal F m₀) A)

variable (κ : ℝ) (m₀ : Space) (Ξ : Space → Space) (A : LiftDomain P → Space)
  (hΞ : ContDiff ℝ ∞ Ξ) (hAc : HasCompactSupport A)
  (F : Space → Space ≃L[ℝ] Space)
  (hN : ContDiff ℝ ∞ (normal F m₀)) (hm₀ : m₀ ≠ 0)
  (hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x))
  (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y,(θ : AddCircle P)))=0)

def pairLp (p : ℕ) : LiftL2 P :=
  piolaPairLp P κ m₀ Ξ (field P (normal F m₀) A) hΞ
    (field_compact P (normal F m₀) A hAc)
    (field_smooth P (normal F m₀) A hN (normal_ne_zero F m₀ hm₀) hA hmean) p

theorem pairLp_mem (p : ℕ) :
    pairLp P κ m₀ Ξ A hΞ hAc F hN hm₀ hA hmean p ∈ divergenceFreeSpace P κ m₀ :=
  piolaPairLp_mem P κ m₀ Ξ (field P (normal F m₀) A) hΞ
    (field_compact P (normal F m₀) A hAc)
    (field_smooth P (normal F m₀) A hN (normal_ne_zero F m₀ hm₀) hA hmean) p

/-- The entire pair is the literal source formula, as an actual divergence-free L² field. -/
theorem pairLp_ae
    (hF : ∀ y, fderiv ℝ Ξ y = (F y).toContinuousLinearMap)
    (hdet : ∀ y, (operatorMatrix (F y).toContinuousLinearMap).det=1)
    (htan : ∀ x, ⟪normal F m₀ x.1,A x⟫_ℝ=0) (p : ℕ) :
    (pairLp P κ m₀ Ξ A hΞ hAc F hN hm₀ hA hmean p : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => (F x.1).symm (κ^p • A x+κ^(p+1) • corrector P F m₀ A x) :=
  piolaPairLp_ae P κ m₀ Ξ A (field P (normal F m₀) A) hΞ
    (field_compact P (normal F m₀) A hAc)
    (field_smooth P (normal F m₀) A hN (normal_ne_zero F m₀ hm₀) hA hmean)
    F hF hdet (normal_ne_zero F m₀ hm₀) htan
    (field_angle_derivative P (normal F m₀) A hN (normal_ne_zero F m₀ hm₀) hA hmean) p

end EulerPacketConstructedPiola
end
end EulerChunkUnit

section EulerChunkUnit

/-! The given inverse deformation defines the exact equivalences used by the Piola packet construction. -/

noncomputable section

namespace EulerTransversePacketProvider.Data

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerLiftedGradientSpace EulerPacketConstructedPiola

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

def deformationEquiv (t : Icc (0 : ℝ) D.T) (x : Space) : Space ≃L[ℝ] Space :=
  ContinuousLinearEquiv.equivOfInverse (D.F.field t x) (D.FInv.field t x)
    (D.inverse_left t x) (D.inverse_right t x)

@[simp] theorem deformationEquiv_coe (t : Icc (0 : ℝ) D.T) (x : Space) :
    (D.deformationEquiv t x).toContinuousLinearMap = D.F.field t x := rfl

@[simp] theorem deformationEquiv_symm_coe (t : Icc (0 : ℝ) D.T) (x : Space) :
    (D.deformationEquiv t x).symm.toContinuousLinearMap = D.FInv.field t x := rfl

@[simp] theorem deformationEquiv_normal (t : Icc (0 : ℝ) D.T) :
    EulerPacketConstructedPiola.normal (D.deformationEquiv t) D.m₀ = D.normal.field t := rfl

theorem initialNormal_ne_zero : D.m₀ ≠ 0 := by
  intro h
  have hn := D.m₀_unit
  rw [h,norm_zero] at hn
  exact zero_ne_one hn

end EulerTransversePacketProvider.Data
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal raw curl-corrector equals the genuine periodic Piola corrector. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerCylinderSmoothOrbit EulerPacketProfileRecursion
  EulerPacketAngularPotential EulerPacketPeriodicPotential EulerPacketPiola

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U) {raw : VectorField}
  (G : Field P D.T raw) (t : Icc (0 : ℝ) D.T)

theorem rawMean_pointField
    (hm : ∀ x, (∫ θ in (0 : ℝ)..P, raw (t,(x,θ))) = 0) (x : Space) :
    (∫ θ in (0 : ℝ)..P, pointField P G.path G.orbit t (x,(θ : AddCircle P))) = 0 := by
  convert hm x using 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact (G.raw_eq t x θ).symm

theorem rawCorrector_eq_lifted
    (hm : ∀ x, (∫ θ in (0 : ℝ)..P, raw (t,(x,θ))) = 0) (x : Space) (θ : ℝ) :
    D.curlCorrector P raw (t,(x,θ)) =
      EulerPacketConstructedPiola.corrector P (D.deformationEquiv t) D.m₀
        (pointField P G.path G.orbit t) (x,(θ : AddCircle P)) := by
  let A := pointField P G.path G.orbit t
  let Q := EulerPacketPeriodicPotential.field P (D.normal.field t) A
  have hAc : Continuous A := smoothField_continuous P A (pointField_smooth P G.path G.orbit t)
  have hAm : ∀ y, (∫ s in (0 : ℝ)..P, A (y,(s : AddCircle P))) = 0 :=
    rawMean_pointField D G t hm
  have hQ : (fun y : LiftTangent => D.rawPotential P raw (t,y)) =
      fun y : LiftTangent => Q (y.1,(y.2 : AddCircle P)) := by
    funext y
    have hraw : (fun s : ℝ => raw (t,(y.1,s))) =
        fun s : ℝ => A (y.1,(s : AddCircle P)) := funext (fun s => G.raw_eq t y.1 s)
    change potential P (D.normal.field (D.clamp t) y.1)
      (fun s : ℝ => raw (t,(y.1,s))) y.2 = _
    rw [EulerTransversePacketProvider.Data.clamp_coe,hraw]
    have hc := field_cover P (D.normal.field t) A hAc hAm y
    simpa only [Q,coveringMap,coveringPotential,localFieldLift,Prod.fst_zero,
      Prod.snd_zero,zero_add] using hc.symm
  change EulerMeanBoundary.curlMatrix
    ((fderiv ℝ (fun y : LiftTangent => D.rawPotential P raw (t,y)) (x,θ)).comp
      ((ContinuousLinearMap.inl ℝ Space ℝ).comp (D.FInv.field (D.clamp t) x))) = _
  rw [EulerTransversePacketProvider.Data.clamp_coe,hQ,coverField_fderiv]
  rfl

end EulerPacketCylinderField
end
end EulerChunkUnit


