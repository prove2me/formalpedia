-- Prove2me | Definitions.hex_ab.hex_2a.Def_EulerChunk3641_016ebu
-- name    : EulerChunk3641_016ebu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:09:45.089173+00:00
-- url     : https://prove2.me/theorems/ab2a2351-67d3-5c06-afc4-72dd9002c51e
-- title:
--   EulerChunk3641_016ebu
-- statement:
--   EulerChunk3641_016ebu is a chunk in the Euler development, the 016eb successor importing only the published Def_EulerChunk3641_016eau module. It preserves the actual mean solver closing a grade at its constant source profile with fixed source costs absorbed into the radius.

import Definitions.hex_21.hex_1b.Def_EulerChunk3641_016eau
section EulerChunkUnit

/-! The actual mean solver closes a grade at its constant source profile.
Only fixed source costs are absorbed into the radius; the grade amplitude
cancels without any loss. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)
  (hT : 0 ≤ T) (c : ℝ) (hc : 0 < c)

theorem normalized_const_path :
    (G.normalized hT (ContinuousMap.const (Icc (0 : ℝ) T) c) (fun _ => hc)).path =
      (G.smul c⁻¹).path := by
  apply path_eq_of_raw_eq
  intro t x θ
  rfl

variable {G} {q d : ℕ} {R A : ℝ}

theorem WordBound.normalize_const (hG : G.WordBound q R (A*c) d) :
    (G.normalized hT (ContinuousMap.const (Icc (0 : ℝ) T) c) (fun _ => hc)).WordBound q R A d := by
  have hh := hG.smul c⁻¹
  have he : |c⁻¹| * (A*c) = A := by
    rw [abs_of_pos (inv_pos.mpr hc)]
    field_simp
  rw [he] at hh
  exact hh.of_path_eq _ (G.normalized_const_path hT c hc)

theorem WordBound.of_normalized_const
    (hG : (G.normalized hT (ContinuousMap.const (Icc (0 : ℝ) T) c) (fun _ => hc)).WordBound q R A d) :
    G.WordBound q R (c*A) d := by
  have hh := hG.smul c
  rw [abs_of_pos hc] at hh
  apply hh.of_path_eq G
  apply path_eq_of_raw_eq
  intro t x θ
  change c • (c⁻¹ • raw (t,(x,θ))) = raw (t,(x,θ))
  rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul]

end EulerPacketCylinderField.Field

namespace EulerMeanPacketProvider.Budget

open Set EulerPacketProfileRecursion EulerPacketShiftArithmetic EulerPacketCylinderField
  EulerPacketTimeProfile

variable {P : ℝ} [Fact (0 < P)] {D : Data} {R : ℝ} (L : Budget D 6 R)

/-- The mean source costs are fixed before selecting any grade or its profile. -/
structure GradeGuards : Prop where
  velocity : L.velocityCost ≤ R
  derivative : L.derivativeCost ≤ R
  pressureGradient : L.pressureGradientCost ≤ R

variable (W : GradeGuards L) (S : Scales (Icc (0 : ℝ) D.T))
  {raw : VectorField} (G : Forcing D raw) (F : Field P D.T raw)
  (p : ℕ) (hp : 2 ≤ p)
  (hforce : (F.normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
    6 R 1 (meanForceShift p))

include W hp hforce

/-- The three actual mean outputs satisfy the unit budget at b_p=H₀^(2p−2)
and the same external radius. -/
theorem grade_bounds :
    ((G.vectorCylinderField P).normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanShift p) ∧
    ((G.vectorDerivativeCylinderField P).normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanShift p) ∧
    ((G.pressureGradientCylinderField P).normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanShift p) := by
  have hc : 0 < S.H0^(2*p-2) := pow_pos S.H0_pos _
  have hf : F.WordBound 6 R (1*S.H0^(2*p-2)) (meanForceShift p) := by
    have hh := hforce.of_normalized_const D.T_pos.le (S.H0^(2*p-2)) hc
    simpa only [mul_one,one_mul] using hh
  obtain ⟨hv,ht,hπ⟩ := L.grade_profile_bounds P G F p (meanForceShift p) 1 S.H0
    zero_le_one S.H0_pos.le hf
  simp only [one_mul] at hv ht hπ
  have hroom : meanForceShift p+3+1 ≤ meanShift p := by
    dsimp only [meanForceShift,meanShift]
    omega
  refine ⟨?_,?_,?_⟩
  · exact (hv.normalize_const D.T_pos.le (S.H0^(2*p-2)) hc).absorb_amplitude_to
      L.radius_bounds.1 L.costs_nonneg.1 W.velocity hroom
  · exact (ht.normalize_const D.T_pos.le (S.H0^(2*p-2)) hc).absorb_amplitude_to
      L.radius_bounds.1 L.costs_nonneg.2.1 W.derivative hroom
  · exact (hπ.normalize_const D.T_pos.le (S.H0^(2*p-2)) hc).absorb_amplitude_to
      L.radius_bounds.1 L.costs_nonneg.2.2.2 W.pressureGradient hroom

theorem vector_grade_bound :
    ((G.vectorCylinderField P).normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanShift p) := (L.grade_bounds W S G F p hp hforce).1

theorem derivative_grade_bound :
    ((G.vectorDerivativeCylinderField P).normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanShift p) := (L.grade_bounds W S G F p hp hforce).2.1

theorem pressure_gradient_grade_bound :
    ((G.pressureGradientCylinderField P).normalized D.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanShift p) := (L.grade_bounds W S G F p hp hforce).2.2

end EulerMeanPacketProvider.Budget
end
end EulerChunkUnit

section EulerChunkUnit

/-! One complete quantitative recursion step, using the actual mean and joined transverse solvers. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileBudget

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerPacketShiftArithmetic EulerParameterWordGevrey

theorem joinedStep
    {P : ℝ} [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D : EulerTransversePacketProvider.Data U) (hTime : M.T = D.T)
    (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
    (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
    (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
    (N : EulerTransversePacketJoin.NormalBudget D 6 L.R)
    (W : EulerTransversePacketJoin.Budget.GradeGuards (P := P) L N)
    (LM : EulerMeanPacketProvider.Budget M 6 L.R)
    (WM : EulerMeanPacketProvider.Budget.GradeGuards LM)
    {O : Operators} (C : CoefficientData P M.T O) (BC : CoefficientBudget C)
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M)
    (hhigh : O.highSolve = EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B)
    (hcorrector : O.curlCorrector = D.curlCorrector P)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
    (S : Scales (Icc (0 : ℝ) M.T))
    {p : ℕ} {a : ℕ → Profile} (hp : 2 ≤ p)
    (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i))
    (hG : ∀ i (hi : i < p), 1 ≤ i → ProfileBudget (G i hi) S L.R i)
    (hc₀ : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
      inner ℝ (O.normal (t,(x,θ))) ((a i).high (t,(x,θ))) = 0)
    (c : ℝ) (hc : 0 < c)
    (hprofile : timeProfileChange (S.high p) hTime = c • L.fullProfile)
    (H : ProfileRegularity P M.T M.T_pos.le D.support (EulerPacketProfileRecursion.step O p a)) :
    ProfileBudget H S L.R p := by
  let F := ProfileRegularity.prefixFields G
  let V := G (p-1) (by omega)
  have hV := hG (p-1) (by omega) (by omega)
  have BF : PrefixBound F M.T_pos.le S L.R := {
    high := fun i hi hi1 => (hG i hi hi1).high
    mean := fun i hi hi2 => (hG i hi (by omega)).mean
    corrector := fun i hi hi1 => (hG i hi hi1).corrector
  }
  have hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
      (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)) := fun i hi => (G i hi).mean_angle
  let MF := F.meanForce C (by omega) M.T_pos V.correctorDerivative V.corrector_time V.pressure
  have hMF : (MF.normalized M.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 L.R 1 (meanForceShift p) :=
    BF.meanForce_bound hp M.T_pos V.correctorDerivative V.corrector_time V.pressure BC
      hV.correctorDerivative hV.pressure L.radius_bounds.1 hRc hcost hc₀ hB₁ hA hB
  let hm : Nonempty (EulerMeanPacketProvider.Forcing M (meanForce O p a)) :=
    ⟨F.meanForcing M C (by omega) V.correctorDerivative V.corrector_time V.pressure⟩
  let GM := Classical.choice hm
  have hMeanSolve : O.meanSolve (meanForce O p a) = (GM.vector,GM.scalar) := by
    rw [hmean,EulerMeanPacketProvider.meanSolve_of_admissible M _ hm]
  let newMean : Field P M.T (meanResult O p a).1 := (GM.vectorCylinderField P).congr
    (fun t x θ => by change (O.meanSolve (meanForce O p a)).1 _ = _; rw [hMeanSolve])
  have hmBounds := LM.grade_bounds WM S GM MF p hp hMF
  have hNew : (newMean.normalized M.T_pos.le (S.mean p) (S.mean_pos p)).WordBound
      6 L.R 1 (meanShift p) := hmBounds.1.of_path_eq _ rfl
  let HF := F.highForce C hp M.T_pos V.correctorDerivative V.corrector_time V.pressure newMean
  have hHF : (HF.normalized M.T_pos.le (S.high p) (S.high_pos p)).WordBound
      6 L.R 1 (highForceShift p) :=
    BF.highForce_bound hp M.T_pos V.correctorDerivative V.corrector_time V.pressure BC
      hV.correctorDerivative hV.pressure L.radius_bounds.1 hRc hcost hc₀ hB₁ hA hB newMean hNew
  let hh : Nonempty (EulerTransversePacketProvider.Forcing P D (highForce O p a)) :=
    ⟨F.highForcing M D hTime C hp V.correctorDerivative V.corrector_time V.pressure hmean
      (ProfileRegularity.prefixLocality G) V.pressure_zero⟩
  let GH := Classical.choice hh
  let hg := smul_profile_pos L.fullProfile L.fullProfile_pos c hc
  have hHFD : ((HF.changeTime hTime).normalized D.T_pos.le (c • L.fullProfile) hg).WordBound
      6 L.R 1 (highForceShift p) :=
    hHF.normalized_changeTime M.T_pos.le (S.high p) (S.high_pos p) hTime D.T_pos.le
      (c • L.fullProfile) hg hprofile
  have hj := L.grade_bounds N W GH (HF.changeTime hTime) c hc p hp hHFD
  have hback : timeProfileChange (c • L.fullProfile) hTime.symm = S.high p := by
    rw [← hprofile,timeProfileChange_roundtrip]
  have hv := hj.1.normalized_changeTime D.T_pos.le (c • L.fullProfile) hg
    hTime.symm M.T_pos.le (S.high p) (S.high_pos p) hback
  have hvt := hj.2.1.normalized_changeTime D.T_pos.le (c • L.fullProfile) hg
    hTime.symm M.T_pos.le (S.high p) (S.high_pos p) hback
  have hcv := hj.2.2.1.normalized_changeTime D.T_pos.le (c • L.fullProfile) hg
    hTime.symm M.T_pos.le (S.high p) (S.high_pos p) hback
  have hct := hj.2.2.2.1.normalized_changeTime D.T_pos.le (c • L.fullProfile) hg
    hTime.symm M.T_pos.le (S.high p) (S.high_pos p) hback
  have hpv := hj.2.2.2.2.normalized_changeTime D.T_pos.le (c • L.fullProfile) hg
    hTime.symm M.T_pos.le (S.high p) (S.high_pos p) hback
  have hHighSolve : O.highSolve (highForce O p a) =
      (EulerTransversePacketJoin.vector τ hτ hτT B GH,EulerTransversePacketJoin.scalar τ hτ hτT B GH) := by
    rw [hhigh]
    exact EulerTransversePacketJoin.highSolve_eq τ hτ hτT B GH
  have hHighVal : (EulerPacketProfileRecursion.step O p a).high =
      EulerTransversePacketJoin.vector τ hτ hτT B GH := congrArg Prod.fst hHighSolve
  have hMeanVal : (EulerPacketProfileRecursion.step O p a).mean = GM.vector := congrArg Prod.fst hMeanSolve
  have hCorrectorVal : (EulerPacketProfileRecursion.step O p a).corrector =
      D.curlCorrector P (EulerTransversePacketJoin.vector τ hτ hτT B GH) := by
    change O.curlCorrector (O.highSolve (highForce O p a)).1 = _
    rw [hcorrector,hHighSolve]
  have hPressureVal : pressureGradient (EulerPacketProfileRecursion.step O p a).highPressure =
      pressureGradient (EulerTransversePacketJoin.scalar τ hτ hτT B GH) :=
    congrArg pressureGradient (congrArg Prod.snd hHighSolve)
  let highBase : Field P M.T (EulerPacketProfileRecursion.step O p a).high :=
    ((EulerTransversePacketJoin.vectorField τ hτ hτT B GH).changeTime hTime.symm).congr
      (fun t x θ => congrFun hHighVal (t,(x,θ)))
  let meanBase : Field P M.T (EulerPacketProfileRecursion.step O p a).mean :=
    (GM.vectorCylinderField P).congr (fun t x θ => congrFun hMeanVal (t,(x,θ)))
  let correctorBase : Field P M.T (EulerPacketProfileRecursion.step O p a).corrector :=
    ((EulerTransversePacketJoin.correctorField τ hτ hτT B GH).changeTime hTime.symm).congr
      (fun t x θ => congrFun hCorrectorVal (t,(x,θ)))
  have hHighTime : TimeDerivative M.T_pos.le highBase
      ((EulerTransversePacketJoin.vectorDerivativeField τ hτ hτT B GH).changeTime hTime.symm) :=
    (EulerTransversePacketJoin.vectorField τ hτ hτT B GH).changeTime_derivative
      (EulerTransversePacketJoin.vectorDerivativeField τ hτ hτT B GH) hTime.symm D.T_pos.le M.T_pos.le
      (EulerTransversePacketJoin.vectorField_time τ hτ hτT B GH)
  have hMeanTime : TimeDerivative M.T_pos.le meanBase (GM.vectorDerivativeCylinderField P) :=
    GM.vectorCylinderField_time P
  have hCorrectorTime : TimeDerivative M.T_pos.le correctorBase
      ((EulerTransversePacketJoin.correctorDerivativeField τ hτ hτT B GH).changeTime hTime.symm) :=
    (EulerTransversePacketJoin.correctorField τ hτ hτT B GH).changeTime_derivative
      (EulerTransversePacketJoin.correctorDerivativeField τ hτ hτT B GH) hTime.symm D.T_pos.le M.T_pos.le
      (EulerTransversePacketJoin.correctorField_time τ hτ hτT B GH)
  exact {
    high := hv.normalized_of_raw_eq H.high M.T_pos.le (S.high p) (S.high_pos p)
      (fun t x θ => congrFun hHighVal (t,(x,θ)))
    highDerivative := hvt.normalized_of_raw_eq H.highDerivative M.T_pos.le (S.high p) (S.high_pos p)
      (TimeDerivative.raw_eq (hT := M.T_pos) H.high_time hHighTime)
    mean := hmBounds.1.normalized_of_raw_eq H.mean M.T_pos.le (S.mean p) (S.mean_pos p)
      (fun t x θ => congrFun hMeanVal (t,(x,θ)))
    meanDerivative := hmBounds.2.1.normalized_of_raw_eq H.meanDerivative M.T_pos.le (S.mean p) (S.mean_pos p)
      (TimeDerivative.raw_eq (hT := M.T_pos) H.mean_time hMeanTime)
    corrector := hcv.normalized_of_raw_eq H.corrector M.T_pos.le (S.high p) (S.high_pos p)
      (fun t x θ => congrFun hCorrectorVal (t,(x,θ)))
    correctorDerivative := hct.normalized_of_raw_eq H.correctorDerivative M.T_pos.le (S.high p) (S.high_pos p)
      (TimeDerivative.raw_eq (hT := M.T_pos) H.corrector_time hCorrectorTime)
    pressure := hpv.normalized_of_raw_eq H.pressure M.T_pos.le (S.high p) (S.high_pos p)
      (fun t x θ => congrFun hPressureVal (t,(x,θ)))
  }

end EulerPacketCylinderField.ProfileBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Quantitative profile estimates do not depend on the particular regularity witness. -/

namespace EulerPacketCylinderField.ProfileBudget

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {support support' : Set Space}
  {a b : Profile} {G : ProfileRegularity P T hT support a}
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} {p : ℕ}

theorem of_profile_eq (hG : ProfileBudget G S R p) (hTpos : 0 < T)
    (H : ProfileRegularity P T hT support' b) (he : a = b) : ProfileBudget H S R p := by
  subst b
  exact hG.transfer hTpos H

end EulerPacketCylinderField.ProfileBudget
end EulerChunkUnit

section EulerChunkUnit

/-! One positive growth profile and one scalar amplitude determine all grade profiles. -/

noncomputable section

namespace EulerPacketCylinderField

open Set

theorem timeProfileChange_smul {T T' : ℝ} (g : C(Icc (0 : ℝ) T,ℝ)) (h : T = T') (c : ℝ) :
    timeProfileChange (c • g) h = c • timeProfileChange g h := by
  subst T'
  rfl

end EulerPacketCylinderField

namespace EulerPacketTimeProfile.Scales

open Set EulerPacketCylinderField

theorem high_eq_smul_growth {K : Type*} [TopologicalSpace K] (S : Scales K) (p : ℕ) :
    S.high p = meanScale S.H0 p • S.growth := by
  apply ContinuousMap.ext
  intro t
  change S.growth t*meanScale S.H0 p = meanScale S.H0 p*S.growth t
  exact mul_comm _ _

theorem high_timeProfile_eq {T T' : ℝ} (S : Scales (Icc (0 : ℝ) T))
    (h : T = T') (g : C(Icc (0 : ℝ) T',ℝ)) (α : ℝ)
    (hgrowth : timeProfileChange S.growth h = α • g) (p : ℕ) :
    timeProfileChange (S.high p) h = (α*meanScale S.H0 p) • g := by
  rw [high_eq_smul_growth,timeProfileChange_smul,hgrowth,smul_smul,mul_comm]

def ofTimeProfile {T T' : ℝ} (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (h : T = T') (α : ℝ) (hα : 0 < α) : Scales (Icc (0 : ℝ) T') :=
  ofGrowth (α • timeProfileChange g h)
    (fun t => mul_pos hα (timeProfileChange_pos g hg h t))

theorem ofTimeProfile_growth {T T' : ℝ} (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (h : T = T') (α : ℝ) (hα : 0 < α) :
    timeProfileChange (ofTimeProfile g hg h α hα).growth h.symm = α • g := by
  change timeProfileChange (α • timeProfileChange g h) h.symm = α • g
  rw [timeProfileChange_smul,timeProfileChange_roundtrip]

theorem ofTimeProfile_high {T T' : ℝ} (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (h : T = T') (α : ℝ) (hα : 0 < α) (p : ℕ) :
    timeProfileChange ((ofTimeProfile g hg h α hα).high p) h.symm =
      (α*meanScale (ofTimeProfile g hg h α hα).H0 p) • g :=
  high_timeProfile_eq (ofTimeProfile g hg h α hα) h.symm g α
    (ofTimeProfile_growth g hg h α hα) p

theorem gradeFactor_pos {K : Type*} [TopologicalSpace K] (S : Scales K)
    (α : ℝ) (hα : 0 < α) (p : ℕ) : 0 < α*meanScale S.H0 p :=
  mul_pos hα (meanScale_pos S.H0 S.H0_pos p)

end EulerPacketTimeProfile.Scales
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine recursion step using the full history/forward transverse inverse. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileRegularity

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  {O : Operators} (C : CoefficientData P M.T O)
  (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M)
  (hhigh : O.highSolve = EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B)
  (hcorrector : O.curlCorrector = D.curlCorrector P)
  {p : ℕ} {a : ℕ → Profile}

def joinedStep (hp : 2 ≤ p)
    (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i)) :
    ProfileRegularity P M.T M.T_pos.le D.support (EulerPacketProfileRecursion.step O p a) := by
  let F := prefixFields G
  let W := G (p-1) (by omega)
  let hm : Nonempty (EulerMeanPacketProvider.Forcing M (EulerPacketProfileRecursion.meanForce O p a)) :=
    ⟨F.meanForcing M C (by omega) W.correctorDerivative W.corrector_time W.pressure⟩
  let hh : Nonempty (EulerTransversePacketProvider.Forcing P D (EulerPacketProfileRecursion.highForce O p a)) :=
    ⟨F.highForcing M D hT C hp W.correctorDerivative W.corrector_time W.pressure hmean
      (prefixLocality G) W.pressure_zero⟩
  let GM := Classical.choice hm
  let GH := Classical.choice hh
  let high : Field P M.T (EulerPacketProfileRecursion.step O p a).high :=
    ((EulerTransversePacketJoin.vectorField τ hτ hτT B GH).changeTime hT.symm).congr (fun _ _ _ => by
      change (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 _ = _
      rw [hhigh,EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B hh])
  let mean : Field P M.T (EulerPacketProfileRecursion.step O p a).mean :=
    (GM.vectorCylinderField P).congr (fun _ _ _ => by
      change (O.meanSolve (EulerPacketProfileRecursion.meanForce O p a)).1 _ = _
      rw [hmean,EulerMeanPacketProvider.meanSolve_of_admissible M _ hm])
  let corrector : Field P M.T (EulerPacketProfileRecursion.step O p a).corrector :=
    ((EulerTransversePacketJoin.correctorField τ hτ hτT B GH).changeTime hT.symm).congr (fun _ _ _ => by
      change O.curlCorrector (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 _ = _
      rw [hcorrector,hhigh,EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B hh])
  let pressure : Field P M.T (pressureGradient (EulerPacketProfileRecursion.step O p a).highPressure) :=
    ((EulerTransversePacketJoin.scalarGradientField τ hτ hτT B GH).changeTime hT.symm).congr
      (fun _ _ _ => by
        change pressureGradient (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).2 _ = _
        rw [hhigh,EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B hh])
  refine {
    high := high
    mean := mean
    corrector := corrector
    pressure := pressure
    high_t := EulerTransversePacketJoin.vectorDerivative τ hτ hτT B GH
    mean_t := GM.vectorDerivative
    corrector_t := EulerTransversePacketJoin.correctorDerivative τ hτ hτT B GH
    highDerivative := (EulerTransversePacketJoin.vectorDerivativeField τ hτ hτT B GH).changeTime hT.symm
    meanDerivative := GM.vectorDerivativeCylinderField P
    correctorDerivative := (EulerTransversePacketJoin.correctorDerivativeField τ hτ hτT B GH).changeTime hT.symm
    high_time := ?_
    mean_time := ?_
    corrector_time := ?_
    high_zero := ?_
    corrector_zero := ?_
    pressure_zero := ?_
    mean_angle := ?_
  }
  · exact (EulerTransversePacketJoin.vectorField τ hτ hτT B GH).changeTime_derivative
      (EulerTransversePacketJoin.vectorDerivativeField τ hτ hτT B GH) hT.symm
      D.T_pos.le M.T_pos.le (EulerTransversePacketJoin.vectorField_time τ hτ hτT B GH)
  · exact GM.vectorCylinderField_time P
  · exact (EulerTransversePacketJoin.correctorField τ hτ hτT B GH).changeTime_derivative
      (EulerTransversePacketJoin.correctorDerivativeField τ hτ hτT B GH) hT.symm
      D.T_pos.le M.T_pos.le (EulerTransversePacketJoin.correctorField_time τ hτ hτT B GH)
  · intro t x hx θ
    change (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 (t,(x,θ)) = 0
    rw [hhigh,EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B hh]
    exact EulerTransversePacketJoin.vector_zero_outside τ hτ hτT B GH t x hx θ
  · intro t x hx θ
    change O.curlCorrector (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 (t,(x,θ)) = 0
    rw [hcorrector,hhigh,EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B hh]
    let td : Icc (0 : ℝ) D.T := ⟨t,by rw [← hT]; exact t.property⟩
    exact (EulerTransversePacketJoin.curlCorrector_eq τ hτ hτT B GH td x θ).trans
      (EulerTransversePacketJoin.corrector_zero_outside τ hτ hτT B GH t x hx θ)
  · intro t x hx θ
    change pressureGradient (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).2 (t,(x,θ)) = 0
    rw [hhigh,EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B hh]
    let td : Icc (0 : ℝ) D.T := ⟨t,by rw [← hT]; exact t.property⟩
    exact pressureGradient_zero_outside (EulerTransversePacketJoin.scalar τ hτ hτT B GH) t
      D.support D.support_compact.isClosed (EulerTransversePacketJoin.scalar_zero_outside τ hτ hτT B GH td) x hx θ
  · intro t x θ
    change (O.meanSolve (EulerPacketProfileRecursion.meanForce O p a)).1 (t,(x,θ)) =
      (O.meanSolve (EulerPacketProfileRecursion.meanForce O p a)).1 (t,(x,0))
    rw [hmean,EulerMeanPacketProvider.meanSolve_of_admissible M _ hm]
    exact GM.vector_angle_independent t x θ 0

end EulerPacketCylinderField.ProfileRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-! All-grade admissibility for the actual history/forward packet recursion. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  {O : Operators} (C : CoefficientData P M.T O)
  (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M)
  (hhigh : O.highSolve = EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B)
  (hcorrector : O.curlCorrector = D.curlCorrector P)
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)

include hT τ hτ hτT B C hmean hhigh hcorrector hprimary in
theorem joined_profiles_regular (p : ℕ) :
    Nonempty (ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary p)) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp0 : p = 0
    · subst p
      rw [profiles_zero]
      exact ⟨ProfileRegularity.zero P M.T M.T_pos.le D.support⟩
    by_cases hp1 : p = 1
    · subst p
      rw [profiles_one]
      exact ⟨hprimary⟩
    have hp : 2 ≤ p := by omega
    let G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary i) :=
      fun i hi => Classical.choice (ih i hi)
    rw [profiles_step O primary p hp]
    exact ⟨ProfileRegularity.joinedStep M D hT τ hτ hτT B C hmean hhigh hcorrector hp G⟩

def joinedProfileWitness (p : ℕ) :
    ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary p) :=
  Classical.choice (joined_profiles_regular M D hT τ hτ hτT B C hmean hhigh hcorrector primary hprimary p)

def joined_profiles_meanForcing (p : ℕ) (hp : 2 ≤ p) :
    EulerMeanPacketProvider.Forcing M (meanForce O p (profiles O primary)) := by
  let G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary i) :=
    fun i _ => joinedProfileWitness M D hT τ hτ hτT B C hmean hhigh hcorrector primary hprimary i
  let F := ProfileRegularity.prefixFields G
  let W := G (p-1) (by omega)
  exact F.meanForcing M C (by omega) W.correctorDerivative W.corrector_time W.pressure

def joined_profiles_highForcing (p : ℕ) (hp : 2 ≤ p) :
    EulerTransversePacketProvider.Forcing P D (highForce O p (profiles O primary)) := by
  let G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary i) :=
    fun i _ => joinedProfileWitness M D hT τ hτ hτT B C hmean hhigh hcorrector primary hprimary i
  let F := ProfileRegularity.prefixFields G
  let W := G (p-1) (by omega)
  exact F.highForcing M D hT C hp W.correctorDerivative W.corrector_time W.pressure hmean
    (ProfileRegularity.prefixLocality G) W.pressure_zero

end EulerPacketCylinderField
end
end EulerChunkUnit


