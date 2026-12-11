-- Prove2me | Definitions.hex_5c.hex_00.Def_EulerChunk3641_016fau
-- name    : EulerChunk3641_016fau
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:11:33.825033+00:00
-- url     : https://prove2.me/theorems/5c004d9f-ed3c-555b-afa2-d2a0812ea0de
-- title:
--   EulerChunk3641_016fau
-- statement:
--   EulerChunk3641_016fau is the next chunk of the Euler development after EulerChunk3641_016ebu, importing only the published Def_EulerChunk3641_016ebu module. It contains the JointOdd units, splitting the former monolith at section boundaries for server-feasible verification.

import Definitions.hex_ab.hex_2a.Def_EulerChunk3641_016ebu
section EulerChunkUnit

/-! The actual spatial derivatives and nonlinear jet terms preserve joint odd velocity parity. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

abbrev JointOdd (T : ℝ) (raw : VectorField) : Prop :=
  ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ))

namespace JointOdd

variable {T : ℝ} {f g : VectorField}

theorem zero (T : ℝ) : JointOdd T (0 : VectorField) := by
  intro t x θ
  simp only [Pi.zero_apply,neg_zero]

theorem add (hf : JointOdd T f) (hg : JointOdd T g) : JointOdd T (f+g) := by
  intro t x θ
  simp only [Pi.add_apply,hf t x θ,hg t x θ,neg_add]

theorem neg (hf : JointOdd T f) : JointOdd T (-f) := by
  intro t x θ
  simp only [Pi.neg_apply,hf t x θ]

theorem sub (hf : JointOdd T f) (hg : JointOdd T g) : JointOdd T (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem congr (hf : JointOdd T f)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, g (t,(x,θ)) = f (t,(x,θ))) : JointOdd T g := by
  intro t x θ
  rw [he,he,hf]

end JointOdd

variable {P T : ℝ} [Fact (0 < P)]

theorem Field.raw_fderiv_even_of_odd {raw : VectorField} (G : Field P T raw)
    (hodd : JointOdd T raw) (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    fderiv ℝ (fun y : LiftTangent => raw (t,y)) (-x,-θ) =
      fderiv ℝ (fun y : LiftTangent => raw (t,y)) (x,θ) := by
  have hf := G.raw_smooth t
  have he : (fun y : LiftTangent => raw (t,-y)) =
      fun y : LiftTangent => -raw (t,y) := funext (fun y => hodd t y.1 y.2)
  have h₁ := ((hf.differentiable (by simp) (-(x,θ))).hasFDerivAt).comp (x,θ)
    ((hasFDerivAt_id (𝕜 := ℝ) (x,θ)).neg)
  have h₂ := ((hf.differentiable (by simp) (x,θ)).hasFDerivAt).neg
  have hfd : fderiv ℝ (fun y : LiftTangent => -raw (t,y)) (x,θ) =
      -fderiv ℝ (fun y : LiftTangent => raw (t,y)) (x,θ) := h₂.fderiv
  have hd : -fderiv ℝ (fun y : LiftTangent => raw (t,y)) (x,θ) =
      -fderiv ℝ (fun y : LiftTangent => raw (t,y)) (-(x,θ)) := by
    simpa only [Function.comp_def,he,hfd,comp_neg,comp_id] using h₁.fderiv
  exact neg_injective hd.symm

namespace SpatialJetField

variable {J K : Domain → VectorJet} (H : SpatialJetField P T K)

include H

theorem spatial_even_of_value_odd (hK : JointOdd T (fun z => (K z).1))
    (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) (v : SpatialDomain) :
    (K (t,(-x,-θ))).2 (0,v) = (K (t,(x,θ))).2 (0,v) := by
  have hr : JointOdd T H.raw := by
    intro s y η
    rw [← H.value_eq,← H.value_eq]
    exact hK s y η
  rw [H.spatial_eq,H.spatial_eq,H.field.raw_fderiv_even_of_odd hr t x θ]

theorem slowAdvection_odd (inverse : Domain → Space →L[ℝ] Space)
    (hI : ∀ (t : Icc (0 : ℝ) T) x θ, inverse (t,(-x,-θ)) = inverse (t,(x,θ)))
    (hJ : JointOdd T (fun z => (J z).1)) (hK : JointOdd T (fun z => (K z).1)) :
    JointOdd T (fun z => EulerPacketPointJets.slowAdvection (inverse z) (J z) (K z)) := by
  intro t x θ
  have hD : (K (t,(-x,-θ))).2.comp spatialInjection =
      (K (t,(x,θ))).2.comp spatialInjection := by
    apply ContinuousLinearMap.ext
    intro v
    exact H.spatial_even_of_value_odd hK t x θ (v,0)
  change ((K (t,(-x,-θ))).2.comp spatialInjection) (inverse (t,(-x,-θ)) (J (t,(-x,-θ))).1) =
    -((K (t,(x,θ))).2.comp spatialInjection) (inverse (t,(x,θ)) (J (t,(x,θ))).1)
  have hj : (J (t,(-x,-θ))).1 = -(J (t,(x,θ))).1 := hJ t x θ
  rw [hD,hI t x θ,hj,map_neg,map_neg]

theorem fastAdvection_odd (normal : VectorField)
    (hN : ∀ (t : Icc (0 : ℝ) T) x θ, normal (t,(-x,-θ)) = normal (t,(x,θ)))
    (hJ : JointOdd T (fun z => (J z).1)) (hK : JointOdd T (fun z => (K z).1)) :
    JointOdd T (fun z => EulerPacketPointJets.fastAdvection (normal z) (J z) (K z)) := by
  intro t x θ
  change inner ℝ (normal (t,(-x,-θ))) (J (t,(-x,-θ))).1 • (K (t,(-x,-θ))).2 (0,(0,1)) =
    -(inner ℝ (normal (t,(x,θ))) (J (t,(x,θ))).1 • (K (t,(x,θ))).2 (0,(0,1)))
  have hj : (J (t,(-x,-θ))).1 = -(J (t,(x,θ))).1 := hJ t x θ
  rw [hN t x θ,hj,H.spatial_even_of_value_odd hK t x θ (0,1),inner_neg_right,neg_smul]

end SpatialJetField

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal angular averaging preserves the joint odd parity of a genuine periodic field. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set EulerSmoothLimit EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

include G in
theorem angleMean_odd (hodd : JointOdd T raw) :
    JointOdd T (EulerPacketProfileRecursion.angleMean P raw) := by
  intro t x θ
  have he : (fun s : ℝ => raw (t,(-x,s))) = fun s : ℝ => -raw (t,(x,-s)) := by
    funext s
    simpa only [neg_neg] using hodd t x (-s)
  have hs := (G.raw_periodic t x).intervalIntegral_add_eq (-P) 0
  simp only [neg_add_cancel,zero_add] at hs
  change P⁻¹ • (∫ s in (0 : ℝ)..P,raw (t,(-x,s))) =
    -(P⁻¹ • (∫ s in (0 : ℝ)..P,raw (t,(x,s))))
  rw [he,intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg (f := fun s : ℝ => raw (t,(x,s))),neg_zero,hs,smul_neg]

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal recursive force preserves joint odd parity from its actual prefix data. -/

noncomputable section

namespace EulerPacketCylinderField

open Set Finset EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion EulerFiniteGrades

structure PrefixOdd (T : ℝ) (p : ℕ) (a : ℕ → Profile) : Prop where
  high : ∀ i, i < p → JointOdd T (a i).high
  mean : ∀ i, i < p → JointOdd T (a i).mean
  corrector : ∀ i, i < p → JointOdd T (a i).corrector

theorem JointOdd.convolution {T : ℝ} (M n : ℕ) (f : ℕ → ℕ → VectorField)
    (hf : ∀ i j, JointOdd T (f i j)) :
    JointOdd T (fun z => ∑ i ∈ range (M+1), ∑ j ∈ range (M+1),
      if i+j=n then f i j z else 0) := by
  intro t x θ
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i+j=n
  · simp only [h,ite_true,hf i j t x θ]
  · simp only [h,ite_false,neg_zero]

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

theorem PrefixOdd.knownJet_value_odd (H : PrefixOdd T p a) (hp : 1 ≤ p) (i : ℕ) :
    JointOdd T (fun z => (knownJets O p a z i).1) := by
  intro t x θ
  by_cases hi : i < p
  · by_cases hz : i = 0
    · subst i
      simp [knownJets,history,velocityJet,show (0 : ℕ) < p by omega]
    · simp only [knownJets,history,hi,ite_true,velocityJet,hz,ite_false]
      change (a i).high (t,(-x,-θ)) + (a i).mean (t,(-x,-θ)) +
        (a (i-1)).corrector (t,(-x,-θ)) =
          -((a i).high (t,(x,θ)) + (a i).mean (t,(x,θ)) + (a (i-1)).corrector (t,(x,θ)))
      rw [H.high i hi,H.mean i hi,H.corrector (i-1) (by omega),neg_add,neg_add]
  · by_cases he : i = p
    · subst i
      simpa [knownJets,history,slicedJet] using H.corrector (p-1) (by omega) t x θ
    · simp only [knownJets,history,hi,ite_false,he,Prod.fst_zero,neg_zero]

theorem PrefixFields.nonlinear_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (hp : 1 ≤ p)
    (hI : ∀ (t : Icc (0 : ℝ) T) x θ, O.inverseFrame (t,(-x,-θ)) = O.inverseFrame (t,(x,θ)))
    (hN : ∀ (t : Icc (0 : ℝ) T) x θ, O.normal (t,(-x,-θ)) = O.normal (t,(x,θ))) :
    JointOdd T (fun z => nonlinearGrade (p+1) p (O.inverseFrame z) (O.normal z) (knownJets O p a z)) := by
  have hs (i j : ℕ) := (F.knownJet O hp j).slowAdvection_odd O.inverseFrame hI
    (H.knownJet_value_odd (O := O) hp i) (H.knownJet_value_odd (O := O) hp j)
  have ha (i j : ℕ) := (F.knownJet O hp j).fastAdvection_odd O.normal hN
    (H.knownJet_value_odd (O := O) hp i) (H.knownJet_value_odd (O := O) hp j)
  exact (JointOdd.convolution (p+1) p _ hs).add (JointOdd.convolution (p+1) (p+1) _ ha)

theorem PrefixFields.knownForce_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (C : CoefficientData P T O) (hp : 1 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (hpressure : JointOdd T (pressureGradient (a (p-1)).highPressure))
    (hI : ∀ (t : Icc (0 : ℝ) T) x θ, O.inverseFrame (t,(-x,-θ)) = O.inverseFrame (t,(x,θ)))
    (hM : ∀ (t : Icc (0 : ℝ) T) x θ, O.strain (t,(-x,-θ)) = O.strain (t,(x,θ)))
    (hN : ∀ (t : Icc (0 : ℝ) T) x θ, O.normal (t,(-x,-θ)) = O.normal (t,(x,θ))) :
    JointOdd T (EulerPacketProfileRecursion.knownForce O p a) := by
  have hC := H.corrector (p-1) (by omega)
  have ht : JointOdd T corrector_t :=
    (F.corrector (p-1) (by omega)).timeDerivative_odd Ct hT hCt hC
  have hL : JointOdd T (fun z => linearPart (O.strain z) (slicedJet O.interval (a (p-1)).corrector z)) := by
    intro t x θ
    change (slicedJet O.interval (a (p-1)).corrector (t,(-x,-θ))).2 timeDirection +
      O.strain (t,(-x,-θ)) ((a (p-1)).corrector (t,(-x,-θ))) =
        -((slicedJet O.interval (a (p-1)).corrector (t,(x,θ))).2 timeDirection +
          O.strain (t,(x,θ)) ((a (p-1)).corrector (t,(x,θ))))
    simp only [C.interval_eq,(F.corrector (p-1) (by omega)).slicedJet_temporal hT Ct hCt,
      ht t x θ,hM t x θ,hC t x θ,map_neg,neg_add]
  have hQ : JointOdd T (fun z => slowPressure (O.inverseFrame z) (pressureJet (a (p-1)).highPressure z)) := by
    intro t x θ
    change (O.inverseFrame (t,(-x,-θ))).adjoint (pressureGradient (a (p-1)).highPressure (t,(-x,-θ))) =
      -((O.inverseFrame (t,(x,θ))).adjoint (pressureGradient (a (p-1)).highPressure (t,(x,θ))))
    rw [hI,hpressure,map_neg]
  exact ((hL.add hQ).add (F.nonlinear_odd H hp hI hN)).neg

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual mean step and literal high-force expression preserve joint odd parity. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

structure CoefficientEven (T : ℝ) (O : Operators) : Prop where
  inverse : ∀ (t : Icc (0 : ℝ) T) x θ, O.inverseFrame (t,(-x,-θ)) = O.inverseFrame (t,(x,θ))
  strain : ∀ (t : Icc (0 : ℝ) T) x θ, O.strain (t,(-x,-θ)) = O.strain (t,(x,θ))
  normal : ∀ (t : Icc (0 : ℝ) T) x θ, O.normal (t,(-x,-θ)) = O.normal (t,(x,θ))

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

theorem PrefixFields.meanForce_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (C : CoefficientData P T O) (E : CoefficientEven T O) (hp : 1 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
    (hpressure : JointOdd T (pressureGradient (a (p-1)).highPressure)) :
    JointOdd T (EulerPacketProfileRecursion.meanForce O p a) := by
  have hk := F.knownForce_odd H C hp hT Ct hCt hpressure E.inverse E.strain E.normal
  have hm := (F.knownForce C hp hT Ct hCt pressure).angleMean_odd hk
  simpa only [EulerPacketProfileRecursion.meanForce,C.period_eq] using hm

theorem PrefixFields.highForce_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (C : CoefficientData P T O) (E : CoefficientEven T O) (hp : 2 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
    (hpressure : JointOdd T (pressureGradient (a (p-1)).highPressure))
    (hnewMean : JointOdd T (meanResult O p a).1) :
    JointOdd T (EulerPacketProfileRecursion.highForce O p a) := by
  have hk := F.knownForce_odd H C (by omega) hT Ct hCt hpressure E.inverse E.strain E.normal
  have hm := F.meanForce_odd H C E (by omega) hT Ct hCt pressure hpressure
  have hB : JointOdd T (fun z => (slicedJet O.interval (meanResult O p a).1 z).1) := hnewMean
  have hA : JointOdd T (fun z => (slicedJet O.interval (a 1).high z).1) := H.high 1 (by omega)
  have ha := (SpatialJetField.ofField O.interval (F.high 1 (by omega))).fastAdvection_odd
    (J := slicedJet O.interval (meanResult O p a).1) O.normal E.normal hB hA
  exact (hk.sub hm).sub ha

theorem PrefixFields.actualMean_odd (M : EulerMeanPacketProvider.Data)
    (F : PrefixFields P M.T p a) (H : PrefixOdd M.T p a)
    (C : CoefficientData P M.T O) (E : CoefficientEven M.T O)
    (hM : EulerMeanPacketProvider.EvenData M) (hp : 1 ≤ p)
    {corrector_t : VectorField} (Ct : Field P M.T corrector_t)
    (hCt : TimeDerivative M.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P M.T (pressureGradient (a (p-1)).highPressure))
    (hpressure : JointOdd M.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M) :
    JointOdd M.T (meanResult O p a).1 := by
  have hf := F.meanForce_odd H C E hp M.T_pos Ct hCt pressure hpressure
  intro t x θ
  rw [meanResult,hmean]
  exact EulerMeanPacketProvider.meanSolve_odd M hM _ ⟨F.meanForcing M C hp Ct hCt pressure⟩
    (fun s y => by simpa only [neg_zero] using hf s y 0) t x θ

theorem PrefixFields.actualHighForce_odd (M : EulerMeanPacketProvider.Data)
    (F : PrefixFields P M.T p a) (H : PrefixOdd M.T p a)
    (C : CoefficientData P M.T O) (E : CoefficientEven M.T O)
    (hM : EulerMeanPacketProvider.EvenData M) (hp : 2 ≤ p)
    {corrector_t : VectorField} (Ct : Field P M.T corrector_t)
    (hCt : TimeDerivative M.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P M.T (pressureGradient (a (p-1)).highPressure))
    (hpressure : JointOdd M.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M) :
    JointOdd M.T (EulerPacketProfileRecursion.highForce O p a) :=
  F.highForce_odd H C E hp M.T_pos Ct hCt pressure hpressure
    (F.actualMean_odd M H C E hM (by omega) Ct hCt pressure hpressure hmean)

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint parity carried by the actual profile fields and their true time derivatives. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

structure ProfileParity (T : ℝ) (a : Profile) : Prop where
  high : JointOdd T a.high
  mean : JointOdd T a.mean
  corrector : JointOdd T a.corrector
  pressure : JointOdd T (pressureGradient a.highPressure)
  highPressure : ∀ (t : Icc (0 : ℝ) T) x θ, a.highPressure (t,(-x,-θ)) = a.highPressure (t,(x,θ))
  meanPressure : ∀ (t : Icc (0 : ℝ) T) x θ, a.meanPressure (t,(-x,-θ)) = a.meanPressure (t,(x,θ))

namespace ProfileParity

theorem zero (T : ℝ) : ProfileParity T (0 : Profile) where
  high := JointOdd.zero T
  mean := JointOdd.zero T
  corrector := JointOdd.zero T
  pressure := by
    intro t x θ
    change pressureGradient (0 : ScalarField) (t,(-x,-θ)) =
      -pressureGradient (0 : ScalarField) (t,(x,θ))
    simp [pressureGradient,pressureJet_zero]
  highPressure _ _ _ := rfl
  meanPressure _ _ _ := rfl

theorem prefixOdd {T : ℝ} {p : ℕ} {a : ℕ → Profile}
    (H : ∀ i, i < p → ProfileParity T (a i)) : PrefixOdd T p a where
  high i hi := (H i hi).high
  mean i hi := (H i hi).mean
  corrector i hi := (H i hi).corrector

theorem changeTime {T T' : ℝ} {a : Profile} (H : ProfileParity T a) (h : T = T') :
    ProfileParity T' a := by
  subst T'
  exact H

variable {P T : ℝ} [Fact (0 < P)] {S : Set Space} {a : Profile}
  (hT : 0 < T) (G : ProfileRegularity P T hT.le S a) (H : ProfileParity T a)

include H

theorem highDerivative_odd : JointOdd T G.high_t :=
  G.high.timeDerivative_odd G.highDerivative hT G.high_time H.high

theorem meanDerivative_odd : JointOdd T G.mean_t :=
  G.mean.timeDerivative_odd G.meanDerivative hT G.mean_time H.mean

theorem correctorDerivative_odd : JointOdd T G.corrector_t :=
  G.corrector.timeDerivative_odd G.correctorDerivative hT G.corrector_time H.corrector

end ProfileParity

theorem JointOdd.changeTime {T T' : ℝ} {raw : VectorField} (H : JointOdd T raw) (h : T = T') :
    JointOdd T' raw := by
  subst T'
  exact H

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The complete history/forward high inverse preserves the actual recursive symmetries. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileParity

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerLpCylinderTranslation EulerCylinderFieldReflection

variable {P : ℝ} [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  {O : Operators} (C : CoefficientData P M.T O)
  (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M)
  (hhigh : O.highSolve = EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B)
  (hcorrector : O.curlCorrector = D.curlCorrector P)
  (E : CoefficientEven M.T O) (eM : EulerMeanPacketProvider.EvenData M)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hBH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  {p : ℕ} {a : ℕ → Profile}

include hT τ hτ hτT B C hmean hhigh hcorrector E eM hSym hF hDM hBH in
theorem joinedStep (hp : 2 ≤ p)
    (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i))
    (H : ∀ i, i < p → ProfileParity M.T (a i)) :
    ProfileParity M.T (EulerPacketProfileRecursion.step O p a) := by
  let F := ProfileRegularity.prefixFields G
  let W := G (p-1) (by omega)
  have Hpre := prefixOdd H
  let hm : Nonempty (EulerMeanPacketProvider.Forcing M (EulerPacketProfileRecursion.meanForce O p a)) :=
    ⟨F.meanForcing M C (by omega) W.correctorDerivative W.corrector_time W.pressure⟩
  let hh : Nonempty (EulerTransversePacketProvider.Forcing P D (EulerPacketProfileRecursion.highForce O p a)) :=
    ⟨F.highForcing M D hT C hp W.correctorDerivative W.corrector_time W.pressure hmean
      (ProfileRegularity.prefixLocality G) W.pressure_zero⟩
  let GH := Classical.choice hh
  have hmOdd := F.meanForce_odd Hpre C E (by omega) M.T_pos W.correctorDerivative
    W.corrector_time W.pressure (H (p-1) (by omega)).pressure
  have hm0 (t : Icc (0 : ℝ) M.T) (x : Space) :
      EulerPacketProfileRecursion.meanForce O p a (t,(-x,0)) =
        -EulerPacketProfileRecursion.meanForce O p a (t,(x,0)) := by
    simpa only [neg_zero] using hmOdd t x 0
  have hhOdd : JointOdd D.T (EulerPacketProfileRecursion.highForce O p a) :=
    (F.actualHighForce_odd M Hpre C E eM hp W.correctorDerivative W.corrector_time
      W.pressure (H (p-1) (by omega)).pressure hmean).changeTime hT
  refine { high := ?_, mean := ?_, corrector := ?_, pressure := ?_, highPressure := ?_, meanPressure := ?_ }
  · intro t x θ
    let td : Icc (0 : ℝ) D.T := ⟨t,by rw [← hT]; exact t.property⟩
    change (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 (t,(-x,-θ)) =
      -(O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 (t,(x,θ))
    rw [hhigh,EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B hh]
    exact EulerTransversePacketJoin.vector_odd τ hτ hτT B GH hSym hF hDM hBH hhOdd td x θ
  · intro t x θ
    change (O.meanSolve (EulerPacketProfileRecursion.meanForce O p a)).1 (t,(-x,-θ)) =
      -(O.meanSolve (EulerPacketProfileRecursion.meanForce O p a)).1 (t,(x,θ))
    rw [hmean]
    exact EulerMeanPacketProvider.meanSolve_odd M eM _ hm hm0 t x θ
  · intro t x θ
    let td : Icc (0 : ℝ) D.T := ⟨t,by rw [← hT]; exact t.property⟩
    change O.curlCorrector (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 (t,(-x,-θ)) =
      -O.curlCorrector (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 (t,(x,θ))
    rw [hcorrector,hhigh,EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B hh]
    exact EulerTransversePacketJoin.curlCorrector_odd τ hτ hτT B GH hSym hF hDM hBH hhOdd td x θ
  · intro t x θ
    let td : Icc (0 : ℝ) D.T := ⟨t,by rw [← hT]; exact t.property⟩
    change pressureGradient (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).2 (t,(-x,-θ)) =
      -pressureGradient (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).2 (t,(x,θ))
    rw [hhigh,EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B hh]
    exact pressureGradient_odd (EulerTransversePacketJoin.scalar τ hτ hτT B GH) t
      (EulerTransversePacketJoin.scalar_smooth τ hτ hτT B GH t)
      (EulerTransversePacketJoin.scalar_even τ hτ hτT B GH hSym hF hDM hBH hhOdd td) x θ
  · intro t x θ
    let td : Icc (0 : ℝ) D.T := ⟨t,by rw [← hT]; exact t.property⟩
    change (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).2 (t,(-x,-θ)) =
      (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).2 (t,(x,θ))
    rw [hhigh,EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B hh]
    exact EulerTransversePacketJoin.scalar_even τ hτ hτT B GH hSym hF hDM hBH hhOdd td x θ
  · intro t x θ
    change (O.meanSolve (EulerPacketProfileRecursion.meanForce O p a)).2 (t,(-x,-θ)) =
      (O.meanSolve (EulerPacketProfileRecursion.meanForce O p a)).2 (t,(x,θ))
    rw [hmean]
    exact EulerMeanPacketProvider.meanSolve_even M eM _ hm hm0 t x θ

end EulerPacketCylinderField.ProfileParity
end
end EulerChunkUnit


