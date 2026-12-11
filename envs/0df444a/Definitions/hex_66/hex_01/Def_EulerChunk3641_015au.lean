-- Prove2me | Definitions.hex_66.hex_01.Def_EulerChunk3641_015au
-- name    : EulerChunk3641_015au
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:24:22.092486+00:00
-- url     : https://prove2.me/theorems/6601d4dd-b2a0-5de5-9286-5362fe674b24
-- title:
--   EulerChunk3641_015au
-- statement:
--   EulerChunk3641_015au is a chunk in the Euler development, following the published Def_EulerChunk3641_014gb2u chunk. It continues the predecessor argument in the staged cascade sequence.

import Definitions.hex_ec.hex_ad.Def_EulerChunk3641_014gb2u

section EulerChunkUnit

/-! Odd velocity and even normalized pressure for the actual mean provider. -/

noncomputable section

namespace EulerMeanPacketProvider

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanCoefficients EulerMeanVariationalInverse EulerMeanScalarPressure
  EulerMeanSmoothRepresentative EulerMeanTimeContinuousTranslation EulerMeanTimeReflection
  EulerMeanFixedReflection EulerCanonicalGraphPotential EulerVolterraConvolution
  EulerPacketProfileRecursion
open scoped ContDiff

/-- Oddness of an actual L² class transfers to its unique smooth representative. -/
theorem representative_odd_of_reflection (u : L2) (hs : SmoothOrbit u)
    (hu : reflection u = -u) (x : Space) : representative u hs (-x) = -representative u hs x := by
  have hae : (fun y => representative u hs (-y)) =ᵐ[volume] (fun y => -representative u hs y) := by
    filter_upwards [reflection_ae u, Lp.coeFn_neg u,
      measurePreserving_reflection.quasiMeasurePreserving.ae (representative_ae u hs),
      representative_ae u hs] with y h₁ h₂ h₃ h₄
    have he := congrArg (fun z : L2 => z y) hu
    rw [h₁, h₂] at he
    simpa only [Pi.neg_apply, h₃, h₄] using he
  exact congrFun (Measure.eq_of_ae_eq hae
    ((representative_smooth u hs).continuous.comp continuous_neg)
    (representative_smooth u hs).continuous.neg) x

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)
  (hD : EvenData D)
  (hodd : ∀ (t : Icc (0 : ℝ) D.T) x, raw (t,(-x,0)) = -raw (t,(x,0)))

include hD hodd in
theorem velocityPath_reflection (t : Icc (0 : ℝ) D.T) :
    reflection (G.velocityPath t) = -(G.velocityPath t) := by
  have hv := congrArg (fun v : solenoidalSpace => (v : L2))
    (G.coordinate_velocity_reflection hodd hD t)
  change reflection (G.solution.velocity t : L2) = -(G.solution.velocity t : L2) at hv
  have he : G.velocityPath t = D.opF t (G.solution.velocity t : L2) := by
    simpa only [StrongMeanEvolution.physicalPath, extendPath, projIcc_of_mem D.T_pos.le t.property]
      using G.solution.continuousVelocity_eq_physicalPath D.T_pos D.opF_time t
  rw [he]
  exact (multiplier_reflection_of_even (D.F.field t) (hD.frame t) (G.solution.velocity t : L2)).symm.trans
    ((congrArg (multiplier (D.F.field t)) hv).trans
      ((multiplier (D.F.field t)).map_neg (G.solution.velocity t : L2)))

include hD hodd in
/-- The actual raw velocity is odd at every time; its exterior definition uses the same retraction. -/
theorem vector_odd (t : ℝ) (x : Space) (θ : ℝ) :
    G.vector (t,(-x,θ)) = -G.vector (t,(x,θ)) :=
  representative_odd_of_reflection (G.velocityPath (D.clamp t))
    (pathTranslation_evaluation_contDiff D.T G.velocityPath G.velocityPath_orbit (D.clamp t))
    (G.velocityPath_reflection hD hodd (D.clamp t)) x

include hD hodd in
/-- Actual within-time derivatives preserve the odd velocity parity at both endpoints. -/
theorem vectorDerivative_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.vectorDerivative (t,(-x,θ)) = -G.vectorDerivative (t,(x,θ)) := by
  have h₁ := G.vector_hasDerivWithinAt t (-x) θ
  have h₂ := (G.vector_hasDerivWithinAt t x θ).neg
  have he : (fun r => G.vector (r,(-x,θ))) = fun r => -G.vector (r,(x,θ)) :=
    funext (fun r => G.vector_odd hD hodd r x θ)
  rw [he] at h₁
  have hs := (uniqueDiffOn_Icc D.T_pos) (t : ℝ) t.property
  exact (h₁.derivWithin hs).symm.trans (h₂.derivWithin hs)

/-- The pressure-force representative satisfies the already constructed physical equation. -/
theorem pressureRepresentative_equation (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.vectorDerivative (t,(x,θ))+D.M.field t x (G.vector (t,(x,θ)))+
      pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit t x = raw (t,(x,θ)) := by
  have he := pathRepresentative_equation D.T G.velocityPath G.derivativePath G.pressureForcePath G.path
    G.velocityPath_orbit G.derivativePath_orbit G.pressureForcePath_orbit G.path_orbit D.M.field
    (G.solution.pressurePath_equation D.frameLower D.frameLower_pos D.frame_lower G.path
      D.T_pos D.opF_time D.opM D.opStrain_eq) t x
  rw [G.forcingRepresentative_eq t x θ] at he
  simpa only [vectorDerivative, vector, Data.clamp_coe] using he

include hD hodd in
theorem pressureRepresentative_odd (t : Icc (0 : ℝ) D.T) (x : Space) :
    pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit t (-x) =
      -pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit t x := by
  have hp := G.pressureRepresentative_equation t x 0
  have hn := G.pressureRepresentative_equation t (-x) 0
  rw [G.vectorDerivative_odd hD hodd, G.vector_odd hD hodd, hD.strain t x, map_neg, hodd t x] at hn
  have hn' : -(G.vectorDerivative (t,(x,0))+D.M.field t x (G.vector (t,(x,0))))+
      pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit t (-x) = -raw (t,(x,0)) := by
    simpa only [neg_add] using hn
  apply add_left_cancel (a := -(G.vectorDerivative (t,(x,0))+D.M.field t x (G.vector (t,(x,0)))))
  exact hn'.trans ((congrArg Neg.neg hp).symm.trans (neg_add _ _))

include hD hodd in
/-- Canonical radial normalization makes the actual scalar pressure even. -/
theorem scalar_even (t : ℝ) (x : Space) (θ : ℝ) : G.scalar (t,(-x,θ)) = G.scalar (t,(x,θ)) := by
  let V : Space → Space := fun y => (D.F.field (D.clamp t) y).adjoint
    (pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit (D.clamp t) y)
  have hV (y : Space) : V (-y) = -V y := by
    change (D.F.field (D.clamp t) (-y)).adjoint
      (pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit (D.clamp t) (-y)) = _
    rw [hD.frame (D.clamp t) y, G.pressureRepresentative_odd hD hodd, map_neg]
  change radialPotential V (-x) = radialPotential V x
  simp only [radialPotential, smul_neg, hV, inner_neg_neg]

end Forcing

theorem meanSolve_odd (D : Data) (hD : EvenData D) (raw : VectorField)
    (h : Nonempty (Forcing D raw))
    (hodd : ∀ (t : Icc (0 : ℝ) D.T) x, raw (t,(-x,0)) = -raw (t,(x,0)))
    (t : ℝ) (x : Space) (θ : ℝ) :
    (meanSolve D raw).1 (t,(-x,-θ)) = -(meanSolve D raw).1 (t,(x,θ)) := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).vector_odd hD hodd t x (-θ)

theorem meanSolve_even (D : Data) (hD : EvenData D) (raw : VectorField)
    (h : Nonempty (Forcing D raw))
    (hodd : ∀ (t : Icc (0 : ℝ) D.T) x, raw (t,(-x,0)) = -raw (t,(x,0)))
    (t : ℝ) (x : Space) (θ : ℝ) :
    (meanSolve D raw).2 (t,(-x,-θ)) = (meanSolve D raw).2 (t,(x,θ)) := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).scalar_even hD hodd t x (-θ)

end EulerMeanPacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! The proved raw-field contract of the concrete admissible mean solver. -/

noncomputable section

namespace EulerMeanPacketProvider

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw))

include h

theorem meanSolve_angle_independent (t : ℝ) (x : Space) (θ η : ℝ) :
    (meanSolve D raw).1 (t,(x,θ)) = (meanSolve D raw).1 (t,(x,η)) ∧
      (meanSolve D raw).2 (t,(x,θ)) = (meanSolve D raw).2 (t,(x,η)) := by
  rw [meanSolve_of_admissible D raw h]
  exact ⟨(Classical.choice h).vector_angle_independent t x θ η,
    (Classical.choice h).scalar_angle_independent t x θ η⟩

theorem meanSolve_divergence (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    divergence (fun y => D.inverseFrame (t,(y,θ)) ((meanSolve D raw).1 (t,(y,θ)))) x = 0 := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).inverse_vector_divergence t x θ

theorem meanSolve_initial_support (θ : ℝ) :
    tsupport (fun x => (meanSolve D raw).1 (0,(x,θ))) ⊆ {x : Space | ‖D.ℓ • x‖ ≤ 2} := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).initial_vector_support θ

theorem meanSolve_initial_compact (θ : ℝ) :
    HasCompactSupport (fun x => (meanSolve D raw).1 (0,(x,θ))) := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).initial_vector_compact θ

theorem meanSolve_joint_continuous :
    Continuous (fun z : Icc (0 : ℝ) D.T × (Space × ℝ) => (meanSolve D raw).1 (z.1,z.2)) := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).vector_joint_continuous

theorem meanSolve_angle_jets (t : ℝ) (x : Space) (θ : ℝ) :
    (slicedJet (Icc (0 : ℝ) D.T) (meanSolve D raw).1 (t,(x,θ))).2 angleDirection = 0 ∧
      (pressureJet (meanSolve D raw).2 (t,(x,θ))).2 angleDirection = 0 := by
  rw [meanSolve_of_admissible D raw h]
  exact ⟨(Classical.choice h).vector_angle_jet t x θ, (Classical.choice h).scalar_angle_jet t x θ⟩

end EulerMeanPacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! The recursive mean forcing is sent to the actual source inverse, then returned as a true cylinder field. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (D : EulerMeanPacketProvider.Data)
  {O : Operators} {p : ℕ} {a : ℕ → Profile}

def PrefixFields.meanForcing (F : PrefixFields P D.T p a) (C : CoefficientData P D.T O)
    (hp : 1 ≤ p) {corrector_t : VectorField} (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p-1)).highPressure)) :
    EulerMeanPacketProvider.Forcing D (EulerPacketProfileRecursion.meanForce O p a) := by
  simpa only [EulerPacketProfileRecursion.meanForce,C.period_eq] using
    (F.knownForce C hp D.T_pos Ct hCt pressure).meanForcing D

def PrefixFields.meanResultField (F : PrefixFields P D.T p a) (C : CoefficientData P D.T O)
    (hp : 1 ≤ p) {corrector_t : VectorField} (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve D) :
    Field P D.T (meanResult O p a).1 :=
  (EulerMeanPacketProvider.meanSolveCylinderField P D (EulerPacketProfileRecursion.meanForce O p a)
    ⟨F.meanForcing D C hp Ct hCt pressure⟩).congr (fun _ _ _ => by rw [meanResult,hmean])

theorem PrefixFields.meanResult_angleIndependent (F : PrefixFields P D.T p a)
    (C : CoefficientData P D.T O) (hp : 1 ≤ p) {corrector_t : VectorField}
    (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve D)
    (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    (meanResult O p a).1 (t,(x,θ)) = (meanResult O p a).1 (t,(x,0)) := by
  rw [meanResult,hmean]
  exact (EulerMeanPacketProvider.meanSolve_angle_independent D
    (EulerPacketProfileRecursion.meanForce O p a) ⟨F.meanForcing D C hp Ct hCt pressure⟩ t x θ 0).1

/-- The new mean in this witness is obtained from the constructed source mean inverse. -/
def PrefixFields.actualHighForce (F : PrefixFields P D.T p a) (C : CoefficientData P D.T O)
    (hp : 2 ≤ p) {corrector_t : VectorField} (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve D) :
    Field P D.T (EulerPacketProfileRecursion.highForce O p a) :=
  F.highForce C hp D.T_pos Ct hCt pressure
    (F.meanResultField D C (by omega) Ct hCt pressure hmean)

theorem PrefixFields.actualHighForce_mean_zero (F : PrefixFields P D.T p a)
    (C : CoefficientData P D.T O) (hp : 2 ≤ p) {corrector_t : VectorField}
    (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve D)
    (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, EulerPacketProfileRecursion.highForce O p a (t,(x,θ))) = 0 :=
  F.highForce_mean_zero C hp D.T_pos Ct hCt pressure
    (F.meanResultField D C (by omega) Ct hCt pressure hmean)
    (F.meanResult_angleIndependent D C (by omega) Ct hCt pressure hmean) t x

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual spatial jets outside a closed support and for angle-independent fields. -/

noncomputable section

namespace EulerPacketCylinderField

open Set Filter ContinuousLinearMap EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped Topology ContDiff

/-- Precisely the spatial parts of the jet that occur in the packet nonlinearities. -/
structure AngleIndependentJet (J : ℝ → VectorJet) : Prop where
  value : ∀ θ, (J θ).1 = (J 0).1
  spatial : ∀ θ v, (J θ).2 (spatialInjection v) = (J 0).2 (spatialInjection v)
  angular : ∀ θ, (J θ).2 angleDirection = 0

namespace AngleIndependentJet

theorem zero : AngleIndependentJet (fun _ => (0 : VectorJet)) where
  value _ := rfl
  spatial _ _ := rfl
  angular _ := rfl

theorem add {J K : ℝ → VectorJet} (hJ : AngleIndependentJet J) (hK : AngleIndependentJet K) :
    AngleIndependentJet (fun θ => J θ+K θ) where
  value θ := by
    change (J θ).1+(K θ).1 = (J 0).1+(K 0).1
    rw [hJ.value,hK.value]
  spatial θ v := by
    change (J θ).2 (spatialInjection v)+(K θ).2 (spatialInjection v) =
      (J 0).2 (spatialInjection v)+(K 0).2 (spatialInjection v)
    rw [hJ.spatial,hK.spatial]
  angular θ := by
    change (J θ).2 angleDirection+(K θ).2 angleDirection = 0
    rw [hJ.angular,hK.angular,add_zero]

end AngleIndependentJet

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

theorem raw_fderiv_zero_outside (S : Set Space) (hS : IsClosed S)
    (h : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) (x : Space) (hx : x ∉ S) (θ : ℝ) :
    fderiv ℝ (fun y : Space × ℝ => raw (t,y)) (x,θ) = 0 := by
  have hn : {y : Space × ℝ | y.1 ∉ S} ∈ 𝓝 (x,θ) :=
    (hS.isOpen_compl.preimage continuous_fst).mem_nhds hx
  have he : (fun y : Space × ℝ => raw (t,y)) =ᶠ[𝓝 (x,θ)] fun _ => (0 : Space) := by
    filter_upwards [hn] with y hy
    exact h t y.1 hy y.2
  simpa only [fderiv_const_apply] using he.fderiv_eq (𝕜 := ℝ)

theorem slicedJet_angleIndependent_of_support (s : Set ℝ) (S : Set Space) (hS : IsClosed S)
    (h : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) (x : Space) (hx : x ∉ S) :
    AngleIndependentJet (fun θ => slicedJet s raw (t,(x,θ))) where
  value θ := by
    change raw (t,(x,θ)) = raw (t,(x,0))
    rw [h t x hx θ,h t x hx 0]
  spatial θ v := by
    rw [slicedJet_space,slicedJet_space,raw_fderiv_zero_outside S hS h t x hx θ,
      raw_fderiv_zero_outside S hS h t x hx 0]
  angular θ := by
    rw [slicedJet_angle,raw_fderiv_zero_outside S hS h t x hx θ,zero_apply]

theorem Field.raw_fderiv_of_angleIndependent (G : Field P T raw)
    (h : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = raw (t,(x,0)))
    (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    fderiv ℝ (fun y : Space × ℝ => raw (t,y)) (x,θ) =
      (fderiv ℝ (fun y : Space => raw (t,(y,0))) x).comp (ContinuousLinearMap.fst ℝ Space ℝ) := by
  have hg : ContDiff ℝ ∞ (fun y : Space => raw (t,(y,0))) :=
    (G.raw_smooth t).comp (contDiff_id.prodMk contDiff_const)
  have hd := (hg.differentiable (by simp) x).hasFDerivAt.comp (x,θ)
    (ContinuousLinearMap.fst ℝ Space ℝ).hasFDerivAt
  have he : (fun y : Space × ℝ => raw (t,y)) = fun y => raw (t,(y.1,0)) :=
    funext (fun y => h t y.1 y.2)
  rw [he]
  exact hd.fderiv

theorem Field.slicedJet_angleIndependent (G : Field P T raw) (s : Set ℝ)
    (h : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = raw (t,(x,0)))
    (t : Icc (0 : ℝ) T) (x : Space) :
    AngleIndependentJet (fun θ => slicedJet s raw (t,(x,θ))) where
  value θ := h t x θ
  spatial θ v := by
    rw [slicedJet_space,slicedJet_space,G.raw_fderiv_of_angleIndependent h t x θ,
      G.raw_fderiv_of_angleIndependent h t x 0]
  angular θ := by
    rw [slicedJet_angle,G.raw_fderiv_of_angleIndependent h t x θ]
    change (fderiv ℝ (fun y : Space => raw (t,(y,0))) x) 0 = 0
    exact map_zero _

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Compact high profiles and angle-independent means make the exterior nonlinear forcing constant in angle. -/

noncomputable section

namespace EulerPacketCylinderField

open Set Finset EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion EulerFiniteGrades

structure PrefixLocality (T : ℝ) (p : ℕ) (a : ℕ → Profile) (S : Set Space) : Prop where
  high_zero : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ,
    (a i).high (t,(x,θ)) = 0
  corrector_zero : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ,
    (a i).corrector (t,(x,θ)) = 0
  mean_angle : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
    (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0))

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

theorem PrefixFields.knownJet_angleIndependent (F : PrefixFields P T p a) (O : Operators)
    (hp : 1 ≤ p) (S : Set Space) (hS : IsClosed S) (L : PrefixLocality T p a S)
    (t : Icc (0 : ℝ) T) (x : Space) (hx : x ∉ S) (i : ℕ) :
    AngleIndependentJet (fun θ => knownJets O p a (t,(x,θ)) i) := by
  classical
  by_cases hi : i < p
  · by_cases hz : i = 0
    · subst i
      simpa only [knownJets,history,hi,ite_true,velocityJet] using AngleIndependentJet.zero
    · have ha := slicedJet_angleIndependent_of_support O.interval S hS (L.high_zero i hi) t x hx
      have hb := (F.mean i hi).slicedJet_angleIndependent O.interval (L.mean_angle i hi) t x
      have hc := slicedJet_angleIndependent_of_support O.interval S hS
        (L.corrector_zero (i-1) (by omega)) t x hx
      simpa only [knownJets,history,hi,ite_true,velocityJet,hz,ite_false] using (ha.add hb).add hc
  · by_cases he : i = p
    · subst i
      simpa only [knownJets,history,hi,ite_false,ite_true] using
        slicedJet_angleIndependent_of_support O.interval S hS
          (L.corrector_zero (p-1) (by omega)) t x hx
    · simpa only [knownJets,history,hi,ite_false,he] using AngleIndependentJet.zero

theorem AngleIndependentJet.slowAdvection {J K : ℝ → VectorJet}
    (hJ : AngleIndependentJet J) (hK : AngleIndependentJet K)
    (A : ℝ → Space →L[ℝ] Space) (hA : ∀ θ, A θ = A 0) (θ : ℝ) :
    EulerPacketPointJets.slowAdvection (A θ) (J θ) (K θ) =
      EulerPacketPointJets.slowAdvection (A 0) (J 0) (K 0) := by
  change (K θ).2 (spatialInjection (A θ (J θ).1)) = (K 0).2 (spatialInjection (A 0 (J 0).1))
  rw [hA θ,hJ.value θ,hK.spatial θ]

theorem AngleIndependentJet.fastAdvection_zero {K : ℝ → VectorJet}
    (hK : AngleIndependentJet K) (m : Space) (J : VectorJet) (θ : ℝ) :
    EulerPacketPointJets.fastAdvection m J (K θ) = 0 := by
  change inner ℝ m J.1 • (K θ).2 angleDirection = 0
  rw [hK.angular θ,smul_zero]

theorem PrefixFields.nonlinear_angleIndependent (F : PrefixFields P T p a)
    (C : CoefficientData P T O) (hp : 1 ≤ p) (S : Set Space) (hS : IsClosed S)
    (L : PrefixLocality T p a S) (t : Icc (0 : ℝ) T) (x : Space) (hx : x ∉ S) (θ : ℝ) :
    nonlinearGrade (p+1) p (O.inverseFrame (t,(x,θ))) (O.normal (t,(x,θ)))
        (knownJets O p a (t,(x,θ))) =
      nonlinearGrade (p+1) p (O.inverseFrame (t,(x,0))) (O.normal (t,(x,0)))
        (knownJets O p a (t,(x,0))) := by
  have hJ := F.knownJet_angleIndependent O hp S hS L t x hx
  have hA : ∀ θ, O.inverseFrame (t,(x,θ)) = O.inverseFrame (t,(x,0)) := by
    intro s
    rw [C.inverse.raw_eq,C.inverse.raw_eq]
  have hs (i j : ℕ) := (hJ i).slowAdvection (hJ j) (fun s => O.inverseFrame (t,(x,s))) hA θ
  have hf (i j : ℕ) : fastAdvection (O.normal (t,(x,θ)))
      (knownJets O p a (t,(x,θ)) i) (knownJets O p a (t,(x,θ)) j) =
      fastAdvection (O.normal (t,(x,0)))
        (knownJets O p a (t,(x,0)) i) (knownJets O p a (t,(x,0)) j) := by
    rw [(hJ j).fastAdvection_zero,(hJ j).fastAdvection_zero]
  unfold nonlinearGrade convolution
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs
    · exact hs i j
    · rfl
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs
    · exact hf i j
    · rfl

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Support of the literal recursive high forcing

Exterior pure-mean interactions are angle-independent and are removed by the
actual angular mean. The remaining terms use only the already supported
prefix high fields, correctors and physical pressure gradients.
-/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

theorem Field.timeDerivative_zero_outside {raw raw_t : VectorField}
    (G : Field P T raw) (H : Field P T raw_t) (hT : 0 < T)
    (hd : TimeDerivative hT.le G H) (S : Set Space)
    (hs : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) (x : Space) (hx : x ∉ S) (θ : ℝ) :
    raw_t (t,(x,θ)) = 0 := by
  have h₁ := G.raw_hasDerivWithinAt hT.le H hd t x θ
  have h₂ : HasDerivWithinAt (fun r => raw (r,(x,θ))) (0 : Space) (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) (0 : Space)).congr_of_mem
      (fun r hr => hs ⟨r,hr⟩ x hx θ) t.property
  exact (h₁.derivWithin ((uniqueDiffOn_Icc hT) _ t.property)).symm.trans
    (h₂.derivWithin ((uniqueDiffOn_Icc hT) _ t.property))

variable {O : Operators} {p : ℕ} {a : ℕ → Profile}

theorem PrefixFields.knownForce_angleIndependent (F : PrefixFields P T p a)
    (C : CoefficientData P T O) (hp : 1 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (S : Set Space) (hS : IsClosed S) (L : PrefixLocality T p a S)
    (hpressure : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ,
      pressureGradient (a (p-1)).highPressure (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) (x : Space) (hx : x ∉ S) (θ : ℝ) :
    EulerPacketProfileRecursion.knownForce O p a (t,(x,θ)) =
      EulerPacketProfileRecursion.knownForce O p a (t,(x,0)) := by
  have hlin (s : ℝ) : linearPart (O.strain (t,(x,s)))
      (slicedJet O.interval (a (p-1)).corrector (t,(x,s))) = 0 := by
    change (slicedJet O.interval (a (p-1)).corrector (t,(x,s))).2 timeDirection +
      O.strain (t,(x,s)) ((a (p-1)).corrector (t,(x,s))) = 0
    rw [C.interval_eq,(F.corrector (p-1) (by omega)).slicedJet_temporal hT Ct hCt]
    rw [(F.corrector (p-1) (by omega)).timeDerivative_zero_outside Ct hT hCt S
      (L.corrector_zero (p-1) (by omega)) t x hx s,L.corrector_zero (p-1) (by omega) t x hx s,
      map_zero,add_zero]
  have hpr (s : ℝ) : slowPressure (O.inverseFrame (t,(x,s)))
      (pressureJet (a (p-1)).highPressure (t,(x,s))) = 0 := by
    change (O.inverseFrame (t,(x,s))).adjoint
      (pressureGradient (a (p-1)).highPressure (t,(x,s))) = 0
    rw [hpressure t x hx s,map_zero]
  unfold EulerPacketProfileRecursion.knownForce
  rw [hlin θ,hlin 0,hpr θ,hpr 0,F.nonlinear_angleIndependent C hp S hS L t x hx θ]

theorem PrefixFields.highForce_zero_outside (F : PrefixFields P T p a)
    (C : CoefficientData P T O) (hp : 2 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (S : Set Space) (hS : IsClosed S) (L : PrefixLocality T p a S)
    (hpressure : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ,
      pressureGradient (a (p-1)).highPressure (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) (x : Space) (hx : x ∉ S) (θ : ℝ) :
    EulerPacketProfileRecursion.highForce O p a (t,(x,θ)) = 0 := by
  have hknown := F.knownForce_angleIndependent C (by omega) hT Ct hCt S hS L hpressure t x hx
  have hmean : EulerPacketProfileRecursion.meanForce O p a (t,(x,θ)) =
      EulerPacketProfileRecursion.knownForce O p a (t,(x,θ)) := by
    unfold EulerPacketProfileRecursion.meanForce EulerPacketProfileRecursion.angleMean
    rw [C.period_eq]
    have he : (fun s : ℝ => EulerPacketProfileRecursion.knownForce O p a (t,(x,s))) =
        fun _ : ℝ => EulerPacketProfileRecursion.knownForce O p a (t,(x,0)) := funext hknown
    rw [he,intervalIntegral.integral_const,sub_zero,smul_smul,
      inv_mul_cancel₀ (ne_of_gt (Fact.out : 0 < P)),one_smul,hknown θ]
  have hfast : fastAdvection (O.normal (t,(x,θ)))
      (slicedJet O.interval (meanResult O p a).1 (t,(x,θ)))
      (slicedJet O.interval (a 1).high (t,(x,θ))) = 0 := by
    change inner ℝ (O.normal (t,(x,θ))) ((meanResult O p a).1 (t,(x,θ))) •
      (slicedJet O.interval (a 1).high (t,(x,θ))).2 angleDirection = 0
    rw [slicedJet_angle,raw_fderiv_zero_outside S hS (L.high_zero 1 (by omega)) t x hx θ,
      zero_apply,smul_zero]
  change EulerPacketProfileRecursion.knownForce O p a (t,(x,θ)) -
    EulerPacketProfileRecursion.meanForce O p a (t,(x,θ)) - _ = 0
  rw [hmean,hfast,sub_self,sub_zero]

end EulerPacketCylinderField
end
end EulerChunkUnit


