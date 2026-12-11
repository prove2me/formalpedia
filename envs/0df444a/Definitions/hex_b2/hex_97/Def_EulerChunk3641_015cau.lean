-- Prove2me | Definitions.hex_b2.hex_97.Def_EulerChunk3641_015cau
-- name    : EulerChunk3641_015cau
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:39:46.004857+00:00
-- url     : https://prove2.me/theorems/b297be00-abd4-57e7-8e2f-827a8b82ea07
-- title:
--   EulerChunk3641_015cau
-- statement:
--   EulerChunk3641_015cau is a chunk in the Euler development, successor of the published EulerChunk3641_015bbu chunk. It gives the complete constructed transverse path satisfying the literal packet equation on the whole closed interval.

import Definitions.hex_28.hex_26.Def_EulerChunk3641_015bbu
section EulerChunkUnit

/-! The complete constructed transverse path satisfies the literal packet equation on the whole closed interval. -/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerCylinderSmoothOrbit EulerCylinderScalarPrimitive EulerPacketProfileRecursion
  EulerTransversePacketProvider EulerPacketCylinderField EulerLpCylinderPaths
  EulerPacketPointJets EulerMetricTransport EulerTimeIntervalRestriction
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

theorem scalar_smooth (t : ℝ) : ContDiff ℝ ∞ (fun y : Space × ℝ => scalar τ hτ hτT B G (t,y)) :=
  coverField_contDiff P _ (scalarPointField_smooth P (pressurePath τ hτ hτT B G)
    (pressurePath_orbit τ hτ hτT B G) (D.clamp t))

/-- The complete actual high field and normalized pressure satisfy (11),
including at the history/forward junction. -/
theorem equation (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    vectorDerivative τ hτ hτT B G (t,(x,θ))+
      D.strain (t,(x,θ)) (vector τ hτ hτT B G (t,(x,θ)))+
      deriv (fun s => scalar τ hτ hτT B G (t,(x,s))) θ • D.normalField (t,(x,θ)) = raw (t,(x,θ)) := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    have hs : (fun s => scalar τ hτ hτT B G (t,(x,s))) =
        fun s : ℝ => B.pressureField (G.initial τ hτ hτT.le) th (x,(s : AddCircle P)) :=
      funext (fun s => scalar_left τ hτ hτT B G th x s)
    have hM : D.strain (t,(x,θ)) = (D.initial τ hτ hτT.le).M.field th x := by
      simp only [Data.strain,Data.clamp_coe]
      rfl
    have hm : D.normalField (t,(x,θ)) = (D.initial τ hτ hτT.le).normal.field th x := by
      simp only [Data.normalField,Data.clamp_coe]
      rfl
    rw [vectorDerivative_left τ hτ hτT B G th x θ,vector_left τ hτ hτT B G th x θ,hs,hM,hm]
    exact B.field_pressure_equation (G.initial τ hτ hτT.le) th x θ
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ,sub_nonneg.mpr tr.property.1,sub_le_sub_right t.property.2 τ⟩
    have heT : tailInclusion D.T τ hτ.le tf = t := by
      apply Subtype.ext
      change τ+((t : ℝ)-τ) = t
      ring
    have htf : (D.tail τ hτ.le hτT).clamp tf = tf :=
      (D.tail τ hτ.le hτT).clamp_coe tf
    have hs : (fun s => scalar τ hτ hτT B G (t,(x,s))) =
        fun s => (G.tail τ hτ.le hτT).scalar (forwardInitial τ hτ hτT B G) (tf,(x,s)) :=
      funext (fun s => scalar_right τ hτ hτT B G tr x s)
    have hM : D.strain (t,(x,θ)) = (D.tail τ hτ.le hτT).strain (tf,(x,θ)) := by
      simp only [Data.strain,Data.clamp_coe,htf]
      change D.M.field t x = D.M.field (tailInclusion D.T τ hτ.le tf) x
      rw [heT]
    have hm : D.normalField (t,(x,θ)) = (D.tail τ hτ.le hτT).normalField (tf,(x,θ)) := by
      simp only [Data.normalField,Data.clamp_coe,htf]
      change D.normal.field t x = D.normal.field (tailInclusion D.T τ hτ.le tf) x
      rw [heT]
    have hr : shiftedRaw τ raw (tf,(x,θ)) = raw (t,(x,θ)) := by
      change raw (τ+((t : ℝ)-τ),(x,θ)) = raw (t,(x,θ))
      rw [show τ+((t : ℝ)-τ) = t by ring]
    rw [vectorDerivative_right τ hτ hτT B G tr x θ,vector_right τ hτ hτT B G tr x θ,hs,hM,hm,← hr]
    exact (G.tail τ hτ.le hτT).equation (forwardInitial τ hτ hτT B G) tf x θ

/-- The literal sliced-jet equation consumed by the packet grade recursion. -/
theorem jet_equation (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ)))
        (slicedJet (Icc (0 : ℝ) D.T) (vector τ hτ hτT B G) (t,(x,θ)))+
      fastPressure (D.normalField (t,(x,θ))) (pressureJet (scalar τ hτ hτT B G) (t,(x,θ))) = raw (t,(x,θ)) := by
  change (slicedJet (Icc (0 : ℝ) D.T) (vector τ hτ hτT B G) (t,(x,θ))).2 timeDirection+
    D.strain (t,(x,θ)) (vector τ hτ hτT B G (t,(x,θ)))+_ = _
  rw [(vectorField τ hτ hτT B G).slicedJet_temporal D.T_pos (vectorDerivativeField τ hτ hτT B G)
    (vectorField_time τ hτ hτT B G),fastPressure_pressureJet _ (scalar τ hτ hτT B G) t x θ
      ((scalar_smooth τ hτ hτT B G t).differentiable (by simp) (x,θ))]
  exact equation τ hτ hτT B G t x θ

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The complete physical forward bound at one mixed-word radius

Physical forcing is projected by the actual Gram left inverse, the supported
coordinate equation is solved by the constructed evolution, and the result
is multiplied by the physical frame. All three operations use the same
external radius R. Only the solve spends one shift.
-/

noncomputable section

namespace EulerSourceCylinderForwardSobolev

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderCoefficients
  EulerSourceCylinderForward EulerSourceCylinderForcing EulerSourceForwardCoefficient
  EulerGevrey EulerParameterWordGevrey EulerLinearDuhamel EulerLinearFundamentalExistence
  EulerTimeLpGramGevrey
open scoped ContDiff BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {U E ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (T : ℝ) (hT : 0 ≤ T) (S : Set Space) (hS : MeasurableSet S)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
  (f : C(Icc (0 : ℝ) T,Supported period E S hS)) (a₀ : Supported period U S hS)

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (Space →ᵇ U →L[ℝ] U) := inferInstance

/-- Actual profile-normalized coordinates with physical forcing as input. -/
def normalizedCoordinates : C(Icc (0 : ℝ) T,Supported period U S hS) :=
  (evolution period T hT Q Q₁ c hc hQ S hS).weightedSolution g hg
    (projectedForcing period S hS Q c hc hQ f) a₀

/-- The corresponding actual profile-normalized physical velocity. -/
def normalizedVelocity : C(Icc (0 : ℝ) T,Supported period E S hS) :=
  physicalVelocity period S hS Q (normalizedCoordinates period T hT S hS Q Q₁ c hc hQ g hg f a₀)

/-- Explicit coefficient cost of projecting a physical forcing at the fixed base order. -/
def forcingCost (ι : Type*) [Fintype ι] (q : ℕ) (Ri C₀ : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q (4*Ri) (3*Ri*C₀)

/-- The physical solution has the source's genuine fixed-Hq mixed-word bound,
without changing the input external radius. -/
theorem physical_forward_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (Ω : Set Space) (hΩ : MeasurableSet Ω) (hSc : IsCompact S) (hΩo : IsOpen Ω) (hsub : S ⊆ Ω)
    (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1/2 : ℝ))
    (hg₀ : g ⟨0,le_rfl,hT⟩ = 1)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period S hS f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a (a₀ : CylinderL2 period U)))
    (C A D Rc C₀ C₁ Ri R : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
    (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : Space → U →L[ℝ] E) x‖ ≤ C₀*majorant Rc 0 n)
    (hbQ₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q₁.field t : Space → U →L[ℝ] E) x‖ ≤ C₁*majorant Rc 0 n)
    (hRforcing : sobolevCoefficientRadius ι (4*Ri) ≤ R)
    (hRframe : sobolevCoefficientRadius ι Rc ≤ R)
    (hR : 2*forwardSobolevCost ι q T C A (forcingCost ι q Ri C₀*D) (18*Ri*C₀*C₁) (4*Ri)*
      (sobolevCoefficientRadius ι (4*Ri)+1) ≤ R)
    (hH3 : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x : Space, ‖x‖ ≤ (1/2 : ℝ) →
      ‖((fundamentalPath T hT (sourceGenerator Q Q₁ c hc hQ)).forward t x).comp
        ((fundamentalPath T hT (sourceGenerator Q Q₁ c hc hQ)).backward s x)‖ ≤ C*g t/g s)
    (d : ℕ)
    (hforce : ∀ n, block directions q
      (fun a : LiftTangent => pathTranslate period a (includePath period S hS f)) n 0 ≤ D*majorant R d n)
    (hinitial : ∀ n, block directions q
      (fun a : LiftTangent => translate period a (a₀ : CylinderL2 period U)) n 0 ≤ A*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate period a (includePath period S hS
      (normalizedVelocity period T hT S hS Q Q₁ c hc hQ g hg f a₀))) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C₀)*majorant R (d+1) n := by
  have hpf := projectedForcing_contDiff period S hS Q c hc hQ f hf
  have hu : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period S hS
      (normalizedCoordinates period T hT S hS Q Q₁ c hc hQ g hg f a₀))) :=
    EulerLpCylinderRegularForward.source_solution_contDiff period T hT Ω hΩ
      (sourceGenerator Q Q₁ c hc hQ) (sourceGenerator_translation_contDiff Q Q₁ c hc hQ)
      S hS hSc hΩo hsub g hg (projectedForcing period S hS Q c hc hQ f) a₀ hpf ha₀
  obtain ⟨hRi₀,-⟩ := EulerTransverseForwardCoefficientGevrey.inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hcost : 0 ≤ forcingCost ι q Ri C₀ := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg q (4*Ri) (3*Ri*C₀) (by positivity) (by positivity))
  have hub (j : ℕ) : block directions q (fun a : LiftTangent => pathTranslate period a (includePath period S hS
      (normalizedCoordinates period T hT S hS Q Q₁ c hc hQ g hg f a₀))) j 0 ≤ majorant R (d+1) j :=
    source_forward_block_bound period directions hd q T hT Q Q₁ c hc hQ Ω S hΩ hS hSc hΩo hsub hΩball
      g hg hg₀ (projectedForcing period S hS Q c hc hQ f) a₀ hpf ha₀
      C A (forcingCost ι q Ri C₀*D) Rc C₀ C₁ Ri R hC hA (mul_nonneg hcost hD) hRc hC₀ hC₁ hRi
      hbQ hbQ₁ hR hH3 d
      (projectedForcing_block_bound period S hS Q c hc hQ directions hd q f hf Rc C₀ Ri R D
        hRc hC₀ hD hRi hRforcing hbQ d hforce) hinitial j
  have hout := physicalVelocity_block_bound period S hS Q directions hd q
    (normalizedCoordinates period T hT S hS Q Q₁ c hc hQ g hg f a₀) hu
    Rc C₀ R 1 hRc hC₀ zero_le_one hRframe hbQ (d+1)
    (fun j => by simpa only [one_mul] using hub j) n
  simpa only [mul_one,normalizedVelocity] using hout

end EulerSourceCylinderForwardSobolev
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual scalar time weighting commutes with cylinder inclusion, translations, and rectangular multiplication. -/

noncomputable section

namespace EulerLpCylinderRectangular

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerContinuousTimeWeight
open scoped BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (S : Set Space) (hS : MeasurableSet S) (g : C(K,ℝ))

theorem supportedMultiplier_weight (A : C(K,Space →ᵇ E →L[ℝ] F))
    (u : C(K,Supported period E S hS)) :
    supportedMultiplierMap period S hS A (weight g u) =
      weight g (supportedMultiplierMap period S hS A u) := by
  apply ContinuousMap.ext
  intro t
  exact (supportedOperatorMap period S hS (A t)).map_smul (g t) (u t)

theorem supportedMultiplier_normalize (hg : ∀ t, 0 < g t)
    (A : C(K,Space →ᵇ E →L[ℝ] F)) (u : C(K,Supported period E S hS)) :
    supportedMultiplierMap period S hS A (normalize g hg u) =
      normalize g hg (supportedMultiplierMap period S hS A u) :=
  supportedMultiplier_weight period S hS (reciprocal g hg) A u

theorem include_weight (u : C(K,Supported period E S hS)) :
    includePath period S hS (weight g u) = weight g (includePath period S hS u) := rfl

theorem include_normalize (hg : ∀ t, 0 < g t) (u : C(K,Supported period E S hS)) :
    includePath period S hS (normalize g hg u) = normalize g hg (includePath period S hS u) := rfl

theorem translate_weight (a : LiftTangent) (u : C(K,CylinderL2 period E)) :
    pathTranslate period a (weight g u) = weight g (pathTranslate period a u) := by
  apply ContinuousMap.ext
  intro t
  exact (translate period a).map_smul (g t) (u t)

theorem translate_normalize (hg : ∀ t, 0 < g t) (a : LiftTangent) (u : C(K,CylinderL2 period E)) :
    pathTranslate period a (normalize g hg u) = normalize g hg (pathTranslate period a u) :=
  translate_weight period (reciprocal g hg) a u

end EulerLpCylinderRectangular
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The profile estimate belongs to the actual unnormalized PDE solution

The weighted construction is exactly division of the genuine solution with
physical forcing g f by g. This is an algebraic identity of continuous paths;
it does not differentiate g or introduce its extrema into any estimate.
-/

noncomputable section

namespace EulerSourceCylinderEquation

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerSourceForwardCoefficient EulerSourceCylinderForcing EulerSourceCylinderForward
  EulerSourceCylinderForwardSobolev EulerContinuousTimeWeight EulerLinearDuhamel
open scoped BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
  (f : C(Icc (0 : ℝ) T,Supported period E S hS)) (a₀ : Supported period U S hS)

/-- The normalized coordinate estimate is for this exact raw Duhamel solution. -/
theorem coordinates_weight_eq :
    coordinates period S hS T hT Q Q₁ c hc hQ (weight g f) a₀ =
      weight g (normalizedCoordinates period T hT S hS Q Q₁ c hc hQ g hg f a₀) := by
  change (evolution period T hT Q Q₁ c hc hQ S hS).solution
      (supportedMultiplierMap period S hS (sourceForcing Q c hc hQ) (weight g f)) a₀ =
    weight g (normalize g hg ((evolution period T hT Q Q₁ c hc hQ S hS).solution
      (weight g (supportedMultiplierMap period S hS (sourceForcing Q c hc hQ) f)) a₀))
  exact (congrArg ((evolution period T hT Q Q₁ c hc hQ S hS).solution · a₀)
    (supportedMultiplier_weight period S hS g (sourceForcing Q c hc hQ) f)).trans
      (weight_normalize (E := Supported period U S hS) g hg _).symm

/-- The physical reconstruction has the same exact profile identity. -/
theorem velocity_weight_eq :
    velocity period S hS T hT Q Q₁ c hc hQ (weight g f) a₀ =
      weight g (normalizedVelocity period T hT S hS Q Q₁ c hc hQ g hg f a₀) := by
  change supportedMultiplierMap period S hS Q.field
      (coordinates period S hS T hT Q Q₁ c hc hQ (weight g f) a₀) =
    weight g (supportedMultiplierMap period S hS Q.field
      (normalizedCoordinates period T hT S hS Q Q₁ c hc hQ g hg f a₀))
  exact (congrArg (supportedMultiplierMap period S hS Q.field)
    (coordinates_weight_eq period S hS T hT Q Q₁ c hc hQ g hg f a₀)).trans
      (supportedMultiplier_weight period S hS g Q.field _)

/-- Therefore the proved fixed-radius bound is literally the normalized
full-cylinder orbit of the actual physical solution. -/
theorem normalized_full_velocity_eq :
    normalize g hg (includePath period S hS (velocity period S hS T hT Q Q₁ c hc hQ (weight g f) a₀)) =
      includePath period S hS (normalizedVelocity period T hT S hS Q Q₁ c hc hQ g hg f a₀) := by
  rw [velocity_weight_eq,include_weight,normalize_weight]

end EulerSourceCylinderEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The pressure estimate is for the actual normalized PDE pressure

All identities are algebraic identities of genuine continuous L² paths.
They use no derivative, extremum, or reciprocal bound for the time profile.
-/

noncomputable section

namespace EulerSourceNormalResidualBounds

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerSourceNormalCoefficient EulerCylinderScalarPrimitive EulerContinuousTimeWeight
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (M : SmoothCoefficientPath K (Space →L[ℝ] Space)) (m : SmoothCoefficientPath K Space)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖^2)
  (g : C(K,ℝ)) (f v : C(K,CylinderL2 P Space))

theorem sourceResidual_weight :
    sourceResidual P M m cm hcm hm (weight g f) (weight g v) =
      weight g (sourceResidual P M m cm hcm hm f v) := by
  apply ContinuousMap.ext
  intro t
  change fullOperatorMap P (normalFunctional m cm hcm hm t)
      (g t • f t - (2 : ℝ) • fullOperatorMap P (M.field t) (g t • v t)) =
    g t • fullOperatorMap P (normalFunctional m cm hcm hm t)
      (f t - (2 : ℝ) • fullOperatorMap P (M.field t) (v t))
  simp only [map_sub, map_smul, smul_sub, smul_smul]
  rw [mul_comm (2 : ℝ) (g t)]

theorem sourcePressure_weight :
    sourcePressure P M m cm hcm hm (weight g f) (weight g v) =
      weight g (sourcePressure P M m cm hcm hm f v) := by
  unfold sourcePressure
  rw [sourceResidual_weight]
  apply ContinuousMap.ext
  intro t
  exact (primitive P).map_smul (g t) (sourceResidual P M m cm hcm hm f v t)

end EulerSourceNormalResidualBounds

namespace EulerSourceCylinderEquation

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerLpCylinderRectangular EulerSourceCylinderForwardSobolev
  EulerSourceNormalResidualBounds EulerContinuousTimeWeight
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] Space))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported P Space S hS)) (a₀ : Supported P U S hS)
  (M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (m : SmoothCoefficientPath (Icc (0 : ℝ) T) Space)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖^2)

/-- The bounded pressure used in the coefficient estimate is exactly the PDE pressure. -/
theorem pressurePath_eq_sourcePressure :
    pressurePath P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm =
      sourcePressure P M m cm hcm hm (includePath P S hS f)
        (includePath P S hS (velocity P S hS T hT Q Q₁ c hc hQ f a₀)) := rfl

variable (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)

/-- The actual pressure path divided by g, written in terms of the normalized
physical forcing and the already constructed normalized physical velocity. -/
def normalizedPressure : C(Icc (0 : ℝ) T,CylinderL2 P ℝ) :=
  sourcePressure P M m cm hcm hm (includePath P S hS f)
    (includePath P S hS (normalizedVelocity P T hT S hS Q Q₁ c hc hQ g hg f a₀))

theorem pressurePath_weight_eq :
    pressurePath P S hS T hT Q Q₁ c hc hQ (weight g f) a₀ M m cm hcm hm =
      weight g (normalizedPressure P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm g hg) := by
  rw [pressurePath_eq_sourcePressure, velocity_weight_eq, include_weight, include_weight]
  exact sourcePressure_weight P M m cm hcm hm g _ _

theorem normalized_full_pressure_eq :
    normalize g hg (pressurePath P S hS T hT Q Q₁ c hc hQ (weight g f) a₀ M m cm hcm hm) =
      normalizedPressure P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm g hg := by
  rw [pressurePath_weight_eq, normalize_weight]

end EulerSourceCylinderEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Fixed bounded maps preserve the same external-word radius for actual cylinder paths. -/

noncomputable section

namespace EulerCylinderConstantMap

open EulerLiftedGradientSpace EulerLpCylinderTranslation EulerParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {ι : Type*} [Fintype ι]

theorem pathMap_block_bound (directions : ι → LiftTangent) (q : ℕ) (L : E →L[ℝ] F)
    (p : C(K,CylinderL2 P E))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b : LiftTangent => pathTranslate P b (pathMap P L p)) n a ≤
      ‖L‖ * block directions q (fun b : LiftTangent => pathTranslate P b p) n a := by
  have he : (fun b : LiftTangent => pathTranslate P b (pathMap P L p)) =
      pathMap P L ∘ (fun b : LiftTangent => pathTranslate P b p) :=
    funext (fun b => (pathMap_translation P L b p).symm)
  rw [he]
  have h := block_comp_clm_le (P := LiftTangent) (E := C(K,CylinderL2 P E))
    (F := C(K,CylinderL2 P F)) directions q (pathMap (K := K) P L)
    (fun b : LiftTangent => pathTranslate P b p) hp n a
  exact h.trans (mul_le_mul_of_nonneg_right (pathMap_norm (K := K) P L)
    (block_nonneg directions q (fun b : LiftTangent => pathTranslate P b p) n a))

end EulerCylinderConstantMap
end
end EulerChunkUnit


