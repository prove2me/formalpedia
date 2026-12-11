-- Prove2me | Definitions.hex_39.hex_39.Def_EulerChunk3641_017au
-- name    : EulerChunk3641_017au
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:21:29.823647+00:00
-- url     : https://prove2.me/theorems/3939edb6-eceb-5291-99e3-bf6232963128
-- title:
--   EulerChunk3641_017au
-- statement:
--   EulerChunk3641_017au is the next chunk of the Euler development after EulerChunk3641_016gau, importing only the published Def_EulerChunk3641_016gau module. It contains the next group of Euler chunk units, continuing the section-boundary decomposition of the former monolith for server-feasible verification.

import Definitions.hex_10.hex_e6.Def_EulerChunk3641_016gau
section EulerChunkUnit

/-! Actual equations, tangency and pressure regularity at every solved joined grade. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)

theorem joinedInverse_eq_mean (A : SourceCoefficientAgreement M D)
    (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    (joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(x,θ)) = M.inverseFrame (t,(x,θ)) := by
  change D.FInv.field (D.clamp t) x = M.FInv (M.clamp t) x
  rw [EulerMeanPacketProvider.Data.clamp_coe]
  exact (A.inverse t x).symm

theorem joinedStrain_eq_mean (A : SourceCoefficientAgreement M D)
    (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    (joinedSourceOperators P M D τ hτ hτT B).strain (t,(x,θ)) = M.strain (t,(x,θ)) := by
  change D.M.field (D.clamp t) x = M.M.field (M.clamp t) x
  rw [EulerMeanPacketProvider.Data.clamp_coe]
  exact (A.strain t x).symm

include hT hprimary in
theorem joinedSource_mean_equation (A : SourceCoefficientAgreement M D) (p : ℕ) (hp : 2 ≤ p)
    (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    linearPart ((joinedSourceOperators P M D τ hτ hτT B).strain (t,(x,θ)))
        (slicedJet (Icc (0 : ℝ) M.T) (joinedSourceProfiles P M D τ hτ hτT B primary p).mean (t,(x,θ))) +
      slowPressure ((joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(x,θ)))
        (pressureJet (joinedSourceProfiles P M D τ hτ hτT B primary p).meanPressure (t,(x,θ))) =
      meanForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary) (t,(x,θ)) := by
  rw [joinedStrain_eq_mean P M D τ hτ hτT B A t x θ,
    joinedInverse_eq_mean P M D τ hτ hτT B A t x θ]
  have he : joinedSourceProfiles P M D τ hτ hτT B primary p =
      EulerPacketProfileRecursion.step (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary) := profiles_step _ _ p hp
  rw [he]
  exact EulerMeanPacketProvider.meanSolve_jet_equation M _
    ⟨joinedSource_meanForcing P M D hT τ hτ hτT B primary hprimary p hp⟩ t x θ

include hT hprimary in
theorem joinedSource_high_equation (p : ℕ) (hp : 2 ≤ p)
    (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    linearPart ((joinedSourceOperators P M D τ hτ hτT B).strain (t,(x,θ)))
        (slicedJet (Icc (0 : ℝ) M.T) (joinedSourceProfiles P M D τ hτ hτT B primary p).high (t,(x,θ))) +
      fastPressure ((joinedSourceOperators P M D τ hτ hτT B).normal (t,(x,θ)))
        (pressureJet (joinedSourceProfiles P M D τ hτ hτT B primary p).highPressure (t,(x,θ))) =
      highForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary) (t,(x,θ)) := by
  let ops := joinedSourceOperators P M D τ hτ hτT B
  let a := joinedSourceProfiles P M D τ hτ hτT B primary
  have he : a p = EulerPacketProfileRecursion.step ops p a := profiles_step _ _ p hp
  change linearPart (ops.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) M.T) (a p).high (t,(x,θ))) +
    fastPressure (ops.normal (t,(x,θ))) (pressureJet (a p).highPressure (t,(x,θ))) = _
  rw [he]
  let td : Icc (0 : ℝ) D.T := ⟨t,by rw [← hT]; exact t.property⟩
  have h := EulerTransversePacketJoin.highSolve_equation τ hτ hτT B
    ⟨joinedSource_highForcing P M D hT τ hτ hτT B primary hprimary p hp⟩ td x θ
  change linearPart (D.strain (t,(x,θ)))
      (slicedJet (Icc (0 : ℝ) M.T)
        (EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B (highForce ops p a)).1 (t,(x,θ))) +
      fastPressure (D.normalField (t,(x,θ)))
        (pressureJet (EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B (highForce ops p a)).2 (t,(x,θ))) = _
  have hs : Icc (0 : ℝ) M.T = Icc (0 : ℝ) D.T := congrArg (Icc (0 : ℝ)) hT
  have hj := congrArg (fun s : Set ℝ => slicedJet s
    (EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B (highForce ops p a)).1 (t,(x,θ))) hs
  rw [hj]
  exact h

include hT hprimary in
theorem joinedSource_high_tangent (p : ℕ) (hp : 2 ≤ p)
    (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    inner ℝ (D.normalField (t,(x,θ)))
      ((joinedSourceProfiles P M D τ hτ hτT B primary p).high (t,(x,θ))) = 0 := by
  let h : Nonempty (EulerTransversePacketProvider.Forcing P D
      (highForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary))) :=
    ⟨joinedSource_highForcing P M D hT τ hτ hτT B primary hprimary p hp⟩
  have he : joinedSourceProfiles P M D τ hτ hτT B primary p =
      EulerPacketProfileRecursion.step (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary) := profiles_step _ _ p hp
  rw [he]
  change inner ℝ (D.normalField (t,(x,θ)))
    ((EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B _).1 (t,(x,θ))) = 0
  rw [EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B h]
  let td : Icc (0 : ℝ) D.T := ⟨t,by rw [← hT]; exact t.property⟩
  exact EulerTransversePacketJoin.vector_tangent τ hτ hτT B (Classical.choice h) td x θ

include hT hprimary in
theorem joinedSource_highPressure_smooth (p : ℕ) (hp : 2 ≤ p) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space × ℝ =>
      (joinedSourceProfiles P M D τ hτ hτT B primary p).highPressure (t,y)) := by
  let h : Nonempty (EulerTransversePacketProvider.Forcing P D
      (highForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary))) :=
    ⟨joinedSource_highForcing P M D hT τ hτ hτT B primary hprimary p hp⟩
  unfold joinedSourceProfiles
  rw [profiles_step _ _ p hp]
  change ContDiff ℝ ∞ (fun y : Space × ℝ =>
    (EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B
      (highForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary))).2 (t,y))
  rw [EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B h]
  exact EulerTransversePacketJoin.scalar_smooth τ hτ hτT B (Classical.choice h) t

include hT hprimary in
theorem joinedSource_meanPressure_smooth (p : ℕ) (hp : 2 ≤ p) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space × ℝ =>
      (joinedSourceProfiles P M D τ hτ hτT B primary p).meanPressure (t,y)) := by
  let h : Nonempty (EulerMeanPacketProvider.Forcing M
      (meanForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary))) :=
    ⟨joinedSource_meanForcing P M D hT τ hτ hτT B primary hprimary p hp⟩
  unfold joinedSourceProfiles
  rw [profiles_step _ _ p hp]
  change ContDiff ℝ ∞ (fun y : Space × ℝ => (EulerMeanPacketProvider.meanSolve M
    (meanForce (joinedSourceOperators P M D τ hτ hτT B) p
      (joinedSourceProfiles P M D τ hτ hτT B primary))).2 (t,y))
  rw [EulerMeanPacketProvider.meanSolve_of_admissible M _ h]
  exact (Classical.choice h).scalar_spatial_smooth t

include hT hprimary in
theorem joinedSource_meanPressure_angle (p : ℕ) (hp : 2 ≤ p) (t : ℝ) (x : Space) (θ : ℝ) :
    (pressureJet (joinedSourceProfiles P M D τ hτ hτT B primary p).meanPressure (t,(x,θ))).2
      angleDirection = 0 := by
  let h : Nonempty (EulerMeanPacketProvider.Forcing M
      (meanForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary))) :=
    ⟨joinedSource_meanForcing P M D hT τ hτ hτT B primary hprimary p hp⟩
  unfold joinedSourceProfiles
  rw [profiles_step _ _ p hp]
  change (pressureJet (EulerMeanPacketProvider.meanSolve M
    (meanForce (joinedSourceOperators P M D τ hτ hτT B) p
      (joinedSourceProfiles P M D τ hτ hτT B primary))).2 (t,(x,θ))).2 angleDirection = 0
  rw [EulerMeanPacketProvider.meanSolve_of_admissible M _ h]
  exact (Classical.choice h).scalar_angle_jet t x θ

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Classical lifted divergence zero implies membership in the actual closed L² constraint space. -/

noncomputable section

namespace EulerCylinderClassicalSolenoidal

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerLiftedGradientSpace
  EulerMetricTransport EulerTransportDerivatives EulerLiftedWeakDerivative
  EulerClassicalPressureCurl EulerLiftedCurl
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

theorem mem_of_test_integral (κ : ℝ) (m : Vector3) (u : LiftL2 P)
    (h : ∀ φ : LiftDomain P → ℝ,
      (HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift P φ x)) →
      (∫ x, inner ℝ (liftedGradient P κ m φ x) (u x) ∂liftMeasure P) = 0) :
    u ∈ divergenceFreeSpace P κ m := by
  let K := (innerSL ℝ u).ker
  have hg : Submodule.span ℝ {g : LiftL2 P | ∃ φ : LiftDomain P → ℝ,
      (HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift P φ x)) ∧
      g =ᵐ[liftMeasure P] liftedGradient P κ m φ} ≤ K := by
    apply Submodule.span_le.mpr
    rintro g ⟨φ,hφ,hgφ⟩
    change inner ℝ u g = 0
    rw [real_inner_comm,MeasureTheory.L2.inner_def]
    calc
      _ = ∫ x, inner ℝ (liftedGradient P κ m φ x) (u x) ∂liftMeasure P := by
        apply integral_congr_ae
        filter_upwards [hgφ] with x hx
        rw [hx]
      _ = 0 := h φ hφ
  have hc : gradientSpace P κ m ≤ K :=
    (Submodule.topologicalClosure_minimal _ hg (innerSL ℝ u).isClosed_ker)
  intro g hg'
  rw [real_inner_comm]
  exact hc hg'

theorem mem_of_classical (κ : ℝ) (m : Vector3) (u : LiftL2 P)
    (f : LiftDomain P → Vector3)
    (hrep : (u : LiftDomain P → Vector3) =ᵐ[liftMeasure P] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x))
    (hdiv : ∀ x, (∑ i : Fin 3, (fieldDerivative P (coordinateDirection κ m i) f x) i) = 0) :
    u ∈ divergenceFreeSpace P κ m := by
  apply mem_of_test_integral P κ m u
  intro ψ hψ
  let fi := fun (i : Fin 3) (x : LiftDomain P) => f x i
  let di := fun (i : Fin 3) => fieldDerivative P (coordinateDirection κ m i) (fi i)
  have hfi (i : Fin 3) : ∀ x, ContDiff ℝ ∞ (localFieldLift P (fi i) x) :=
    fun x => (EuclideanSpace.proj i : Vector3 →L[ℝ] ℝ).contDiff.comp (hf x)
  have hdi (i : Fin 3) : ∀ x, ContDiff ℝ ∞ (localFieldLift P (di i) x) :=
    fieldDerivative_smooth P (coordinateDirection κ m i) (fi i) (hfi i)
  have hs (x : LiftDomain P) : (∑ i : Fin 3, di i x) = 0 := by
    calc
      _ = ∑ i : Fin 3, (fieldDerivative P (coordinateDirection κ m i) f x) i := by
        apply Finset.sum_congr rfl
        intro i _
        exact fieldDerivative_linear P (EuclideanSpace.proj i) f hf (coordinateDirection κ m i) x
      _ = 0 := hdiv x
  have hI (i : Fin 3) := scalar_product_integrable P (di i) ψ (hdi i) hψ.2 hψ.1
  have hJ (i : Fin 3) := scalar_product_integrable P (fi i)
    (fieldDerivative P (coordinateDirection κ m i) ψ) (hfi i)
    (fieldDerivative_smooth P (coordinateDirection κ m i) ψ hψ.2)
    (fieldDerivative_compact P (coordinateDirection κ m i) ψ hψ.1)
  calc
    _ = ∫ x, ∑ i : Fin 3, fi i x * fieldDerivative P (coordinateDirection κ m i) ψ x
        ∂liftMeasure P := by
      apply integral_congr_ae
      filter_upwards [hrep] with x hx
      rw [hx,EuclideanSpace.inner_eq_star_dotProduct]
      change (∑ i : Fin 3, f x i * liftedGradient P κ m ψ x i) = _
      simp_rw [liftedGradient_component]
      rfl
    _ = ∑ i : Fin 3, ∫ x, fi i x * fieldDerivative P (coordinateDirection κ m i) ψ x
        ∂liftMeasure P := integral_finsetSum _ (fun i _ => hJ i)
    _ = -(∑ i : Fin 3, ∫ x, di i x * ψ x ∂liftMeasure P) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hi := scalar_integration_by_parts_test P (coordinateDirection κ m i) (fi i) ψ
        (hfi i) hψ.2 hψ.1
      change (∫ x, fi i x * fieldDerivative P (coordinateDirection κ m i) ψ x ∂liftMeasure P) =
        -(∫ x, fieldDerivative P (coordinateDirection κ m i) (fi i) x * ψ x ∂liftMeasure P)
      linarith
    _ = -(∫ x, ∑ i : Fin 3, di i x * ψ x ∂liftMeasure P) := by
      rw [integral_finsetSum _ (fun i _ => hI i)]
    _ = 0 := by
      have he : (fun x : LiftDomain P => ∑ i : Fin 3, di i x * ψ x) = 0 := by
        funext x
        rw [← Finset.sum_mul,hs x,zero_mul]
        rfl
      rw [he]
      change -(∫ _ : LiftDomain P, (0 : ℝ) ∂liftMeasure P) = 0
      rw [integral_zero,neg_zero]

end EulerCylinderClassicalSolenoidal
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine smooth ordinary solenoidal L² field remains solenoidal on the periodic cylinder. -/

noncomputable section

namespace EulerMeanCylinderSolenoidal

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerTransportDerivatives EulerMeanSolenoidal EulerVectorCalculus
  EulerCylinderSpatialEmbedding EulerCylinderClassicalSolenoidal EulerMeanSmoothRepresentative
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

omit [Fact (0 < P)] in
theorem fieldDerivative_spatial (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    (a : LiftTangent) (z : LiftDomain P) :
    fieldDerivative P a (fun x : LiftDomain P => f x.1) z = fderiv ℝ f z.1 a.1 := by
  have hi : HasFDerivAt (fun h : LiftTangent => z.1+h.1)
      (ContinuousLinearMap.fst ℝ Space ℝ) 0 :=
    (hasFDerivAt_fst : HasFDerivAt (Prod.fst : LiftTangent → Space)
      (ContinuousLinearMap.fst ℝ Space ℝ) 0).const_add z.1
  have hd := (hf.differentiable (by simp) (z.1+(0 : LiftTangent).1)).hasFDerivAt.comp
    (0 : LiftTangent) hi
  have he := congrArg (fun L : LiftTangent →L[ℝ] Space => L a) hd.fderiv
  change (fderiv ℝ (fun h : LiftTangent => f (z.1+h.1)) 0) a = _
  simpa only [Function.comp_def,Prod.fst_zero,add_zero,
    comp_apply,ContinuousLinearMap.coe_fst'] using he

omit [Fact (0 < P)] in
theorem lift_classical_divergence (κ : ℝ) (m : Space) (f : Space → Space)
    (hf : ContDiff ℝ ∞ f) (hd : ∀ x, divergence f x = 0) (z : LiftDomain P) :
    (∑ i : Fin 3, (fieldDerivative P (coordinateDirection κ m i)
      (fun x : LiftDomain P => f x.1) z) i) = 0 := by
  simp_rw [fieldDerivative_spatial P f hf]
  change (∑ i : Fin 3, (fderiv ℝ f z.1 (κ • EuclideanSpace.single i 1)) i) = 0
  simp only [map_smul,PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [← divergence_eq_coordinate_sum,hd,mul_zero]

theorem embedding_representative (u : L2) (f : Space → Space)
    (hrep : (u : Space → Space) =ᵐ[volume] f) :
    (embedding P u : LiftDomain P → Space) =ᵐ[liftMeasure P] fun z => f z.1 := by
  filter_upwards [lift_ae P u,
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure (AddCircle P)))).ae hrep] with z hl hr
  exact hl.trans hr

/-- The conclusion is membership in the actual closed lifted-gradient orthogonal complement. -/
theorem embedding_mem (κ : ℝ) (m : Space) (u : L2) (hu : u ∈ solenoidalSpace)
    (f : Space → Space) (hf : ContDiff ℝ ∞ f) (hrep : (u : Space → Space) =ᵐ[volume] f) :
    embedding P u ∈ divergenceFreeSpace P κ m := by
  apply mem_of_classical P κ m (embedding P u) (fun z : LiftDomain P => f z.1)
    (embedding_representative P u f hrep)
  · intro z
    exact hf.comp (contDiff_const.add contDiff_fst)
  · exact lift_classical_divergence P κ m f hf
      (EulerMeanClassical.solenoidal_representative_divergence u hu f hf hrep)

theorem embedding_mem_of_smooth_orbit (κ : ℝ) (m : Space) (u : L2)
    (hu : u ∈ solenoidalSpace) (hs : SmoothOrbit u) :
    embedding P u ∈ divergenceFreeSpace P κ m :=
  embedding_mem P κ m u hu (representative u hs) (representative_smooth u hs) (representative_ae u hs)

end EulerMeanCylinderSolenoidal
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal slice and scalar-pressure regularity of the actually generated source profiles. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

theorem Field.sliceDifferentiable {P T : ℝ} [Fact (0 < P)] {raw raw_t : VectorField}
    (G : Field P T raw) (H : Field P T raw_t) (hT : 0 ≤ T) (hd : TimeDerivative hT G H)
    (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) T) raw (t,(x,θ)) :=
  ⟨(G.raw_hasDerivWithinAt hT H hd t x θ).differentiableWithinAt,
    (G.raw_smooth t).differentiable (by simp) (x,θ)⟩

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (I Iprimary : EulerTransversePacketProvider.InitialData P D)

include hT in
theorem source_high_slice (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) M.T) (sourceProfiles P M D I Iprimary p).high (t,(x,θ)) := by
  let W := sourceProfileWitness P M D hT I Iprimary p
  exact W.high.sliceDifferentiable W.highDerivative M.T_pos.le W.high_time t x θ

include hT in
theorem source_mean_slice (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) M.T) (sourceProfiles P M D I Iprimary p).mean (t,(x,θ)) := by
  let W := sourceProfileWitness P M D hT I Iprimary p
  exact W.mean.sliceDifferentiable W.meanDerivative M.T_pos.le W.mean_time t x θ

include hT in
theorem source_corrector_slice (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) M.T) (sourceProfiles P M D I Iprimary p).corrector (t,(x,θ)) := by
  let W := sourceProfileWitness P M D hT I Iprimary p
  exact W.corrector.sliceDifferentiable W.correctorDerivative M.T_pos.le W.corrector_time t x θ

include hT in
theorem source_highPressure_smooth (p : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space × ℝ => (sourceProfiles P M D I Iprimary p).highPressure (t,y)) := by
  by_cases hp0 : p = 0
  · subst p
    simp only [sourceProfiles,profiles_zero]
    change ContDiff ℝ ∞ (fun _ : Space × ℝ => (0 : ℝ))
    exact contDiff_const
  by_cases hp1 : p = 1
  · subst p
    simpa only [sourceProfiles,profiles_one,homogeneousPrimary,primaryProfile] using
      (homogeneousForcing (P := P) D).scalar_spatial_smooth Iprimary t
  have hp : 2 ≤ p := by omega
  let h : Nonempty (EulerTransversePacketProvider.Forcing P D
      (highForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))) :=
    ⟨source_highForcing P M D hT I Iprimary p hp⟩
  unfold sourceProfiles
  rw [profiles_step _ _ p hp]
  change ContDiff ℝ ∞ (fun y : Space × ℝ =>
    (EulerTransversePacketProvider.highSolve P D I
      (highForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))).2 (t,y))
  rw [EulerTransversePacketProvider.highSolve_of_admissible D I _ h]
  exact (Classical.choice h).scalar_spatial_smooth I t

include hT in
theorem source_meanPressure_smooth (p : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space × ℝ => (sourceProfiles P M D I Iprimary p).meanPressure (t,y)) := by
  by_cases hp0 : p = 0
  · subst p
    simp only [sourceProfiles,profiles_zero]
    change ContDiff ℝ ∞ (fun _ : Space × ℝ => (0 : ℝ))
    exact contDiff_const
  by_cases hp1 : p = 1
  · subst p
    simp only [sourceProfiles,profiles_one,homogeneousPrimary,primaryProfile]
    change ContDiff ℝ ∞ (fun _ : Space × ℝ => (0 : ℝ))
    exact contDiff_const
  have hp : 2 ≤ p := by omega
  let h : Nonempty (EulerMeanPacketProvider.Forcing M
      (meanForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))) :=
    ⟨source_meanForcing P M D hT I Iprimary p hp⟩
  unfold sourceProfiles
  rw [profiles_step _ _ p hp]
  change ContDiff ℝ ∞ (fun y : Space × ℝ =>
    (EulerMeanPacketProvider.meanSolve M
      (meanForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))).2 (t,y))
  rw [EulerMeanPacketProvider.meanSolve_of_admissible M _ h]
  exact (Classical.choice h).scalar_spatial_smooth t

include hT in
theorem source_meanPressure_angle (p : ℕ) (t : ℝ) (x : Space) (θ : ℝ) :
    (pressureJet (sourceProfiles P M D I Iprimary p).meanPressure (t,(x,θ))).2 angleDirection = 0 := by
  by_cases hp0 : p = 0
  · subst p
    simp only [sourceProfiles,profiles_zero]
    change (pressureJet (0 : ScalarField) (t,(x,θ))).2 angleDirection = 0
    rw [pressureJet_zero]
    rfl
  by_cases hp1 : p = 1
  · subst p
    simp only [sourceProfiles,profiles_one,homogeneousPrimary,primaryProfile]
    rw [pressureJet_zero]
    rfl
  have hp : 2 ≤ p := by omega
  let h : Nonempty (EulerMeanPacketProvider.Forcing M
      (meanForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))) :=
    ⟨source_meanForcing P M D hT I Iprimary p hp⟩
  unfold sourceProfiles
  rw [profiles_step _ _ p hp]
  change (pressureJet (EulerMeanPacketProvider.meanSolve M
      (meanForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))).2
        (t,(x,θ))).2 angleDirection = 0
  rw [EulerMeanPacketProvider.meanSolve_of_admissible M _ h]
  exact (Classical.choice h).scalar_angle_jet t x θ

include hT in
theorem source_high_tangent (p : ℕ) (t : ℝ) (x : Space) (θ : ℝ) :
    inner ℝ (D.normalField (t,(x,θ))) ((sourceProfiles P M D I Iprimary p).high (t,(x,θ))) = 0 := by
  by_cases hp0 : p = 0
  · subst p
    simp only [sourceProfiles,profiles_zero]
    exact inner_zero_right _
  by_cases hp1 : p = 1
  · subst p
    simpa only [sourceProfiles,profiles_one,homogeneousPrimary,primaryProfile] using
      (homogeneousForcing (P := P) D).vector_tangent Iprimary t x θ
  have hp : 2 ≤ p := by omega
  let h : Nonempty (EulerTransversePacketProvider.Forcing P D
      (highForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))) :=
    ⟨source_highForcing P M D hT I Iprimary p hp⟩
  unfold sourceProfiles
  rw [profiles_step _ _ p hp]
  change inner ℝ (D.normalField (t,(x,θ)))
    ((EulerTransversePacketProvider.highSolve P D I
      (highForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))).1 (t,(x,θ))) = 0
  rw [EulerTransversePacketProvider.highSolve_of_admissible D I _ h]
  exact (Classical.choice h).vector_tangent I t x θ

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual inverse-frame mean profiles satisfy the closed lifted divergence constraint. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerMetricTransport
  EulerCylinderSmoothOrbit EulerCylinderClassicalSolenoidal EulerMeanCylinderSolenoidal
  EulerPacketPointJets EulerPacketProfileRecursion EulerVectorCalculus
open scoped ContDiff

theorem Field.mem_divergenceFree_of_angleIndependent {P T : ℝ} [Fact (0 < P)]
    {raw : VectorField} (G : Field P T raw) (κ : ℝ) (m : Space)
    (t : Icc (0 : ℝ) T)
    (ha : ∀ x θ, raw (t,(x,θ)) = raw (t,(x,0)))
    (hd : ∀ x, divergence (fun y : Space => raw (t,(y,0))) x = 0) :
    G.path t ∈ divergenceFreeSpace P κ m := by
  let f : Space → Space := fun y => raw (t,(y,0))
  have hf : ContDiff ℝ ∞ f := (G.raw_smooth t).comp (contDiff_id.prodMk contDiff_const)
  have hr : (G.path t : LiftDomain P → Space) =ᵐ[liftMeasure P] fun z => f z.1 := by
    filter_upwards [pointField_ae P G.path G.orbit t] with z hz
    obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
    have he := (G.raw_eq t z.1 θ).symm.trans (ha z.1 θ)
    rw [hθ] at he
    exact hz.trans he
  apply mem_of_classical P κ m (G.path t) (fun z : LiftDomain P => f z.1) hr
  · intro z
    exact hf.comp (contDiff_const.add contDiff_fst)
  · exact lift_classical_divergence P κ m f hf hd

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (I Iprimary : EulerTransversePacketProvider.InitialData P D)

def sourceMeanPullbackField (p : ℕ) :
    Field P M.T (fun z => (sourceOperators P M D I).inverseFrame z
      ((sourceProfiles P M D I Iprimary p).mean z)) :=
  (sourceCoefficientData P M D I hT).inverse.multiply
    (sourceProfileWitness P M D hT I Iprimary p).mean

include hT in
theorem sourceMeanPullback_divergence (A : SourceCoefficientAgreement M D)
    (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : Space) :
    divergence (fun y : Space => (sourceOperators P M D I).inverseFrame (t,(y,0))
      ((sourceProfiles P M D I Iprimary p).mean (t,(y,0)))) x = 0 := by
  by_cases hp0 : p = 0
  · subst p
    simp only [sourceProfiles,profiles_zero]
    change divergence (fun y : Space => (sourceOperators P M D I).inverseFrame (t,(y,0)) 0) x = 0
    simp [divergence]
  by_cases hp1 : p = 1
  · subst p
    simp only [sourceProfiles,profiles_one,homogeneousPrimary,primaryProfile]
    simp [divergence]
  have hp : 2 ≤ p := by omega
  let h : Nonempty (EulerMeanPacketProvider.Forcing M
      (meanForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))) :=
    ⟨source_meanForcing P M D hT I Iprimary p hp⟩
  have he : sourceProfiles P M D I Iprimary p =
      EulerPacketProfileRecursion.step (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary) :=
    profiles_step _ _ p hp
  have hf : (fun y : Space => (sourceOperators P M D I).inverseFrame (t,(y,0))
      ((sourceProfiles P M D I Iprimary p).mean (t,(y,0)))) =
      fun y => M.inverseFrame (t,(y,0))
        ((EulerMeanPacketProvider.meanSolve M
          (meanForce (sourceOperators P M D I) p (sourceProfiles P M D I Iprimary))).1 (t,(y,0))) := by
    funext y
    rw [sourceInverse_eq_mean P M D I A t y 0,he]
    rfl
  rw [hf]
  exact EulerMeanPacketProvider.meanSolve_divergence M _ h t x 0

theorem sourceMeanPullbackField_mem (A : SourceCoefficientAgreement M D) (κ : ℝ) (m : Space)
    (p : ℕ) (t : Icc (0 : ℝ) M.T) :
    (sourceMeanPullbackField P M D hT I Iprimary p).path t ∈ divergenceFreeSpace P κ m := by
  apply Field.mem_divergenceFree_of_angleIndependent _ κ m t
  · intro x θ
    change D.FInv.field (D.clamp t) x ((sourceProfiles P M D I Iprimary p).mean (t,(x,θ))) =
      D.FInv.field (D.clamp t) x ((sourceProfiles P M D I Iprimary p).mean (t,(x,0)))
    rw [(sourceProfileWitness P M D hT I Iprimary p).mean_angle t x θ]
  · exact sourceMeanPullback_divergence P M D hT I Iprimary A p t

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine mean and high constraints for the joined recursively constructed family. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerPacketPointJets
  EulerPacketProfileRecursion EulerVectorCalculus

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)

theorem joinedSource_corrector_eq
    (hc : primary.corrector = D.curlCorrector P primary.high)
    (p : ℕ) (hp : 1 ≤ p) :
    (joinedSourceProfiles P M D τ hτ hτT B primary p).corrector =
      D.curlCorrector P (joinedSourceProfiles P M D τ hτ hτT B primary p).high := by
  by_cases hp1 : p = 1
  · subst p
    simpa only [joinedSourceProfiles,profiles_one] using hc
  exact profiles_corrector (joinedSourceOperators P M D τ hτ hτT B) primary p (by omega)

include hT hprimary in
theorem joinedSource_high_mean_zero
    (hm : ∀ (t : Icc (0 : ℝ) M.T) x, (∫ θ in (0 : ℝ)..P, primary.high (t,(x,θ))) = 0)
    (p : ℕ) (hp : 1 ≤ p) (t : Icc (0 : ℝ) M.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, (joinedSourceProfiles P M D τ hτ hτT B primary p).high (t,(x,θ))) = 0 := by
  by_cases hp1 : p = 1
  · subst p
    simpa only [joinedSourceProfiles,profiles_one] using hm t x
  have hp2 : 2 ≤ p := by omega
  let h : Nonempty (EulerTransversePacketProvider.Forcing P D
      (highForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary))) :=
    ⟨joinedSource_highForcing P M D hT τ hτ hτT B primary hprimary p hp2⟩
  have he : joinedSourceProfiles P M D τ hτ hτT B primary p =
      EulerPacketProfileRecursion.step (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary) := profiles_step _ _ p hp2
  rw [he]
  change (∫ θ in (0 : ℝ)..P,
    (EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B _).1 (t,(x,θ))) = 0
  rw [EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B h]
  exact EulerTransversePacketJoin.vector_mean_zero τ hτ hτT B (Classical.choice h) t x

include hT hprimary in
theorem joinedSource_high_tangent_all
    (ht : ∀ (t : Icc (0 : ℝ) M.T) x θ,
      inner ℝ (D.normalField (t,(x,θ))) (primary.high (t,(x,θ))) = 0)
    (p : ℕ) (hp : 1 ≤ p) (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    inner ℝ (D.normalField (t,(x,θ)))
      ((joinedSourceProfiles P M D τ hτ hτT B primary p).high (t,(x,θ))) = 0 := by
  by_cases hp1 : p = 1
  · subst p
    simpa only [joinedSourceProfiles,profiles_one] using ht t x θ
  exact joinedSource_high_tangent P M D hT τ hτ hτT B primary hprimary p (by omega) t x θ

def joinedMeanPullbackField (p : ℕ) :
    Field P M.T (fun z => (joinedSourceOperators P M D τ hτ hτT B).inverseFrame z
      ((joinedSourceProfiles P M D τ hτ hτT B primary p).mean z)) :=
  (joinedSourceCoefficientData P M D τ hτ hτT B hT).inverse.multiply
    (joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary p).mean

include hT hprimary in
theorem joinedMeanPullback_divergence (hmean : primary.mean = 0)
    (A : SourceCoefficientAgreement M D) (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : Space) :
    divergence (fun y : Space => (joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(y,0))
      ((joinedSourceProfiles P M D τ hτ hτT B primary p).mean (t,(y,0)))) x = 0 := by
  by_cases hp0 : p = 0
  · subst p
    simp only [joinedSourceProfiles,profiles_zero]
    change divergence (fun y : Space => (joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(y,0)) 0) x = 0
    simp [divergence]
  by_cases hp1 : p = 1
  · subst p
    simp only [joinedSourceProfiles,profiles_one,hmean,Pi.zero_apply]
    simp [divergence]
  have hp : 2 ≤ p := by omega
  let h : Nonempty (EulerMeanPacketProvider.Forcing M
      (meanForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary))) :=
    ⟨joinedSource_meanForcing P M D hT τ hτ hτT B primary hprimary p hp⟩
  have he : joinedSourceProfiles P M D τ hτ hτT B primary p =
      EulerPacketProfileRecursion.step (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary) := profiles_step _ _ p hp
  have hf : (fun y : Space => (joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(y,0))
      ((joinedSourceProfiles P M D τ hτ hτT B primary p).mean (t,(y,0)))) =
      fun y => M.inverseFrame (t,(y,0))
        ((EulerMeanPacketProvider.meanSolve M (meanForce (joinedSourceOperators P M D τ hτ hτT B) p
          (joinedSourceProfiles P M D τ hτ hτT B primary))).1 (t,(y,0))) := by
    funext y
    rw [joinedInverse_eq_mean P M D τ hτ hτT B A t y 0,he]
    rfl
  rw [hf]
  exact EulerMeanPacketProvider.meanSolve_divergence M _ h t x 0

theorem joinedMeanPullbackField_mem (hmean : primary.mean = 0)
    (A : SourceCoefficientAgreement M D) (κ : ℝ) (m : Space)
    (p : ℕ) (t : Icc (0 : ℝ) M.T) :
    (joinedMeanPullbackField P M D hT τ hτ hτT B primary hprimary p).path t ∈
      divergenceFreeSpace P κ m := by
  apply Field.mem_divergenceFree_of_angleIndependent _ κ m t
  · intro x θ
    change D.FInv.field (D.clamp t) x ((joinedSourceProfiles P M D τ hτ hτT B primary p).mean (t,(x,θ))) =
      D.FInv.field (D.clamp t) x ((joinedSourceProfiles P M D τ hτ hτT B primary p).mean (t,(x,0)))
    rw [(joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary p).mean_angle t x θ]
  · exact joinedMeanPullback_divergence P M D hT τ hτ hτT B primary hprimary hmean A p t

end EulerPacketCylinderField
end
end EulerChunkUnit


