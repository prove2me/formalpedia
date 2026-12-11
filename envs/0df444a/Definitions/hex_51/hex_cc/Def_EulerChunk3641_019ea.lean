-- Prove2me | Definitions.hex_51.hex_cc.Def_EulerChunk3641_019ea
-- name    : EulerChunk3641_019ea
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:55:31.466185+00:00
-- url     : https://prove2.me/theorems/51cc3fec-fe2b-5981-898a-477ec2b5b614
-- title:
--   EulerChunk3641_019ea
-- statement:
--   EulerChunk3641_019ea is the next chunk after EulerChunk3641_019db in the Euler chunk development (POST-SEQUENCE row126 pred 019db). Its sole first import is Definitions.Def_EulerChunk3641_019db, now published on the server (PUBLISHED run519 2nd poll, job e61ce2eb-d27b-4cab-9ee2-66b8a4d22616, theorem_id 4d42a9ea-fff3-535b-a73b-78e74a8b38a6, server sha 56fdbb43 == posted; server name EulerChunk3641_019db == staged L1 exactly, no repoint). The header is COMPLETE with sole L1 to 019db per staging metadata (112 imports stripped, genuine EXIT0 at stage; sole-L1 rebuild EXIT0 this run, no failed bytes). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments; gate519 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019ea (7.6s) WALL 9.53s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (wave2/euler-chunk/sandbox; sandbox byte-identical asserted; sandbox-clear 0s cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/euler/019ea-successor/metadata.json (d2d24b03).

import Definitions.hex_4d.hex_42.Def_EulerChunk3641_019db

section EulerChunkUnit

/-! The four-dimensional transport velocity associated with a lifted
solenoidal field has zero ordinary trace on the real covering space. -/

noncomputable section

namespace EulerLiftedTransportTrace

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerSmoothLimit EulerClassicalDivergence
open scoped ContDiff

def transportLinear (κ : ℝ) (m : Vector3) : Vector3 →L[ℝ] LiftTangent :=
  (κ • ContinuousLinearMap.id ℝ Vector3).prod (toDual ℝ Vector3 m)

@[simp] theorem transportLinear_apply (κ : ℝ) (m v : Vector3) :
    transportLinear κ m v = transportDirection κ m v := rfl

@[simp] theorem transportLinear_single (κ : ℝ) (m : Vector3) (i : Fin 3) :
    transportLinear κ m (EuclideanSpace.single i 1) = coordinateDirection κ m i := by
  apply Prod.ext
  · rfl
  · simp [transportLinear,coordinateDirection,EuclideanSpace.inner_single_right]

theorem trace_transportLinear (κ : ℝ) (m : Vector3) (L : LiftTangent →L[ℝ] Vector3) :
    LinearMap.trace ℝ LiftTangent ((transportLinear κ m).comp L).toLinearMap =
      ∑ i : Fin 3, (L (coordinateDirection κ m i)) i := by
  change LinearMap.trace ℝ LiftTangent ((transportLinear κ m).toLinearMap ∘ₗ L.toLinearMap) = _
  rw [LinearMap.trace_comp_comm']
  change LinearMap.trace ℝ Vector3 (L.comp (transportLinear κ m)).toLinearMap = _
  rw [← coordinateTrace_eq_linearTrace]
  simp only [coordinateTrace,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,transportLinear_single]
  rfl

variable (P κ : ℝ) (m : Vector3) (g : LiftDomain P → Vector3)

def coverVelocity (z : LiftTangent) : LiftTangent :=
  transportDirection κ m (g (coveringMap P z))

theorem coverVelocity_trace
    (hg : ∀ q, ContDiff ℝ ∞ (localFieldLift P g q)) (z : LiftTangent) :
    LinearMap.trace ℝ LiftTangent (fderiv ℝ (coverVelocity P κ m g) z).toLinearMap =
      ∑ i : Fin 3, (fieldDerivative P (coordinateDirection κ m i) g (coveringMap P z)) i := by
  have he : g ∘ coveringMap P = localFieldLift P g 0 := by
    funext w
    simp [localFieldLift,coveringMap]
  have hdg : Differentiable ℝ (g ∘ coveringMap P) := by
    rw [he]
    exact (hg 0).differentiable (by simp)
  have hd := (transportLinear κ m).hasFDerivAt.comp z (hdg z).hasFDerivAt
  change HasFDerivAt (coverVelocity P κ m g) ((transportLinear κ m).comp (fderiv ℝ (g ∘ coveringMap P) z)) z at hd
  rw [hd.fderiv,trace_transportLinear,he]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fieldDerivative,fderiv_localFieldLift_cover]

variable [Fact (0 < P)]

theorem coverVelocity_trace_zero (u : LiftL2 P)
    (hu : u ∈ divergenceFreeSpace P κ m)
    (hrep : (u : LiftDomain P → Vector3) =ᵐ[liftMeasure P] g)
    (hg : ∀ q, ContDiff ℝ ∞ (localFieldLift P g q)) (z : LiftTangent) :
    LinearMap.trace ℝ LiftTangent (fderiv ℝ (coverVelocity P κ m g) z).toLinearMap = 0 := by
  rw [coverVelocity_trace P κ m g hg]
  exact divergenceFree_classical_divergence_zero P κ m u hu g hrep hg _

end EulerLiftedTransportTrace
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual lifted velocity retains the small normal component in its
coefficient estimates. No division by the packet amplitude is used. -/

noncomputable section


namespace EulerLiftedSmoothTimeField

open InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerLiftedTransportTrace EulerPacketCylinderField EulerCylinderScalarPrimitive
open scoped ContDiff BoundedContinuousFunction

def angularInjection : Space →L[ℝ] LiftTangent :=
  (ContinuousLinearMap.inr ℝ Space ℝ).comp scalarProject

theorem angularInjection_norm : ‖angularInjection‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  change ‖((0 : Space), scalarProject v)‖ ≤ 1 * ‖v‖
  simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul,
    scalarProject_norm] using scalarProject.le_opNorm v

theorem spatialInjection_norm : ‖ContinuousLinearMap.inl ℝ Space ℝ‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  simp

theorem transportLinear_split (κ : ℝ) (m : Space) :
    transportLinear κ m = κ • ContinuousLinearMap.inl ℝ Space ℝ +
      angularInjection.comp (normalComponentMap m) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · simp [transportLinear, angularInjection]
  · simp [transportLinear, angularInjection]

theorem transport_tensor_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : ℝ) (m : Space) {n : ℕ} (A : E [×n]→L[ℝ] Space) :
    ‖(transportLinear κ m).compContinuousMultilinearMap A‖ ≤
      |κ| * ‖A‖ + ‖(normalComponentMap m).compContinuousMultilinearMap A‖ := by
  have he : (transportLinear κ m).compContinuousMultilinearMap A =
      κ • (ContinuousLinearMap.inl ℝ Space ℝ).compContinuousMultilinearMap A +
        angularInjection.compContinuousMultilinearMap
          ((normalComponentMap m).compContinuousMultilinearMap A) := by
    apply ContinuousMultilinearMap.ext
    intro v
    exact congrArg (fun L : Space →L[ℝ] LiftTangent => L (A v)) (transportLinear_split κ m)
  rw [he]
  calc
    _ ≤ ‖κ • (ContinuousLinearMap.inl ℝ Space ℝ).compContinuousMultilinearMap A‖ +
        ‖angularInjection.compContinuousMultilinearMap
          ((normalComponentMap m).compContinuousMultilinearMap A)‖ := norm_add_le _ _
    _ ≤ |κ| * (1 * ‖A‖) +
        1 * ‖(normalComponentMap m).compContinuousMultilinearMap A‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (((ContinuousLinearMap.inl ℝ Space ℝ).norm_compContinuousMultilinearMap_le A).trans
            (mul_le_mul_of_nonneg_right spatialInjection_norm (norm_nonneg A))) (abs_nonneg κ)
      · exact (angularInjection.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_right angularInjection_norm (norm_nonneg _))
    _ = _ := by rw [one_mul, one_mul]

variable {K E : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] LiftTangent) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] LiftTangent) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] Space)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] Space)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] LiftTangent)) := inferInstance

def lift (A : SmoothTimeField K E Space) (κ : ℝ) (m : Space) : SmoothTimeField K E LiftTangent :=
  A.map (transportLinear κ m)

@[simp] theorem lift_apply (A : SmoothTimeField K E Space) (κ : ℝ) (m : Space) (t : K) (x : E) :
    (lift A κ m).field t x = (κ • A.field t x, inner ℝ m (A.field t x)) := rfl

theorem lift_jet_norm_le (A : SmoothTimeField K E Space) (κ : ℝ) (m : Space) (n : ℕ) :
    ‖(lift A κ m).jet n‖ ≤ |κ| * ‖A.jet n‖ + ‖(A.map (normalComponentMap m)).jet n‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  change ‖(transportLinear κ m).compContinuousMultilinearMap (A.jet n t x)‖ ≤ _
  exact (transport_tensor_norm κ m _).trans
    (add_le_add
      (mul_le_mul_of_nonneg_left
        (((A.jet n t).norm_coe_le_norm x).trans ((A.jet n).norm_coe_le_norm t)) (abs_nonneg κ))
      ((((A.map (normalComponentMap m)).jet n t).norm_coe_le_norm x).trans
        (((A.map (normalComponentMap m)).jet n).norm_coe_le_norm t)))

theorem lift_jet_norm_le_full (A : SmoothTimeField K E Space) (κ : ℝ) (m : Space) (n : ℕ) :
    ‖(lift A κ m).jet n‖ ≤ (|κ| + ‖m‖) * ‖A.jet n‖ := by
  apply (lift_jet_norm_le A κ m n).trans
  have hm := ((A.map_jet_norm_le (normalComponentMap m) n).trans
    (mul_le_mul_of_nonneg_right (normalComponentMap_norm_le m) (norm_nonneg (A.jet n))))
  simpa only [add_mul] using add_le_add (le_refl (|κ| * ‖A.jet n‖)) hm

end EulerLiftedSmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed all-order correction and its true time derivative
are actual smooth bounded cover coefficients. Their quantitative bounds
come from the checked weighted Sobolev estimates. -/

noncomputable section


namespace EulerAllOrderDriftCorrection

open Set EulerLiftedGradientSpace EulerAllOrderCorrectionData EulerCylinderSobolevSpace
  EulerCylinderCoordinates EulerLiftedSmoothTimeField
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] Vector3) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] Vector3) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Vector3)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Vector3)) := inferInstance

def Budget.correctionCoefficient (B : Budget P hT A) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent Vector3 :=
  (B.fieldTower P).toSmoothTimeField

def Budget.correctionDerivativeCoefficient (B : Budget P hT A) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent Vector3 :=
  (B.timeDerivativeTower P).toSmoothTimeField

theorem Budget.correctionCoefficient_timeDerivative (B : Budget P hT A) :
    SmoothTimeField.TimeDerivative T hT.le (B.correctionCoefficient P)
      (B.correctionDerivativeCoefficient P) :=
  (B.fieldTower P).toSmoothTimeField_timeDerivative_of_interior (B.timeDerivativeTower P)
    hT.le 6 (by norm_num) (B.fieldTower_hasDerivAt_timeDerivativeTower P 6 le_rfl)

theorem Budget.correctionCoefficient_jet_bound (B : Budget P hT A) (n : ℕ) :
    ‖(B.correctionCoefficient P).jet n‖ ≤
      (sobolevEmbeddingConstant P 3 * B.correctionSize P) *
        (‖coordinateEquiv.symm.toContinuousLinearMap‖ * (B.reducedRadius P)⁻¹)^n *
          (n.factorial : ℝ)^2 :=
  (B.fieldTower P).toSmoothTimeField_jet_weighted n (B.reducedRadius P)
    (B.correctionSize P) (B.reducedRadius_pos P) (B.correctionSize_nonneg P)
    (B.fieldTower_reducedNorm P (n+6) n le_rfl)

theorem Budget.correctionDerivativeCoefficient_jet_bound (B : Budget P hT A)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ (n : ℕ) (t : Icc (0 : ℝ) T),
      EulerSobolevGevreyOperators.weightedNorm P 6 n (B.reducedRadius P)
        ((B.timeDerivativeTower P).realization (n+6) t) ≤ C) (n : ℕ) :
    ‖(B.correctionDerivativeCoefficient P).jet n‖ ≤
      (sobolevEmbeddingConstant P 3 * C) *
        (‖coordinateEquiv.symm.toContinuousLinearMap‖ * (B.reducedRadius P)⁻¹)^n *
          (n.factorial : ℝ)^2 :=
  (B.timeDerivativeTower P).toSmoothTimeField_jet_weighted n (B.reducedRadius P)
    C (B.reducedRadius_pos P) hC (hb n)

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine descended derivative tensors of a smooth cylinder field
lie in cylinder L² whenever its actual coordinate words do. The bound
keeps the ordered-word sum; there is no extra alphabet factor. -/

noncomputable section


namespace EulerCylinderJetLp

open Set MeasureTheory EulerLiftedGradientSpace EulerMetricTransport EulerCylinderCoordinates
  EulerCylinderSobolev EulerCylinderSmoothOrbit EulerCylinderCoverDescent
open scoped ContDiff ENNReal NNReal

variable (P : ℝ) [Fact (0 < P)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fact (0 < P)] [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem cover_periodic (f : LiftDomain P → V) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    f (coveringMap P (z.1,(c : ℝ)+z.2)) = f (coveringMap P z) :=
  congrArg f (EulerCylinderMeasureDescent.coveringMap_deck P c z)

def tensor (f : LiftDomain P → V) (n : ℕ) (q : LiftDomain P) : LiftTangent [×n]→L[ℝ] V :=
  jetSeries P (fun z => f (coveringMap P z)) q n

theorem tensor_continuous (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) (n : ℕ) :
    Continuous (tensor P f n) :=
  descend_continuous P _
    ((coverField_contDiff P f hf).continuous_iteratedFDeriv ENat.LEInfty.out)
    (fiber_constant_of_deck P _ (iteratedFDeriv_deck P _ (cover_periodic P f) n))

theorem tensor_norm_le (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) (n : ℕ) (q : LiftDomain P) :
    ‖tensor P f n q‖ ≤ ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
      ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖ := by
  have h := coverField_tensor_norm_le P n f hf (sectionPoint P q)
  simpa only [tensor, jetSeries, descend, coveringMap_sectionPoint] using h

theorem tensor_memLp (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) (n : ℕ)
    (hLp : ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative P w f) 2 (liftMeasure P)) :
    MemLp (tensor P f n) 2 (liftMeasure P) := by
  have hs : MemLp (fun q => ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖)
      2 (liftMeasure P) := memLp_finsetSum _ (fun w _ => (hLp w).norm)
  apply (hs.const_mul (‖coordinateEquiv.symm.toContinuousLinearMap‖^n)).of_le
    (tensor_continuous P f hf n).aestronglyMeasurable
  filter_upwards [] with q
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) n)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))]
  exact tensor_norm_le P f hf n q

theorem tensor_eLpNorm_le (f : LiftDomain P → V)
    (hf : ∀ q, ContDiff ℝ ∞ (localFieldLift P f q)) (n : ℕ)
    (hLp : ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative P w f) 2 (liftMeasure P)) :
    (eLpNorm (tensor P f n) 2 (liftMeasure P)).toReal ≤
      ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
        ∑ w : Fin n → Fin 4, (eLpNorm (iteratedFieldDerivative P w f) 2 (liftMeasure P)).toReal := by
  let C : ℝ≥0 := ⟨‖coordinateEquiv.symm.toContinuousLinearMap‖^n, pow_nonneg (norm_nonneg _) n⟩
  have hA : eLpNorm (tensor P f n) 2 (liftMeasure P) ≤
      (C : ℝ≥0∞) * eLpNorm
        (fun q => ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖) 2 (liftMeasure P) := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    filter_upwards [] with q
    apply NNReal.coe_le_coe.mp
    change ‖tensor P f n q‖ ≤ ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
      ‖∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖‖
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
    exact tensor_norm_le P f hf n q
  have he : (fun q => ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f q‖) =
      ∑ w : Fin n → Fin 4, (fun q => ‖iteratedFieldDerivative P w f q‖) := by
    funext q
    simp only [Finset.sum_apply]
  rw [he] at hA
  have hB := eLpNorm_sum_le
    (fun w (_ : w ∈ (Finset.univ : Finset (Fin n → Fin 4))) => (hLp w).1.norm)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simp only [eLpNorm_norm] at hB
  have hC : (C : ℝ≥0∞) * ∑ w : Fin n → Fin 4,
      eLpNorm (iteratedFieldDerivative P w f) 2 (liftMeasure P) ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    exact ENNReal.sum_ne_top.mpr (fun w _ => (hLp w).eLpNorm_ne_top)
  have hm : (C : ℝ≥0∞) * eLpNorm
      (∑ w : Fin n → Fin 4, (fun q => ‖iteratedFieldDerivative P w f q‖)) 2 (liftMeasure P) ≤
      (C : ℝ≥0∞) * ∑ w : Fin n → Fin 4,
        eLpNorm (iteratedFieldDerivative P w f) 2 (liftMeasure P) := by gcongr
  have h := ENNReal.toReal_mono hC (hA.trans hm)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_sum (fun w _ => (hLp w).eLpNorm_ne_top)] at h
  exact h

end EulerCylinderJetLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual smooth four-dimensional coefficients of the corrected packet.
The lifted field equals the constructed exact velocity, has the genuine
time derivative, is periodic, and has zero divergence. -/

noncomputable section


namespace EulerAllOrderDriftCorrection

open Set MeasureTheory EulerAllOrderCorrectionData EulerLiftedGradientSpace EulerSmoothLimit
  EulerPacketCylinderField EulerPacketProfileRecursion EulerCylinderSmoothOrbit
  EulerLiftedSmoothTimeField EulerLiftedTransportTrace EulerMetricTransport
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A) {raw raw_t : VectorField}

def Budget.packetCoefficient (G : Field P T raw) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent Space :=
  G.toSmoothTimeField.add (B.correctionCoefficient P)

def Budget.packetDerivativeCoefficient (H : Field P T raw_t) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent Space :=
  H.toSmoothTimeField.add (B.correctionDerivativeCoefficient P)

def Budget.liftedPacketCoefficient (G : Field P T raw) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent :=
  lift (B.packetCoefficient P G) A.κ A.direction

def Budget.liftedPacketDerivativeCoefficient (H : Field P T raw_t) :
    SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent :=
  lift (B.packetDerivativeCoefficient P H) A.κ A.direction

theorem Budget.packetCoefficient_eq_corrected (G : Field P T raw)
    (hG : A.approximation = G.toFieldTower) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    (B.packetCoefficient P G).field t x = (B.correctedFieldTower P).pointField t (coveringMap P x) := by
  rw [B.correctedFieldTower_eq P, FieldTower.add_pointField, hG]
  change G.toSmoothTimeField.field t x + (B.fieldTower P).pointField t (coveringMap P x) = _
  rw [G.toSmoothTimeField_apply]
  change raw (t,x) + (B.fieldTower P).pointField t (coveringMap P x) =
    G.toFieldTower.pointField t (x.1,(x.2 : AddCircle P)) +
      (B.fieldTower P).pointField t (coveringMap P x)
  rw [G.toFieldTower_pointField_raw]

theorem Budget.liftedPacketCoefficient_eq_corrected (G : Field P T raw)
    (hG : A.approximation = G.toFieldTower) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    (B.liftedPacketCoefficient P G).field t x =
      transportDirection A.κ A.direction ((B.correctedFieldTower P).pointField t (coveringMap P x)) := by
  change transportDirection A.κ A.direction ((B.packetCoefficient P G).field t x) = _
  rw [B.packetCoefficient_eq_corrected P G hG]

theorem Budget.packetCoefficient_timeDerivative (G : Field P T raw) (H : Field P T raw_t)
    (h : TimeDerivative hT.le G H) :
    SmoothTimeField.TimeDerivative T hT.le (B.packetCoefficient P G)
      (B.packetDerivativeCoefficient P H) :=
  (G.toSmoothTimeField_timeDerivative H hT.le h).add (B.correctionCoefficient_timeDerivative P)

theorem Budget.liftedPacketCoefficient_timeDerivative (G : Field P T raw) (H : Field P T raw_t)
    (h : TimeDerivative hT.le G H) :
    SmoothTimeField.TimeDerivative T hT.le (B.liftedPacketCoefficient P G)
      (B.liftedPacketDerivativeCoefficient P H) :=
  (B.packetCoefficient_timeDerivative P G H h).map (transportLinear A.κ A.direction)

theorem Budget.liftedPacketCoefficient_periodic (G : Field P T raw)
    (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    (B.liftedPacketCoefficient P G).field t (x.1,(c : ℝ)+x.2) =
      (B.liftedPacketCoefficient P G).field t x := by
  have hc : coveringMap P (x.1,(c : ℝ)+x.2) = coveringMap P x :=
    EulerCylinderMeasureDescent.coveringMap_deck P c x
  change transportDirection A.κ A.direction
    (EulerCylinderSmoothOrbit.pointField P G.path G.orbit t (coveringMap P (x.1,(c : ℝ)+x.2)) +
      (B.fieldTower P).pointField t (coveringMap P (x.1,(c : ℝ)+x.2))) = _
  rw [hc]
  rfl

theorem Budget.liftedPacketCoefficient_trace (G : Field P T raw)
    (hG : A.approximation = G.toFieldTower) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    LinearMap.trace ℝ LiftTangent
      (fderiv ℝ ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) x).toLinearMap = 0 := by
  have he : ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) =
      coverVelocity P A.κ A.direction ((B.correctedFieldTower P).pointField t) :=
    funext (B.liftedPacketCoefficient_eq_corrected P G hG t)
  rw [he]
  exact coverVelocity_trace_zero P A.κ A.direction ((B.correctedFieldTower P).pointField t)
    ((B.correctedFieldTower P).field t) (B.correctedFieldTower_divergence P t)
    ((B.correctedFieldTower P).pointField_ae t) ((B.correctedFieldTower P).pointField_smooth t) x

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! The exact Sobolev equation is the literal pointwise normalized equation
for the canonical smooth representatives. No pointwise PDE is assumed. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerLiftedGradientSpace
  EulerAllOrderCorrectionData EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSobolevPointEvaluation EulerSobolevPointMultiplication EulerSobolevCoefficientPressure
  EulerCorrectionOperators EulerCorrectionResidualCancellation EulerSobolevTransport
  EulerMetricTransport EulerTransportDerivatives EulerLiftedWeakDerivative
  EulerSpatialSobolevInverse EulerVectorCylinder EulerVolterraConvolution
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ}

private theorem coefficient_value_ae (C : SmoothCoefficient P)
    {q : ℕ} (K : CoefficientJet P standardDirection q C)
    (u : SobolevSpace P q) (f : LiftDomain P → Vector3)
    (hu : (value P u : LiftDomain P → Vector3) =ᵐ[liftMeasure P] f) :
    (value P (coefficientSobolevOperator P K u) : LiftDomain P → Vector3) =ᵐ[liftMeasure P]
      fun x => C.coefficient x (f x) := by
  rw [coefficientSobolevOperator_value]
  filter_upwards [C.operator_ae (value P u),hu] with x hc hf
  exact hc.trans (congrArg (C.coefficient x) hf)

def pointNonlinearity (A : Data P T) (Z : FieldTower P T)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) : Vector3 :=
  (A.linear.coefficient t).coefficient x (Z.pointField t x) +
    fieldFDeriv P (Z.pointField t) x (transportDirection A.κ A.direction (Z.pointField t x)) +
    ∑ i : Fin 3, (Z.pointField t x) i •
      ((A.quadratic i).coefficient t).coefficient x (Z.pointField t x)

theorem pointNonlinearity_continuous (A : Data P T) (Z : FieldTower P T)
    (t : Icc (0 : ℝ) T) : Continuous (pointNonlinearity P A Z t) := by
  have hZ := smoothField_continuous P _ (Z.pointField_smooth t)
  have hDZ := smoothField_continuous P _ (fieldFDeriv_smooth P _ (Z.pointField_smooth t))
  have hdir : Continuous (fun x => transportDirection A.κ A.direction (Z.pointField t x)) :=
    (hZ.const_smul A.κ).prodMk (continuous_const.inner hZ)
  have hC := smoothField_continuous P _ (A.linear.coefficient t).smooth
  have hsum : Continuous (fun x => ∑ i : Fin 3, (Z.pointField t x) i •
      ((A.quadratic i).coefficient t).coefficient x (Z.pointField t x)) := by
    apply continuous_finsetSum
    intro i _
    exact ((coordinate 3 i).continuous.comp hZ).smul
      ((smoothField_continuous P _ ((A.quadratic i).coefficient t).smooth).clm_apply hZ)
  exact ((hC.clm_apply hZ).add (hDZ.clm_apply hdir)).add hsum

theorem nonlinearity_value_ae (A : Data P T) (Z : FieldTower P T)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    (value P (nonlinearity P (A.atOrder P q) hq t (Z.realization (q+1) t)) :
      LiftDomain P → Vector3) =ᵐ[liftMeasure P] pointNonlinearity P A Z t := by
  let u := Z.realization (q+1) t
  let a := coefficientSobolevOperator P (A.linear.jet q t) (truncateOperator P q u)
  let b := transportBilinear P hq (velocityComponents A.κ A.direction)
    (velocityComponents_norm A.κ A.direction A.scale_bound A.direction_bound) u u
  let c := algebraicBilinear P hq
    (fun i => coefficientSobolevOperator P ((A.quadratic i).jet q t)) u u
  have hu : (value P u : LiftDomain P → Vector3) =ᵐ[liftMeasure P] Z.pointField t := by
    rw [Z.value_eq]
    exact Z.pointField_ae t
  have ha := coefficient_value_ae P (A.linear.coefficient t) (A.linear.jet q t)
    (truncateOperator P q u) (Z.pointField t) (by simpa only [value_truncateOperator] using hu)
  have hb := transportBilinear_ae P hq (velocityComponents A.κ A.direction)
    (velocityComponents_norm A.κ A.direction A.scale_bound A.direction_bound)
    u u (Z.pointField t) (Z.pointField t) hu hu (Z.pointField_smooth t)
  have hc := algebraicBilinear_ae P hq (fun i => (A.quadratic i).coefficient t)
    (fun i => (A.quadratic i).jet q t) u u (Z.pointField t) (Z.pointField t) hu hu
  change ((valueOperator P q) (a+(b+c)) : LiftDomain P → Vector3) =ᵐ[liftMeasure P] _
  rw [map_add,map_add]
  filter_upwards [Lp.coeFn_add (value P a) (value P b+value P c),
    Lp.coeFn_add (value P b) (value P c),ha,hb,hc] with x hx hy ha hb hc
  change (value P a+(value P b+value P c)) x = _
  simp only [Pi.add_apply] at hx hy
  change (value P a) x = _ at ha
  change (value P b) x = _ at hb
  change (value P c) x = _ at hc
  rw [hx,hy,ha,hb,hc]
  have hd : (∑ i : Fin 4, velocityComponents A.κ A.direction i (Z.pointField t x) •
      fieldDerivative P (standardDirection i) (Z.pointField t) x) =
      fieldFDeriv P (Z.pointField t) x (transportDirection A.κ A.direction (Z.pointField t x)) := by
    rw [← velocityComponents_direction A.κ A.direction, map_sum]
    simp only [map_smul]
    rfl
  rw [hd]
  exact (add_assoc _ _ _).symm

theorem pointEvaluation_nonlinearity (A : Data P T) (Z : FieldTower P T)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    pointEvaluation P x (restrictOperator P (by omega : 3 ≤ q)
      (nonlinearity P (A.atOrder P q) hq t (Z.realization (q+1) t))) =
      pointNonlinearity P A Z t x := by
  apply pointEvaluation_eq P x _ _ (pointNonlinearity_continuous P A Z t)
  simpa only [value_restrictOperator] using nonlinearity_value_ae P A Z q hq t

namespace ExactLiftedPacket

variable {P} {hT : 0 < T} {A : Data P T} {B : Budget P hT A}
  (S : ExactLiftedPacket P hT A B)

def pointTimeDerivative (t : Icc (0 : ℝ) T) (x : LiftDomain P) : Vector3 :=
  -pointNonlinearity P A S.velocity t x -
    (A.metric.coefficient t).coefficient x (S.pressure.pointField t x)

/-- Bounded Sobolev evaluation differentiates the actual solved path. -/
theorem pointField_hasDerivAt (x : LiftDomain P) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => S.velocity.pointField (projIcc 0 T hT.le r) x)
      (S.pointTimeDerivative ⟨t,ht.1.le,ht.2.le⟩ x) t := by
  have h := ((pointEvaluation P x).comp (restrictOperator P (by omega : 3 ≤ 6))).hasFDerivAt.comp_hasDerivAt t
    (S.equation 6 le_rfl t ht)
  have hfun : (fun r => (pointEvaluation P x).comp (restrictOperator P (by omega : 3 ≤ 6))
      (extendPath T hT.le (S.velocity.realization 6) r)) =
      fun r => S.velocity.pointField (projIcc 0 T hT.le r) x := by
    funext r
    exact (S.velocity.pointField_eq_high 6 (by omega) _ x).symm
  change HasDerivAt (fun r => (pointEvaluation P x).comp (restrictOperator P (by omega : 3 ≤ 6))
    (extendPath T hT.le (S.velocity.realization 6) r)) _ t at h
  rw [hfun] at h
  simp only [comp_apply,map_sub,map_neg] at h
  rw [pointEvaluation_nonlinearity P A S.velocity 6 le_rfl,
    pointEvaluation_coefficient P (by omega : 3 ≤ 6),
    ← S.pressure.pointField_eq_high 6 (by omega)] at h
  exact h

/-- The canonical fields satisfy the literal normalized pointwise equation. -/
theorem pointwise_equation (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    S.pointTimeDerivative t x +
      (A.linear.coefficient t).coefficient x (S.velocity.pointField t x) +
      fieldFDeriv P (S.velocity.pointField t) x
        (transportDirection A.κ A.direction (S.velocity.pointField t x)) +
      (∑ i : Fin 3, (S.velocity.pointField t x) i •
        ((A.quadratic i).coefficient t).coefficient x (S.velocity.pointField t x)) +
      (A.metric.coefficient t).coefficient x (S.pressure.pointField t x) = 0 := by
  unfold pointTimeDerivative pointNonlinearity
  abel

end ExactLiftedPacket
end EulerAllOrderDriftCorrection
end
end EulerChunkUnit


