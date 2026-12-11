-- Prove2me | Definitions.hex_4d.hex_42.Def_EulerChunk3641_019db
-- name    : EulerChunk3641_019db
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:49:59.807393+00:00
-- url     : https://prove2.me/theorems/4d42a9ea-fff3-535b-a73b-78e74a8b38a6
-- title:
--   EulerChunk3641_019db
-- statement:
--   EulerChunk3641_019db is the next chunk after EulerChunk3641_019da in the Euler chunk development. Its sole first import is Definitions.Def_EulerChunk3641_019da, now published on the server (PUBLISHED run517 1st poll, job 464df33a-92df-4713-a295-f1d0eab044b8, theorem_id faeb5904-9417-5556-84b7-840193a0dcd6, server sha ef86dc06 == posted; server name EulerChunk3641_019da exactly as staged L1). The header is COMPLETE with sole L1 to 019da per staging metadata (111 imports stripped, genuine EXIT0 at stage; 027cb lesson honored — sole-L1 rebuild EXIT0 this run before post, no failed bytes posted). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments; gate517 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019db (7.4s) WALL 9.02s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (wave2/euler-chunk/sandbox; sandbox byte-identical, sha asserted; sandbox-clear 0s, cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/euler/019db-successor/metadata.json (56fdbb43).

import Definitions.hex_fa.hex_eb.Def_EulerChunk3641_019da

section EulerChunkUnit

/-! Pointwise physical graph bounds for the actual packet fields. The
estimates use the constructed Sobolev tower and its canonical representative. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolev EulerCylinderSmoothOrbit EulerPacketProfileRecursion
  EulerCylinderPhysicalTensor EulerGraphPullback EulerSobolevPointEvaluation
  EulerGevrey EulerMetricTransport EulerCylinderSobolevSpace
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

theorem toFieldTower_pointField_raw (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    G.toFieldTower.pointField t (x,(θ : AddCircle P)) = raw (t,(x,θ)) := by
  have he := G.toFieldTower.pointField_unique t (pointField P G.path G.orbit t)
    (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t))
    (pointField_ae P G.path G.orbit t)
  exact (congrFun he (x,(θ : AddCircle P))).trans (G.raw_eq t x θ).symm

theorem raw_graph_eq_pointField (t : Icc (0 : ℝ) T) (k : ℝ) (m : Space) :
    (fun x : Space => raw (t,(x,k*inner ℝ m x))) =
      physicalField P k m (G.toFieldTower.pointField t) := by
  funext x
  exact (G.toFieldTower_pointField_raw t x (k*inner ℝ m x)).symm

include G in
theorem raw_graph_contDiff (t : Icc (0 : ℝ) T) (k : ℝ) (m : Space) :
    ContDiff ℝ ∞ (fun x : Space => raw (t,(x,k*inner ℝ m x))) := by
  rw [G.raw_graph_eq_pointField]
  exact physicalField_contDiff P k m _ (G.toFieldTower.pointField_smooth t)

variable {G} {q d : ℕ} {R A : ℝ}

theorem WordBound.pointField_wordSum_le (hG : G.WordBound q R A d) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (n : ℕ) (x : LiftDomain P) :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (G.toFieldTower.pointField t) x‖) ≤
      sobolevEmbeddingConstant P 3*A*majorant R d n := by
  have h := G.toFieldTower.pointField_wordSum_le_block (n+q) q n hq le_rfl t x
  exact (h.trans (mul_le_mul_of_nonneg_left
    ((G.toFieldTower_blockNorm_le (n+q) q n le_rfl t).trans (hG n))
    (sobolevEmbeddingConstant_nonneg P 3))).trans_eq (by ring)

theorem WordBound.raw_graph_tensor_le (hG : G.WordBound q R A d) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (k : ℝ) (m : Space) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y : Space => raw (t,(y,k*inner ℝ m y))) x‖ ≤
      frequencyFactor k m^n*(sobolevEmbeddingConstant P 3*A*majorant R d n) := by
  rw [G.raw_graph_eq_pointField]
  exact (physicalTensor_norm_le P k m _ (G.toFieldTower.pointField_smooth t) n x).trans
    (mul_le_mul_of_nonneg_left (hG.pointField_wordSum_le hq t n _)
      (pow_nonneg (frequencyFactor_nonneg k m) n))

theorem WordBound.raw_graph_norm_le (hG : G.WordBound q R A 0) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (k : ℝ) (m : Space) (x : Space) :
    ‖raw (t,(x,k*inner ℝ m x))‖ ≤ sobolevEmbeddingConstant P 3*A := by
  simpa [majorant] using hG.raw_graph_tensor_le hq t k m 0 x

theorem WordBound.raw_graph_fderiv_le (hG : G.WordBound q R A 0) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (k : ℝ) (m : Space) (x : Space) :
    ‖fderiv ℝ (fun y : Space => raw (t,(y,k*inner ℝ m y))) x‖ ≤
      frequencyFactor k m*(sobolevEmbeddingConstant P 3*A*R) := by
  simpa [majorant] using hG.raw_graph_tensor_le hq t k m 1 x

/-- Composing the real graph field with a differentiable inverse map
preserves the amplitude and contributes its actual derivative norm. -/
theorem WordBound.raw_physical_fderiv_le (hG : G.WordBound q R A 0) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (k : ℝ) (m : Space) (Y : Space → Space)
    (x : Space) (hY : DifferentiableAt ℝ Y x) :
    ‖fderiv ℝ (fun y : Space => raw (t,(Y y,k*inner ℝ m (Y y)))) x‖ ≤
      (frequencyFactor k m*(sobolevEmbeddingConstant P 3*A*R))*‖fderiv ℝ Y x‖ := by
  have hg := (G.raw_graph_contDiff t k m).differentiable (by simp) (Y x)
  change ‖fderiv ℝ ((fun y : Space => raw (t,(y,k*inner ℝ m y))) ∘ Y) x‖ ≤ _
  rw [fderiv_comp x hg hY]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hG.raw_graph_fderiv_le hq t k m (Y x)) (norm_nonneg _))

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Full space-angle derivative tensors are bounded by the actual packet
word budgets. This includes the scalar pressure via its norm-one embedding. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolev EulerCylinderSmoothOrbit EulerPacketProfileRecursion
  EulerCylinderPhysicalTensor EulerSobolevPointEvaluation EulerGevrey
  EulerMetricTransport EulerCylinderSobolevSpace EulerCylinderCoordinates
  EulerCylinderScalarPrimitive
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

theorem raw_eq_euclidean (t : Icc (0 : ℝ) T) :
    (fun z : LiftTangent => raw (t,z)) =
      euclideanLift P (G.toFieldTower.pointField t) 0 ∘
        coordinateEquiv.symm.toContinuousLinearMap := by
  funext z
  have hz : coordinateEquiv (coordinateEquiv.symm.toContinuousLinearMap z) = z :=
    coordinateEquiv.apply_symm_apply z
  simp only [Function.comp_apply,euclideanLift,localFieldLift,
    Prod.fst_zero,Prod.snd_zero,zero_add,hz]
  exact (G.toFieldTower_pointField_raw t z.1 z.2).symm

variable {G} {q d : ℕ} {R A : ℝ}

theorem WordBound.raw_tensor_le (hG : G.WordBound q R A d) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (n : ℕ) (z : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun y : LiftTangent => raw (t,y)) z‖ ≤
      ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
        (sobolevEmbeddingConstant P 3*A*majorant R d n) := by
  have hf := G.toFieldTower.pointField_smooth t
  have ht := euclideanLift_tensor_norm_le P n (G.toFieldTower.pointField t) hf 0
    (coordinateEquiv.symm z)
  have he (w : Fin n → Fin 4) :
      euclideanLift P (iteratedFieldDerivative P w (G.toFieldTower.pointField t)) 0
        (coordinateEquiv.symm z) =
      iteratedFieldDerivative P w (G.toFieldTower.pointField t) (z.1,(z.2 : AddCircle P)) := by
    simp only [euclideanLift,Function.comp_apply,localFieldLift,ContinuousLinearEquiv.apply_symm_apply,
      Prod.fst_zero,Prod.snd_zero,zero_add]
  simp_rw [he] at ht
  rw [G.raw_eq_euclidean t,
    coordinateEquiv.symm.toContinuousLinearMap.iteratedFDeriv_comp_right
      (euclideanLift_smooth P _ hf 0) z (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))]
  have hc := (iteratedFDeriv ℝ n (euclideanLift P (G.toFieldTower.pointField t) 0)
    (coordinateEquiv.symm z)).norm_compContinuousLinearMap_le
      (fun _ : Fin n => coordinateEquiv.symm.toContinuousLinearMap)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_right
    (ht.trans (hG.pointField_wordSum_le hq t n _)) (pow_nonneg (norm_nonneg _) n)).trans_eq
      (mul_comm _ _))

theorem WordBound.raw_fderiv_le (hG : G.WordBound q R A d) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (z : LiftTangent) :
    ‖fderiv ℝ (fun y : LiftTangent => raw (t,y)) z‖ ≤
      ‖coordinateEquiv.symm.toContinuousLinearMap‖ *
        (sobolevEmbeddingConstant P 3*A*majorant R d 1) := by
  simpa only [norm_iteratedFDeriv_one,pow_one] using hG.raw_tensor_le hq t 1 z

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual finite packet fields supply bounded smooth cover
coefficients. Their fixed-Hq word bounds give uniform tensor-jet bounds,
with a single fixed coordinate radius conversion. -/

noncomputable section


namespace EulerPacketCylinderField.Field

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerCylinderSmoothTimeField EulerCylinderCoordinates EulerCylinderSobolevSpace
  EulerPacketProfileRecursion EulerGevrey
open scoped ContDiff BoundedContinuousFunction

variable {P T : ℝ} [Fact (0 < P)] {raw raw_t : VectorField}

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance

def toSmoothTimeField (G : Field P T raw) : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent Space :=
  ofPath P G.path G.orbit

theorem toSmoothTimeField_apply (G : Field P T raw) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    G.toSmoothTimeField.field t x = raw (t,x) := (G.raw_eq t x.1 x.2).symm

theorem toSmoothTimeField_timeDerivative (G : Field P T raw) (H : Field P T raw_t)
    (hT : 0 ≤ T) (hd : TimeDerivative hT G H) :
    SmoothTimeField.TimeDerivative T hT G.toSmoothTimeField H.toSmoothTimeField := by
  intro t x
  exact pointField_hasDerivWithinAt P T hT G.path H.path G.orbit H.orbit hd t (coveringMap P x)

theorem toSmoothTimeField_map_jet (G : Field P T raw) (L : Space →L[ℝ] Space) (n : ℕ) :
    (G.map L).toSmoothTimeField.jet n = (G.toSmoothTimeField.map L).jet n := by
  apply SmoothTimeField.jet_eq_of_field_eq
  intro t x
  rw [(G.map L).toSmoothTimeField_apply, SmoothTimeField.map_apply, G.toSmoothTimeField_apply]

theorem WordBound.toSmoothTimeField_jet_bound {G : Field P T raw} {q : ℕ} {R A : ℝ}
    (hG : G.WordBound q R A 0) (hq : 3 ≤ q) (hR : 0 ≤ R) (hA : 0 ≤ A) (n : ℕ) :
    ‖G.toSmoothTimeField.jet n‖ ≤ (sobolevEmbeddingConstant P 3*A) *
      (‖coordinateEquiv.symm.toContinuousLinearMap‖*R)^n * (n.factorial : ℝ)^2 := by
  have hS := sobolevEmbeddingConstant_nonneg P 3
  apply ofPath_jet_norm_le P G.path G.orbit n _ (by positivity)
  intro t x
  have he : (fun y => pointField P G.path G.orbit t (coveringMap P y)) =
      fun y => raw (t,y) := funext (fun y => (G.raw_eq t y.1 y.2).symm)
  rw [he]
  apply (hG.raw_tensor_le hq t n x).trans_eq
  simp only [majorant, Nat.add_zero, mul_pow]
  ring

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact coordinate words and tensor norm bounds for the real periodic
cover of a smooth cylinder field. -/

noncomputable section


namespace EulerCylinderSmoothOrbit

open EulerLiftedGradientSpace EulerMetricTransport EulerCylinderCoordinates
  EulerCylinderSobolev EulerSobolevDerivativeNorm
open scoped ContDiff

variable (P : ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem coverField_eq_euclidean (f : LiftDomain P → V) :
    (fun x : LiftTangent => f (coveringMap P x)) =
      euclideanLift P f 0 ∘ coordinateEquiv.symm.toContinuousLinearMap := by
  funext x
  simp only [Function.comp_apply, euclideanLift, localFieldLift,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    Prod.fst_zero, Prod.snd_zero, zero_add]
  rfl

theorem coverField_word {n : ℕ} (w : Fin n → Fin 4) (f : LiftDomain P → V)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (x : LiftTangent) :
    iteratedFieldDerivative P w f (coveringMap P x) =
      iteratedFDeriv ℝ n (fun y => f (coveringMap P y)) x
        (fun i => standardDirection (w i)) := by
  have he := euclideanLift_iteratedFieldDerivative P w f hf 0 (coordinateEquiv.symm x)
  have hs := coverField_contDiff P f hf
  have hd := coordinateEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right
    hs (coordinateEquiv.symm x) (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hfun : ((fun z : LiftTangent => f (z.1, (z.2 : AddCircle P))) ∘
      coordinateEquiv.toContinuousLinearMap) = euclideanLift P f 0 := by
    rw [coverField_eq_local]
    rfl
  rw [hfun] at hd
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hd
  rw [hd] at he
  simpa only [euclideanLift, Function.comp_apply, localFieldLift,
    ContinuousLinearEquiv.apply_symm_apply, Prod.fst_zero, Prod.snd_zero, zero_add,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, standardDirection, coveringMap] using he

theorem coverField_tensor_norm_le (n : ℕ) (f : LiftDomain P → V)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (x : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun y => f (coveringMap P y)) x‖ ≤
      ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
        ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f (coveringMap P x)‖ := by
  have ht := euclideanLift_tensor_norm_le P n f hf 0 (coordinateEquiv.symm x)
  have he (w : Fin n → Fin 4) :
      euclideanLift P (iteratedFieldDerivative P w f) 0 (coordinateEquiv.symm x) =
        iteratedFieldDerivative P w f (coveringMap P x) := by
    simp only [euclideanLift, Function.comp_apply, localFieldLift,
      ContinuousLinearEquiv.apply_symm_apply, Prod.fst_zero, Prod.snd_zero, zero_add]
    rfl
  simp_rw [he] at ht
  rw [coverField_eq_euclidean,
    coordinateEquiv.symm.toContinuousLinearMap.iteratedFDeriv_comp_right
      (euclideanLift_smooth P f hf 0) x ENat.LEInfty.out]
  have hc := (iteratedFDeriv ℝ n (euclideanLift P f 0) (coordinateEquiv.symm x)).norm_compContinuousLinearMap_le
    (fun _ : Fin n => coordinateEquiv.symm.toContinuousLinearMap)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_right ht (pow_nonneg (norm_nonneg _) n)).trans_eq
    (mul_comm _ _))

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Continuous bounded coordinate fields reconstruct the actual tensor
field. This is a qualitative finite-dimensional construction; subsequent
norm estimates can use the actual tensor equality without a coordinate
reassembly constant. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

namespace EulerBoundedTensorCoordinates

variable {K X E V ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace X] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (X →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (X →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

def coordinates (b : Module.Basis ι ℝ E) (n : ℕ) :
    (E [×n]→L[ℝ] V) →L[ℝ] ((Fin n → ι) → V) :=
  ContinuousLinearMap.pi (fun w =>
    (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] V)).flipMultilinear (fun i => b (w i)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Fintype ι] in
theorem coordinates_injective (b : Module.Basis ι ℝ E) (n : ℕ) :
    Function.Injective (coordinates (V := V) b n) := by
  intro A B h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin n => b)
  intro w
  exact congrFun h w

def reassembly (b : Module.Basis ι ℝ E) (n : ℕ) :
    ((Fin n → ι) → V) →L[ℝ] (E [×n]→L[ℝ] V) :=
  ((coordinates (V := V) b n).toLinearMap.leftInverse).toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
theorem reassembly_coordinates (b : Module.Basis ι ℝ E) (n : ℕ) (A : E [×n]→L[ℝ] V) :
    reassembly b n (coordinates b n A) = A :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (coordinates_injective b n)) A

def tupleBounded {j : Type*} [Fintype j] :
    (j → (X →ᵇ V)) →L[ℝ] (X →ᵇ (j → V)) := by
  classical
  exact ∑ i : j,
    ((ContinuousLinearMap.single ℝ (fun _ : j => V) i).compLeftContinuousBounded X).comp
      (ContinuousLinearMap.proj i)

omit [FiniteDimensional ℝ V] in
theorem tupleBounded_apply {j : Type*} [Fintype j]
    (u : j → (X →ᵇ V)) (x : X) (i : j) :
    tupleBounded u x i = u i x := by
  classical
  simp [tupleBounded]

def coordinatePath (b : Module.Basis ι ℝ E) (n : ℕ)
    (u : (Fin n → ι) → C(K, X →ᵇ V)) : C(K, X →ᵇ (E [×n]→L[ℝ] V)) where
  toFun t := (reassembly (V := V) b n).compLeftContinuousBounded X
    (tupleBounded (fun w => u w t))
  continuous_toFun :=
    ((reassembly (V := V) b n).compLeftContinuousBounded X).continuous.comp
      ((tupleBounded (X := X) (V := V)).continuous.comp
        (continuous_pi (fun w => (u w).continuous)))

omit [CompactSpace K] [FiniteDimensional ℝ E] in
theorem coordinatePath_eq (b : Module.Basis ι ℝ E) (n : ℕ)
    (u : (Fin n → ι) → C(K, X →ᵇ V)) (t : K) (x : X)
    (A : E [×n]→L[ℝ] V) (hu : ∀ w, u w t x = A (fun i => b (w i))) :
    coordinatePath b n u t x = A := by
  change reassembly b n (tupleBounded _ x) = A
  have he : tupleBounded (fun w => u w t) x = coordinates b n A := by
    funext w
    rw [tupleBounded_apply]
    exact hu w
  rw [he, reassembly_coordinates]

end EulerBoundedTensorCoordinates

universe u

namespace SmoothTimeField

open EulerBoundedTensorCoordinates

variable {K E V ι : Type u} [TopologicalSpace K] [CompactSpace K] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def ofCoordinateJets (b : Module.Basis ι ℝ E) (f : C(K, E →ᵇ V))
    (hf : ∀ t, ContDiff ℝ ∞ (f t : E → V))
    (u : (n : ℕ) → (Fin n → ι) → C(K, E →ᵇ V))
    (hu : ∀ n w t x, u n w t x = iteratedFDeriv ℝ n (f t : E → V) x (fun i => b (w i))) :
    SmoothTimeField K E V where
  field := f
  smooth := hf
  jet n := coordinatePath b n (u n)
  jet_eq n t x := coordinatePath_eq b n (u n) t x _ (fun w => hu n w t x)

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! An actual coherent Sobolev tower gives a smooth bounded coefficient
on the real cylinder cover, including all spatial jets in the continuous
uniform time norm. The construction uses its genuine derivative words;
no translation-orbit hypothesis is added. -/

noncomputable section


namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory ContinuousLinearMap EulerLiftedGradientSpace EulerSmoothLimit
  EulerMetricTransport EulerCylinderCoordinates EulerCylinderSobolev EulerCylinderSobolevSpace
  EulerCylinderBoundedCover EulerCylinderSmoothOrbit EulerSobolevWordLevel
  EulerSobolevGevreyOperators EulerVolterraConvolution
open scoped ContDiff BoundedContinuousFunction

def coverBasis : Module.Basis (Fin 4) ℝ LiftTangent :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map coordinateLinearEquiv

@[simp] theorem coverBasis_apply (i : Fin 4) : coverBasis i = standardDirection i := by
  simp only [coverBasis, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, standardDirection]
  rfl

variable {P T : ℝ} [Fact (0 < P)] (A : EulerAllOrderCorrectionData.FieldTower P T)

private local instance (q : ℕ) : NormedAddCommGroup (SobolevSpace P q) := inferInstance
private local instance (q : ℕ) : NormedSpace ℝ (SobolevSpace P q) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance

def boundedCover : C(Icc (0 : ℝ) T, LiftTangent →ᵇ Space) :=
  coverPathMap P (A.realization 3)

@[simp] theorem boundedCover_apply (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    A.boundedCover t x = A.pointField t (coveringMap P x) := rfl

def boundedWord (n : ℕ) (w : Fin n → Fin 4) : C(Icc (0 : ℝ) T, LiftTangent →ᵇ Space) :=
  coverPathMap P ((wordAtLevel P 3 n w (le_refl (n+3))).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    (A.realization (n+3)))

theorem boundedWord_apply (n : ℕ) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    A.boundedWord n w t x = iteratedFieldDerivative P w (A.pointField t) (coveringMap P x) := by
  change EulerSobolevPointEvaluation.pointEvaluation P (coveringMap P x)
    (wordAtLevel P 3 n w (le_refl (n+3)) (A.realization (n+3) t)) = _
  simpa only [restrictOperator_self] using
    (A.pointField_wordAtLevel (n+3) 3 n (le_refl 3) (le_refl (n+3)) w t (coveringMap P x)).symm

theorem boundedWord_tensor (n : ℕ) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    A.boundedWord n w t x = iteratedFDeriv ℝ n (A.boundedCover t : LiftTangent → Space) x
      (fun i => coverBasis (w i)) := by
  rw [A.boundedWord_apply, coverField_word P w (A.pointField t) (A.pointField_smooth t)]
  simp only [coverBasis_apply]
  rfl

def toSmoothTimeField : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent Space :=
  SmoothTimeField.ofCoordinateJets coverBasis A.boundedCover
    (fun t => coverField_contDiff P (A.pointField t) (A.pointField_smooth t))
    A.boundedWord A.boundedWord_tensor

@[simp] theorem toSmoothTimeField_apply (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    A.toSmoothTimeField.field t x = A.pointField t (coveringMap P x) := rfl

theorem toSmoothTimeField_timeDerivative (B : EulerAllOrderCorrectionData.FieldTower P T)
    (hT : 0 ≤ T)
    (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT (A.realization 3))
      (B.realization 3 t) (Icc (0 : ℝ) T) t) :
    SmoothTimeField.TimeDerivative T hT A.toSmoothTimeField B.toSmoothTimeField := by
  intro t x
  exact A.pointField_hasDerivWithinAt B hT t (hd t) (coveringMap P x)

theorem toSmoothTimeField_timeDerivative_of_interior
    (B : EulerAllOrderCorrectionData.FieldTower P T) (hT : 0 ≤ T)
    (q : ℕ) (hq : 3 ≤ q)
    (hd : ∀ (t : ℝ) (ht : t ∈ Ioo 0 T), HasDerivAt (extendPath T hT (A.realization q))
      (B.realization q ⟨t, ht.1.le, ht.2.le⟩) t) :
    SmoothTimeField.TimeDerivative T hT A.toSmoothTimeField B.toSmoothTimeField := by
  intro t x
  let L : SobolevSpace P q →L[ℝ] Space :=
    (EulerSobolevPointEvaluation.pointEvaluation P (coveringMap P x)).comp (restrictOperator P hq)
  let u : C(Icc (0 : ℝ) T, Space) := L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (A.realization q)
  let v : C(Icc (0 : ℝ) T, Space) := L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (B.realization q)
  have hu (s : Icc (0 : ℝ) T) : u s = A.pointField s (coveringMap P x) :=
    congrArg (EulerSobolevPointEvaluation.pointEvaluation P (coveringMap P x))
      (A.restrict_realization hq s)
  have hv (s : Icc (0 : ℝ) T) : v s = B.pointField s (coveringMap P x) :=
    congrArg (EulerSobolevPointEvaluation.pointEvaluation P (coveringMap P x))
      (B.restrict_realization hq s)
  have hi : ∀ r ∈ Ioo 0 T, HasDerivAt
      (fun s => (ContinuousLinearMap.id ℝ Space) (extendPath T hT u s))
      ((ContinuousLinearMap.id ℝ Space) (extendPath T hT v r)) r := by
    intro r hr
    have h := L.hasFDerivAt.comp_hasDerivAt r (hd r hr)
    change HasDerivAt (fun s => L (A.realization q (projIcc 0 T hT s)))
      (L (B.realization q ⟨r,hr.1.le,hr.2.le⟩)) r at h
    change HasDerivAt (fun s => L (A.realization q (projIcc 0 T hT s)))
      (L (B.realization q (projIcc 0 T hT r))) r
    simpa only [projIcc_of_mem hT ⟨hr.1.le,hr.2.le⟩] using h
  have ht := EulerInjectivePathDerivative.hasDerivWithinAt_of_injective_map
    (ContinuousLinearMap.id ℝ Space) (fun _ _ h => h) T hT u v hi t
  have he : extendPath T hT u =
      fun r => A.pointField (projIcc 0 T hT r) (coveringMap P x) := by
    funext r
    exact hu (projIcc 0 T hT r)
  rw [he, hv] at ht
  change HasDerivWithinAt (fun r => A.pointField (projIcc 0 T hT r) (coveringMap P x))
    (B.pointField t (coveringMap P x)) (Icc (0 : ℝ) T) t
  exact ht

theorem toSmoothTimeField_jet_norm_le (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ (t : Icc (0 : ℝ) T) (x : LiftTangent),
      ‖iteratedFDeriv ℝ n (fun y => A.pointField t (coveringMap P y)) x‖ ≤ C) :
    ‖A.toSmoothTimeField.jet n‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hC).2
  intro t
  apply (BoundedContinuousFunction.norm_le hC).2
  intro x
  rw [A.toSmoothTimeField.jet_eq]
  exact hb t x

theorem toSmoothTimeField_jet_weighted (n : ℕ) (ρ C : ℝ) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hb : ∀ t : Icc (0 : ℝ) T,
      weightedNorm P 6 n ρ (A.realization (n+6) t) ≤ C) :
    ‖A.toSmoothTimeField.jet n‖ ≤
      (sobolevEmbeddingConstant P 3*C) *
        (‖coordinateEquiv.symm.toContinuousLinearMap‖*ρ⁻¹)^n * (n.factorial : ℝ)^2 := by
  have hS := sobolevEmbeddingConstant_nonneg P 3
  apply A.toSmoothTimeField_jet_norm_le n _ (by positivity)
  intro t x
  have hs := A.pointField_wordSum_gevrey (n+6) 6 n n (by norm_num) (le_refl (n+6))
    (le_refl n) ρ C hρ t (hb t) (coveringMap P x)
  have hc := coverField_tensor_norm_le P n (A.pointField t) (A.pointField_smooth t) x
  apply hc.trans
  calc
    _ ≤ ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
        ((sobolevEmbeddingConstant P 3*C)*(ρ⁻¹)^n*(n.factorial : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg (norm_nonneg _) n)
    _ = _ := by rw [mul_pow]; ring

end EulerAllOrderCorrectionData.FieldTower
end
end EulerChunkUnit


