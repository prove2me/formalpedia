-- Prove2me | Definitions.hex_a6.hex_d1.Def_EulerChunk3641_009e
-- name    : EulerChunk3641_009e
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T09:32:25.484779+00:00
-- url     : https://prove2.me/theorems/a6d1fabd-966e-5cf1-b5fe-c20618a449ba
-- title:
--   Euler blowup chunk 009e (#3641)
-- statement:
--   Chunk 009e of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
import Definitions.hex_76.hex_03.Def_EulerChunk3641_008g
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

import Definitions.hex_c3.hex_f4.Def_EulerChunk3641_009
import Definitions.hex_b3.hex_ba.Def_EulerChunk3641_009c
import Definitions.hex_19.hex_bc.Def_EulerChunk3641_009d2
import Definitions.hex_2a.hex_af.Def_EulerChunk3641_009dx
import Definitions.hex_61.hex_6f.Def_EulerChunk3641_009b
section EulerChunkUnit

/-!
# Source geometry for the bounded frame and normal

The literal fields Q=F R⊥ and m=F⁻ᵀm₀ satisfy the tangency, range, strain,
and quantitative normal lower bounds used by the actual transverse solver.
Only the original deformation and its genuine pointwise inverse are inputs.
-/

noncomputable section

namespace EulerTransverseBoundedFrame

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerTransverseFrameCoordinates
open scoped BoundedContinuousFunction ContDiff

variable (m₀ : Space)

/-- The fixed linear operation sending F⁻¹ to F⁻ᵀm₀. -/
def normalMap : (Space →L[ℝ] Space) →L[ℝ] Space :=
  (ContinuousLinearMap.apply ℝ Space m₀).comp
    (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap :
      (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space))

@[simp] theorem normalMap_apply (A : Space →L[ℝ] Space) : normalMap m₀ A = A.adjoint m₀ := rfl

theorem normalMap_norm (hm₀ : ‖m₀‖ = 1) : ‖normalMap m₀‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖A.adjoint m₀‖ ≤ 1*‖A‖
  have h := A.adjoint.le_opNorm m₀
  simpa only [hm₀,mul_one,one_mul,ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.norm_map] using h

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The normal has the genuine spatial jets inherited from the inverse deformation. -/
def normalCoefficient (FInv : SmoothCoefficientPath K (Space →L[ℝ] Space)) :
    SmoothCoefficientPath K Space := SmoothCoefficientPath.map (normalMap m₀) FInv

@[simp] theorem normalCoefficient_apply (FInv : SmoothCoefficientPath K (Space →L[ℝ] Space))
    (t : K) (x : Space) : (normalCoefficient m₀ FInv).field t x = (FInv.field t x).adjoint m₀ := rfl

theorem normalCoefficient_derivative_bound (FInv : SmoothCoefficientPath K (Space →L[ℝ] Space))
    (hm₀ : ‖m₀‖ = 1) (n : ℕ) (C : ℝ)
    (hF : ∀ t x, ‖iteratedFDeriv ℝ n (FInv.field t : Space → Space →L[ℝ] Space) x‖ ≤ C)
    (t : K) (x : Space) :
    ‖iteratedFDeriv ℝ n ((normalCoefficient m₀ FInv).field t : Space → Space) x‖ ≤ C :=
  SmoothCoefficientPath.map_derivative_bound (normalMap m₀) (normalMap_norm m₀ hm₀) FInv n C hF t x

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (R : U ≃ₗᵢ[ℝ] referencePlane m₀)
  (F FInv : SmoothCoefficientPath K (Space →L[ℝ] Space))

theorem coefficient_tangent
    (hInv : ∀ t x v, FInv.field t x (F.field t x v) = v) (t : K) (x : Space) (v : U) :
    ⟪(normalCoefficient m₀ FInv).field t x,(coefficient m₀ R F).field t x v⟫_ℝ = 0 := by
  rw [normalCoefficient_apply,coefficient_apply,adjoint_inner_left,hInv]
  have h := (R v).property
  rwa [Submodule.mem_orthogonal_singleton_iff_inner_right] at h

theorem coefficient_range
    (hInv : ∀ t x v, F.field t x (FInv.field t x v) = v)
    (t : K) (x η : Space) (hη : ⟪(normalCoefficient m₀ FInv).field t x,η⟫_ℝ = 0) :
    ∃ v, (coefficient m₀ R F).field t x v = η := by
  have hmem : FInv.field t x η ∈ referencePlane m₀ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simpa only [normalCoefficient_apply,adjoint_inner_left] using hη
  let z : referencePlane m₀ := ⟨FInv.field t x η,hmem⟩
  refine ⟨R.symm z,?_⟩
  rw [coefficient_apply,R.apply_symm_apply]
  exact hInv t x η

theorem coefficient_strain (F₁ M : SmoothCoefficientPath K (Space →L[ℝ] Space))
    (hFlow : ∀ t x v, F₁.field t x v = M.field t x (F.field t x v)) (t : K) (x : Space) :
    (coefficient m₀ R F₁).field t x = (M.field t x).comp ((coefficient m₀ R F).field t x) := by
  apply ContinuousLinearMap.ext
  intro v
  exact hFlow t x (R v : Space)

/-- The source inverse identity also prevents degeneration of the normal. -/
theorem normalCoefficient_lower (hm₀ : ‖m₀‖ = 1)
    (hInv : ∀ t x v, FInv.field t x (F.field t x v) = v)
    (B : ℝ) (hB : 0 < B) (hFnorm : ∀ t x, ‖F.field t x‖ ≤ B) (t : K) (x : Space) :
    (B⁻¹)^2 ≤ ‖(normalCoefficient m₀ FInv).field t x‖^2 := by
  have he : (F.field t x).adjoint ((normalCoefficient m₀ FInv).field t x) = m₀ := by
    apply ext_inner_right ℝ
    intro v
    rw [adjoint_inner_left,normalCoefficient_apply,adjoint_inner_left,hInv]
  have hnorm : ‖(F.field t x).adjoint‖ = ‖F.field t x‖ :=
    ContinuousLinearMap.adjoint.norm_map (F.field t x)
  have hn : 1 ≤ B*‖(normalCoefficient m₀ FInv).field t x‖ := by
    calc
      1 = ‖(F.field t x).adjoint ((normalCoefficient m₀ FInv).field t x)‖ := by rw [he,hm₀]
      _ ≤ ‖(F.field t x).adjoint‖*‖(normalCoefficient m₀ FInv).field t x‖ :=
        (F.field t x).adjoint.le_opNorm _
      _ ≤ B*‖(normalCoefficient m₀ FInv).field t x‖ := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right (hFnorm t x) (norm_nonneg _)
  have hd : B⁻¹ ≤ ‖(normalCoefficient m₀ FInv).field t x‖ := by
    rw [← one_div]
    exact (div_le_iff₀ hB).2 (by simpa only [mul_comm] using hn)
  exact (sq_le_sq₀ (inv_nonneg.mpr hB.le) (norm_nonneg _)).2 hd

end EulerTransverseBoundedFrame
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Source deformation data for the concrete transverse packet provider

Only the prescribed deformation, its inverse, and their actual time identity
are inputs. The transverse frame, normal, both coercivity constants, and all
geometry needed by the forward solve are derived below.
-/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerTransverseFrameCoordinates EulerTransverseBoundedFrame EulerVolterraConvolution
open scoped BoundedContinuousFunction ContDiff

structure Data (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  T : ℝ
  T_pos : 0 < T
  support : Set Space
  support_compact : IsCompact support
  m₀ : Space
  m₀_unit : ‖m₀‖ = 1
  R : U ≃ₗᵢ[ℝ] referencePlane m₀
  F : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)
  F₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)
  FInv : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)
  M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)
  inverse_left : ∀ t x v, FInv.field t x (F.field t x v) = v
  inverse_right : ∀ t x v, F.field t x (FInv.field t x v) = v
  frame_time : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
    HasDerivWithinAt (fun s => extendPath T T_pos.le F.field s x)
      (extendPath T T_pos.le F₁.field t x) (Icc (0 : ℝ) T) t
  strain_equation : ∀ t x v, F₁.field t x v = M.field t x (F.field t x v)

namespace Data

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

theorem support_measurable : MeasurableSet D.support :=
  D.support_compact.isClosed.measurableSet

abbrev frame := coefficient D.m₀ D.R D.F
abbrev frameDerivative := coefficient D.m₀ D.R D.F₁
abbrev normal := normalCoefficient D.m₀ D.FInv

def inverseBound : ℝ := 1+‖D.FInv.field‖
def frameBound : ℝ := 1+‖D.F.field‖
def frameLower : ℝ := D.inverseBound⁻¹^2
def normalLower : ℝ := D.frameBound⁻¹^2

theorem inverseBound_pos : 0 < D.inverseBound := by
  unfold inverseBound
  positivity

theorem frameBound_pos : 0 < D.frameBound := by
  unfold frameBound
  positivity

theorem frameLower_pos : 0 < D.frameLower :=
  pow_pos (inv_pos.mpr D.inverseBound_pos) 2

theorem normalLower_pos : 0 < D.normalLower :=
  pow_pos (inv_pos.mpr D.frameBound_pos) 2

theorem inverse_norm (t : Icc (0 : ℝ) D.T) (x : Space) :
    ‖D.FInv.field t x‖ ≤ D.inverseBound := by
  exact ((D.FInv.field t).norm_coe_le_norm x).trans
    ((D.FInv.field.norm_coe_le_norm t).trans (by unfold inverseBound; linarith))

theorem frame_norm (t : Icc (0 : ℝ) D.T) (x : Space) :
    ‖D.F.field t x‖ ≤ D.frameBound := by
  exact ((D.F.field t).norm_coe_le_norm x).trans
    ((D.F.field.norm_coe_le_norm t).trans (by unfold frameBound; linarith))

/-- Uniform coercivity follows from the actual inverse deformation. -/
theorem frame_lower (t : Icc (0 : ℝ) D.T) (x : Space) (v : U) :
    D.frameLower*‖v‖^2 ≤ ‖D.frame.field t x v‖^2 :=
  coefficient_lower D.m₀ D.R D.F (fun t x => D.FInv.field t x)
    D.inverseBound D.inverseBound_pos D.inverse_left D.inverse_norm t x v

/-- The scalar pressure inverse is nondegenerate by the same source identity. -/
theorem normal_lower (t : Icc (0 : ℝ) D.T) (x : Space) :
    D.normalLower ≤ ‖D.normal.field t x‖^2 :=
  normalCoefficient_lower D.m₀ D.F D.FInv D.m₀_unit D.inverse_left
    D.frameBound D.frameBound_pos D.frame_norm t x

theorem frame_tangent (t : Icc (0 : ℝ) D.T) (x : Space) (v : U) :
    ⟪D.normal.field t x,D.frame.field t x v⟫_ℝ = 0 :=
  coefficient_tangent D.m₀ D.R D.F D.FInv D.inverse_left t x v

theorem frame_range (t : Icc (0 : ℝ) D.T) (x η : Space)
    (hη : ⟪D.normal.field t x,η⟫_ℝ = 0) : ∃ v, D.frame.field t x v = η :=
  coefficient_range D.m₀ D.R D.F D.FInv D.inverse_right t x η hη

theorem frame_strain (t : Icc (0 : ℝ) D.T) (x : Space) :
    D.frameDerivative.field t x = (D.M.field t x).comp (D.frame.field t x) :=
  coefficient_strain D.m₀ D.R D.F D.F₁ D.M D.strain_equation t x

theorem frame_derivative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) (x : Space) :
    HasDerivWithinAt (fun s => extendPath D.T D.T_pos.le D.frame.field s x)
      (extendPath D.T D.T_pos.le D.frameDerivative.field t x) (Icc (0 : ℝ) D.T) t :=
  coefficient_hasDerivWithinAt D.m₀ D.R D.T D.T_pos.le D.F D.F₁ D.frame_time t ht x

end Data

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual angular averaging on the cylinder, including its supported spaces. -/

noncomputable section

namespace EulerCylinderAngleAverage

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerLpSupportedSubspace EulerMeanCoefficients
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

section Average

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def angleCurve (u : CylinderL2 P V) (s : ℝ) : CylinderL2 P V :=
  translate P (0,s) u

omit [CompleteSpace V] in
theorem angleCurve_continuous (u : CylinderL2 P V) : Continuous (angleCurve P u) :=
  (translate_continuous P u).comp (continuous_const.prodMk continuous_id)

def averageIntegral (u : CylinderL2 P V) : CylinderL2 P V :=
  P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s)

omit [CompleteSpace V] in
theorem averageIntegral_add (u v : CylinderL2 P V) :
    averageIntegral P (u+v) = averageIntegral P u+averageIntegral P v := by
  have he : angleCurve P (u+v) = angleCurve P u+angleCurve P v := by
    funext s
    exact map_add (translate P (0,s)) u v
  rw [averageIntegral, he]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add
    ((angleCurve_continuous P u).intervalIntegrable 0 P)
    ((angleCurve_continuous P v).intervalIntegrable 0 P), smul_add]
  rfl

omit [CompleteSpace V] in
theorem averageIntegral_smul (r : ℝ) (u : CylinderL2 P V) :
    averageIntegral P (r • u) = r • averageIntegral P u := by
  have he : angleCurve P (r • u) = r • angleCurve P u := by
    funext s
    exact map_smul (translate P (0,s)) r u
  rw [averageIntegral, he]
  simp only [Pi.smul_apply]
  rw [intervalIntegral.integral_smul, smul_comm P⁻¹ r]
  rfl

omit [CompleteSpace V] in
theorem averageIntegral_norm (u : CylinderL2 P V) : ‖averageIntegral P u‖ ≤ ‖u‖ := by
  have hP : 0 < P := Fact.out
  have hb : ‖∫ s in (0 : ℝ)..P, angleCurve P u s‖ ≤ ‖u‖*P := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := P) (f := angleCurve P u) (C := ‖u‖) (fun s _ => by
        exact le_of_eq ((translate P (0,s)).norm_map u))
    simpa only [sub_zero, abs_of_pos hP] using h
  change ‖P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP)]
  calc
    _ ≤ P⁻¹*(‖u‖*P) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hP.le)
    _ = ‖u‖ := by field_simp

def averageLinear : CylinderL2 P V →ₗ[ℝ] CylinderL2 P V where
  toFun := averageIntegral P
  map_add' := averageIntegral_add P
  map_smul' := averageIntegral_smul P

/-- The Bochner average of genuine angular translations. -/
def average : CylinderL2 P V →L[ℝ] CylinderL2 P V :=
  (averageLinear P).mkContinuous 1 (fun u => by
    change ‖averageIntegral P u‖ ≤ (1 : ℝ)*‖u‖
    simpa only [one_mul] using averageIntegral_norm P u)

omit [CompleteSpace V] in
@[simp] theorem average_apply (u : CylinderL2 P V) :
    average P u = averageIntegral P u := rfl

omit [CompleteSpace V] in
theorem average_norm : ‖average (V := V) P‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one (fun u => by
    change ‖averageIntegral P u‖ ≤ (1 : ℝ)*‖u‖
    simpa only [one_mul] using averageIntegral_norm P u)

theorem average_translation (a : LiftTangent) (u : CylinderL2 P V) :
    average P (translate P a u) = translate P a (average P u) := by
  change P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P (translate P a u) s) =
    translate P a (P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s))
  rw [map_smul]
  change P⁻¹ • _ = P⁻¹ • (translate P a).toContinuousLinearMap _
  rw [← (translate P a).toContinuousLinearMap.intervalIntegral_comp_comm
    ((angleCurve_continuous P u).intervalIntegrable 0 P)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change translate P (0,s) (translate P a u) = translate P a (translate P (0,s) u)
  rw [translate_add, translate_add, add_comm (0,s) a]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def pathAverage : C(K,CylinderL2 P V) →L[ℝ] C(K,CylinderL2 P V) :=
  (average P).compLeftContinuous ℝ K

omit [CompactSpace K] [CompleteSpace V] in
@[simp] theorem pathAverage_apply (u : C(K,CylinderL2 P V)) (t : K) :
    pathAverage P u t = average P (u t) := rfl

omit [CompleteSpace V] in
theorem pathAverage_norm : ‖pathAverage (K := K) (V := V) P‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  intro t
  exact (averageIntegral_norm P (u t)).trans (u.norm_coe_le_norm t)

omit [CompactSpace K] in
theorem pathAverage_translation (a : LiftTangent) (u : C(K,CylinderL2 P V)) :
    pathAverage P (pathTranslate P a u) = pathTranslate P a (pathAverage P u) := by
  apply ContinuousMap.ext
  intro t
  exact average_translation P a (u t)

end Average

section Intertwining

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Every actual angular intertwiner commutes with the constructed average. -/
theorem average_intertwines (L : CylinderL2 P E →L[ℝ] CylinderL2 P F)
    (hL : ∀ s u, L (translate P (0,s) u) = translate P (0,s) (L u))
    (u : CylinderL2 P E) : average P (L u) = L (average P u) := by
  change P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P (L u) s) =
    L (P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s))
  rw [map_smul, ← L.intervalIntegral_comp_comm
    ((angleCurve_continuous P u).intervalIntegrable 0 P)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact (hL s u).symm

end Intertwining

section Coefficients

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Spatial rectangular coefficients preserve angular means exactly. -/
theorem average_fullOperator (A : Space →ᵇ E →L[ℝ] F) (u : CylinderL2 P E) :
    average P (fullOperatorMap P A u) = fullOperatorMap P A (average P u) := by
  apply average_intertwines P
  intro s v
  simpa only [Prod.fst, translated_zero] using fullOperator_translation P (0,s) A v

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem pathAverage_fullMultiplier (A : C(K,Space →ᵇ E →L[ℝ] F))
    (u : C(K,CylinderL2 P E)) :
    pathAverage P (fullMultiplierMap P A u) = fullMultiplierMap P A (pathAverage P u) := by
  apply ContinuousMap.ext
  intro t
  exact average_fullOperator P (A t) (u t)

end Coefficients

section Supported

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (S : Set Space) (hS : MeasurableSet S)

/-- Angular averaging preserves the actual spatial support subspace. -/
theorem average_mem (u : Supported P V S hS) :
    average P (u : CylinderL2 P V) ∈ Supported P V S hS := by
  have hs (s : ℝ) : translate P (0,s) (u : CylinderL2 P V) ∈ Supported P V S hS := by
    apply translate_mem P (0,s) S S hS hS _ u
    intro x hx
    change x+(0 : Space) ∈ S at hx
    simpa only [add_zero] using hx
  let f : ℝ → Supported P V S hS := fun s => ⟨translate P (0,s) (u : CylinderL2 P V), hs s⟩
  have hf : Continuous f := Continuous.subtype_mk
    (angleCurve_continuous P (u : CylinderL2 P V)) _
  let v : Supported P V S hS := P⁻¹ • (∫ s in (0 : ℝ)..P, f s)
  have he : (v : CylinderL2 P V) = average P (u : CylinderL2 P V) := by
    change (Supported P V S hS).subtypeL (P⁻¹ • (∫ s in (0 : ℝ)..P, f s)) = _
    rw [map_smul, ← (Supported P V S hS).subtypeL.intervalIntegral_comp_comm
      (hf.intervalIntegrable 0 P)]
    rfl
  rw [← he]
  exact v.property

def supportedAverage : Supported P V S hS →L[ℝ] Supported P V S hS :=
  ((average P).comp (Supported P V S hS).subtypeL).codRestrict
    (Supported P V S hS) (average_mem P S hS)

@[simp] theorem supportedAverage_coe (u : Supported P V S hS) :
    (supportedAverage P S hS u : CylinderL2 P V) = average P (u : CylinderL2 P V) := rfl

theorem supportedAverage_norm : ‖supportedAverage (V := V) P S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  change ‖averageIntegral P (u : CylinderL2 P V)‖ ≤ (1 : ℝ)*‖(u : CylinderL2 P V)‖
  simpa only [one_mul] using averageIntegral_norm P (u : CylinderL2 P V)

end Supported

end EulerCylinderAngleAverage
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The forced initial value problem from a homogeneous evolution

The source assumes a bound for the homogeneous tangent propagator. Here a
homogeneous fundamental evolution is the input; the forced path is an actual
Bochner integral. Its differential equation, initial trace, uniqueness, and
weighted bounds are proved, rather than included in the evolution data.
-/

noncomputable section


namespace EulerLinearDuhamel

open Set MeasureTheory ContinuousLinearMap EulerVolterraConvolution
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T,E →L[ℝ] E))

/-- A homogeneous fundamental evolution, with its actual inverse. This data
contains no forced solution or estimate for one. -/
structure Evolution where
  forward : C(Icc (0 : ℝ) T,E →L[ℝ] E)
  backward : C(Icc (0 : ℝ) T,E →L[ℝ] E)
  forward_backward : ∀ t, (forward t).comp (backward t) = ContinuousLinearMap.id ℝ E
  backward_forward : ∀ t, (backward t).comp (forward t) = ContinuousLinearMap.id ℝ E
  derivative : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT forward) ((B t).comp (forward t)) (Icc (0 : ℝ) T) t

namespace Evolution

variable {T hT B} (U : Evolution T hT B)

/-- The algebraic unit represented by the homogeneous fundamental map. -/
def unit (t : Icc (0 : ℝ) T) : (E →L[ℝ] E)ˣ where
  val := U.forward t
  inv := U.backward t
  val_inv := U.forward_backward t
  inv_val := U.backward_forward t

omit [CompleteSpace E] in
/-- The supplied inverse is the genuine ring inverse. -/
theorem backward_eq_inverse (t : Icc (0 : ℝ) T) :
    U.backward t = Ring.inverse (U.forward t) :=
  (Ring.inverse_unit (U.unit t)).symm

/-- The inverse fundamental map's derivative follows from the inverse theorem. -/
theorem backward_derivative (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT U.backward)
      (-((U.backward t).comp (B t))) (Icc (0 : ℝ) T) t := by
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) (U.unit t)
  change HasFDerivAt Ring.inverse
    (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (U.backward t) (U.backward t)) (U.forward t) at hi
  have hf := U.derivative t
  have hv : extendPath T hT U.forward t = U.forward t := by
    simp only [extendPath, projIcc_of_mem hT t.property]
  rw [← hv] at hi
  have hc := hi.comp_hasDerivWithinAt (t : ℝ) hf
  have hc' : HasDerivWithinAt (fun s => Ring.inverse (extendPath T hT U.forward s))
      (-((U.backward t).comp (B t))) (Icc (0 : ℝ) T) t := by
    convert hc using 1 <;> try rfl
    simp only [neg_apply, mulLeftRight_apply, mul_def, comp_assoc,
      U.forward_backward t, comp_id]
  apply hc'.congr_of_mem _ t.property
  intro s hs
  simp only [extendPath, projIcc_of_mem hT hs]
  exact U.backward_eq_inverse ⟨s,hs⟩

/-- The two-time homogeneous propagator. -/
def propagator (t s : Icc (0 : ℝ) T) : E →L[ℝ] E :=
  (U.forward t).comp (U.backward s)

omit [CompleteSpace E] in
/-- A propagator starts at the identity. -/
@[simp] theorem propagator_self (t : Icc (0 : ℝ) T) : U.propagator t t = ContinuousLinearMap.id ℝ E :=
  U.forward_backward t

/-- The forcing pulled back by the inverse homogeneous evolution. -/
def transformedForcing (f : C(Icc (0 : ℝ) T,E)) : ℝ → E :=
  fun s => extendPath T hT U.backward s (extendPath T hT f s)

omit [CompleteSpace E] in
/-- The pulled-back forcing is genuinely continuous. -/
theorem transformedForcing_continuous (f : C(Icc (0 : ℝ) T,E)) :
    Continuous (U.transformedForcing f) :=
  (extendPath_continuous T hT U.backward).clm_apply (extendPath_continuous T hT f)

/-- Duhamel's formula, as an actual interval integral. -/
def solutionReal (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) : ℝ → E :=
  fun t => extendPath T hT U.forward t
    (U.backward ⟨0,le_rfl,hT⟩ a₀ + ∫ s in (0 : ℝ)..t, U.transformedForcing f s)

/-- The constructed forced path is continuous. -/
theorem solutionReal_continuous (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    Continuous (U.solutionReal f a₀) := by
  exact (extendPath_continuous T hT U.forward).clm_apply
    (continuous_const.add (intervalIntegral.differentiable_integral_of_continuous
      (U.transformedForcing_continuous f)).continuous)

/-- The actual continuous forced solution on the time interval. -/
def solution (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) : C(Icc (0 : ℝ) T,E) :=
  ⟨fun t => U.solutionReal f a₀ t, (U.solutionReal_continuous f a₀).comp continuous_subtype_val⟩

/-- Duhamel's formula attains the prescribed initial data. -/
@[simp] theorem solution_initial (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    U.solution f a₀ ⟨0,le_rfl,hT⟩ = a₀ := by
  change extendPath T hT U.forward 0
    (U.backward ⟨0,le_rfl,hT⟩ a₀ + ∫ s in (0 : ℝ)..0, U.transformedForcing f s) = a₀
  simp only [intervalIntegral.integral_same, add_zero, extendPath,
    projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)]
  exact congrArg (fun A : E →L[ℝ] E => A a₀) (U.forward_backward ⟨0,le_rfl,hT⟩)

/-- The actual constructed path solves the inhomogeneous differential equation. -/
theorem solution_derivative (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (U.solutionReal f a₀)
      (B t (U.solution f a₀ t) + f t) (Icc (0 : ℝ) T) t := by
  have hcont := U.transformedForcing_continuous f
  have hi := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ))
    (hcont.intervalIntegrable (0 : ℝ) (t : ℝ))
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hv := hi.const_add (U.backward ⟨0,le_rfl,hT⟩ a₀)
  have hd := (U.derivative t).clm_apply hv.hasDerivWithinAt
  convert hd using 1
  · rfl
  change B t (U.solution f a₀ t) + f t =
    B t (U.forward t (U.backward ⟨0,le_rfl,hT⟩ a₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), U.transformedForcing f s)) +
    extendPath T hT U.forward t (U.transformedForcing f t)
  simp only [solution, ContinuousMap.coe_mk, solutionReal, transformedForcing, extendPath,
    projIcc_of_mem hT t.property]
  exact congrArg (fun z => B t (U.forward t (U.backward ⟨0,le_rfl,hT⟩ a₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), extendPath T hT U.backward s (extendPath T hT f s))) + z)
    (congrArg (fun A : E →L[ℝ] E => A (f t)) (U.forward_backward t)).symm

/-- The same solution has the literal two-time Duhamel formula. -/
theorem solution_duhamel (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) (t : Icc (0 : ℝ) T) :
    U.solution f a₀ t = U.propagator t ⟨0,le_rfl,hT⟩ a₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), U.forward t (U.transformedForcing f s) := by
  change extendPath T hT U.forward t
    (U.backward ⟨0,le_rfl,hT⟩ a₀ + ∫ s in (0 : ℝ)..(t : ℝ), U.transformedForcing f s) = _
  rw [show extendPath T hT U.forward t = U.forward t by
    simp only [extendPath, projIcc_of_mem hT t.property], map_add]
  rw [(U.forward t).intervalIntegral_comp_comm
    ((U.transformedForcing_continuous f).intervalIntegrable 0 t)]
  rfl

/-- Any differentiable path with the same forcing and initial data equals the
actual integral construction. No uniqueness assertion is assumed of the data. -/
theorem solution_unique (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) (a : ℝ → E)
    (ha : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt a (B t (a t) + f t) (Icc (0 : ℝ) T) t)
    (h₀ : a 0 = a₀) (t : Icc (0 : ℝ) T) : a t = U.solution f a₀ t := by
  let w : ℝ → E := fun s => a s - U.solutionReal f a₀ s
  let q : ℝ → E := fun s => extendPath T hT U.backward s (w s)
  have hq : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt q 0 (Icc (0 : ℝ) T) s := by
    intro s hs
    have hd := (U.backward_derivative ⟨s,hs⟩).clm_apply
      ((ha ⟨s,hs⟩).sub (U.solution_derivative f a₀ ⟨s,hs⟩))
    convert hd using 1
    · rfl
    · simp only [neg_apply, comp_apply, extendPath, projIcc_of_mem hT hs,
        Pi.sub_apply, map_sub, map_add, solution, ContinuousMap.coe_mk]
      abel
  have hconst : q t = q 0 := by
    have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hq
      (fun s hs => by simp) (convex_Icc (0 : ℝ) T)
      (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) t.property
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound
  have hq₀ : q 0 = 0 := by
    change extendPath T hT U.backward 0 (a 0 - U.solution f a₀ ⟨0,le_rfl,hT⟩) = 0
    rw [h₀, U.solution_initial, sub_self, map_zero]
  have hqt : U.backward t (a t - U.solution f a₀ t) = 0 := by
    simpa only [q, w, extendPath, projIcc_of_mem hT t.property, solution, ContinuousMap.coe_mk] using hconst.trans hq₀
  have hr := congrArg (U.forward t) hqt
  change ((U.forward t).comp (U.backward t)) (a t - U.solution f a₀ t) = U.forward t 0 at hr
  rw [U.forward_backward, id_apply, map_zero, sub_eq_zero] at hr
  exact hr

/-- A relative homogeneous propagator bound yields the forced bound with the
same profile. No exponential in the coefficient norm is introduced. -/
theorem solution_profile_bound (f : C(Icc (0 : ℝ) T,E)) (a₀ : E)
    (g : Icc (0 : ℝ) T → ℝ) (hg : ∀ t, 0 < g t)
    (hg₀ : g ⟨0,le_rfl,hT⟩ = 1) (C D : ℝ) (hC : 0 ≤ C)
    (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖U.propagator t s‖ ≤ C*g t/g s)
    (hf : ∀ s, ‖f s‖ ≤ D*g s) (t : Icc (0 : ℝ) T) :
    ‖U.solution f a₀ t‖ ≤ C*g t*(‖a₀‖ + (t : ℝ)*D) := by
  have hinit : ‖U.propagator t ⟨0,le_rfl,hT⟩ a₀‖ ≤ C*g t*‖a₀‖ := by
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [hg₀, div_one] using hU t ⟨0,le_rfl,hT⟩ t.property.1) (norm_nonneg a₀))
  have hint : ‖∫ s in (0 : ℝ)..(t : ℝ), U.forward t (U.transformedForcing f s)‖ ≤
      C*g t*D*(t : ℝ) := by
    have hpoint : ∀ s ∈ Ι (0 : ℝ) (t : ℝ),
        ‖U.forward t (U.transformedForcing f s)‖ ≤ C*g t*D := by
      intro s hs
      rw [uIoc_of_le t.property.1] at hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le,hs.2.trans t.property.2⟩
      simp only [transformedForcing, extendPath, projIcc_of_mem hT hsT]
      change ‖U.propagator t ⟨s,hsT⟩ (f ⟨s,hsT⟩)‖ ≤ _
      calc
        _ ≤ ‖U.propagator t ⟨s,hsT⟩‖ * ‖f ⟨s,hsT⟩‖ := le_opNorm _ _
        _ ≤ (C*g t/g ⟨s,hsT⟩)*(D*g ⟨s,hsT⟩) :=
          mul_le_mul (hU t ⟨s,hsT⟩ hs.2) (hf ⟨s,hsT⟩) (norm_nonneg _)
            (div_nonneg (mul_nonneg hC (hg t).le) (hg ⟨s,hsT⟩).le)
        _ = C*g t*D := by field_simp [(hg ⟨s,hsT⟩).ne']
    simpa only [sub_zero, abs_of_nonneg t.property.1] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [U.solution_duhamel]
  exact (norm_add_le _ _).trans ((add_le_add hinit hint).trans_eq (by ring))

end Evolution

end EulerLinearDuhamel
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Lifting the localized homogeneous propagator to actual spatial L²

The homogeneous fundamental fields are multiplied against genuine spatial L²
functions supported in a fixed measurable set. The resulting continuous
operator paths satisfy the homogeneous differential equation and inverse
identities. Their propagator norm uses only the pointwise bound on that set,
so the source's `C g(t)/g(s)` estimate is preserved exactly.
-/

noncomputable section


namespace EulerLpSupportedEvolution

open Set MeasureTheory ContinuousLinearMap EulerVolterraConvolution
  EulerLpSupportedSubspace EulerLpSupportedMultiplier EulerLinearDuhamel
open scoped BoundedContinuousFunction

variable {α V : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] (μ : Measure α)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (S : Set α) (hS : MeasurableSet S)

private local instance : NormedRing (V →L[ℝ] V) := inferInstance
private local instance : NormedRing (Field (α := α) (V := V)) := inferInstance
private local instance : NormedAddCommGroup (Field (α := α) (V := V)) := inferInstance
private local instance : NormedSpace ℝ (Field (α := α) (V := V)) := inferInstance
private local instance : NormedAddCommGroup (Lp V 2 μ) := inferInstance
private local instance : InnerProductSpace ℝ (Lp V 2 μ) := inferInstance
private local instance : NormedAddCommGroup (supportedSpace (V := V) μ S hS) := inferInstance
private local instance : InnerProductSpace ℝ (supportedSpace (V := V) μ S hS) := inferInstance
private local instance : NormedSpace ℝ (supportedSpace (V := V) μ S hS) := inferInstance
private local instance : NormedAddCommGroup (supportedSpace (V := V) μ S hS →L[ℝ] supportedSpace (V := V) μ S hS) := inferInstance
private local instance : NormedSpace ℝ (supportedSpace (V := V) μ S hS →L[ℝ] supportedSpace (V := V) μ S hS) := inferInstance

/-- The actual supported-space operator associated with a continuous field path. -/
def operatorPath (T : ℝ) (A : C(Icc (0 : ℝ) T,Field (α := α) (V := V))) :
    C(Icc (0 : ℝ) T,supportedSpace (V := V) μ S hS →L[ℝ] supportedSpace (V := V) μ S hS) :=
  ⟨fun t => operator μ S hS (A t), (operatorMap μ S hS).continuous.comp A.continuous⟩

omit [CompleteSpace V] in
@[simp] theorem operatorPath_apply (T : ℝ) (A : C(Icc (0 : ℝ) T,Field (α := α) (V := V)))
    (t : Icc (0 : ℝ) T) : operatorPath μ S hS T A t = operator μ S hS (A t) := rfl

/-- Actual pointwise time derivatives lift to supported-L² operator derivatives. -/
theorem operatorPath_hasDerivWithinAt (T : ℝ) (hT : 0 ≤ T)
    (A A' : C(Icc (0 : ℝ) T,Field (α := α) (V := V)))
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : α,
      HasDerivWithinAt (fun s => extendPath (Y := Field (α := α) (V := V)) T hT A s x)
        (extendPath (Y := Field (α := α) (V := V)) T hT A' t x) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (operatorPath μ S hS T A))
      (operatorPath μ S hS T A' t) (Icc (0 : ℝ) T) t := by
  have hfield := EulerBoundedFieldTimeDerivative.hasDerivWithinAt T hT A A' hpoint t t.property
  have hlinear : HasFDerivAt (fun A : Field (α := α) (V := V) => operatorMap μ S hS A)
      (operatorMap μ S hS) (extendPath (Y := Field (α := α) (V := V)) T hT A t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Field (α := α) (V := V))
      (F := supportedSpace (V := V) μ S hS →L[ℝ] supportedSpace (V := V) μ S hS)
      (operatorMap μ S hS)
  have hd : HasDerivWithinAt
      (fun s => operatorMap μ S hS (extendPath (Y := Field (α := α) (V := V)) T hT A s))
      (operatorMap μ S hS (extendPath (Y := Field (α := α) (V := V)) T hT A' t))
      (Icc (0 : ℝ) T) t := hlinear.comp_hasDerivWithinAt (t : ℝ) hfield
  change HasDerivWithinAt (fun s => operatorMap μ S hS (A (projIcc 0 T hT s)))
    (operatorMap μ S hS (A' t)) (Icc (0 : ℝ) T) t
  change HasDerivWithinAt (fun s => operatorMap μ S hS (A (projIcc 0 T hT s)))
    (operatorMap μ S hS (A' (projIcc 0 T hT t))) (Icc (0 : ℝ) T) t at hd
  rwa [projIcc_of_mem hT t.property] at hd

variable (T : ℝ) (hT : 0 ≤ T)
  (B Φ Ψ : C(Icc (0 : ℝ) T,Field (α := α) (V := V)))
  (hRight : ∀ t x, x ∈ S → (Φ t x).comp (Ψ t x) = ContinuousLinearMap.id ℝ V)
  (hLeft : ∀ t x, x ∈ S → (Ψ t x).comp (Φ t x) = ContinuousLinearMap.id ℝ V)
  (hΦ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : α,
    HasDerivWithinAt (fun s => extendPath (Y := Field (α := α) (V := V)) T hT Φ s x)
      ((extendPath (Y := Field (α := α) (V := V)) T hT B t x).comp (extendPath (Y := Field (α := α) (V := V)) T hT Φ t x)) (Icc (0 : ℝ) T) t)

/-- The actual pointwise homogeneous fields give a homogeneous evolution on
the genuine supported spatial L² space. -/
def liftEvolution : Evolution T hT (operatorPath μ S hS T B) where
  forward := operatorPath μ S hS T Φ
  backward := operatorPath μ S hS T Ψ
  forward_backward := by
    intro t
    change (operator μ S hS (Φ t)).comp (operator μ S hS (Ψ t)) = _
    rw [← operator_mul]
    calc
      operator μ S hS (Φ t * Ψ t) = operator μ S hS (1 : Field (α := α) (V := V)) :=
        operator_congr_on μ S hS _ _ (fun x hx => hRight t x hx)
      _ = _ := operator_one μ S hS
  backward_forward := by
    intro t
    change (operator μ S hS (Ψ t)).comp (operator μ S hS (Φ t)) = _
    rw [← operator_mul]
    calc
      operator μ S hS (Ψ t * Φ t) = operator μ S hS (1 : Field (α := α) (V := V)) :=
        operator_congr_on μ S hS _ _ (fun x hx => hLeft t x hx)
      _ = _ := operator_one μ S hS
  derivative := by
    intro t
    let D : C(Icc (0 : ℝ) T,Field (α := α) (V := V)) :=
      ⟨fun s => B s * Φ s, B.continuous.mul Φ.continuous⟩
    have hd := operatorPath_hasDerivWithinAt μ S hS T hT Φ D hΦ t
    change HasDerivWithinAt (extendPath T hT (operatorPath μ S hS T Φ))
      (operator μ S hS (B t * Φ t)) (Icc (0 : ℝ) T) t at hd
    rw [operator_mul] at hd
    exact hd

/-- The pointwise localized (H3) estimate is the actual L² propagator norm,
with the identical relative profile factor. -/
theorem liftEvolution_propagator_norm (g : Icc (0 : ℝ) T → ℝ) (hg : ∀ t, 0 < g t)
    (C : ℝ) (hC : 0 ≤ C)
    (hprop : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x ∈ S,
      ‖(Φ t x).comp (Ψ s x)‖ ≤ C*g t/g s)
    (t s : Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖(liftEvolution μ S hS T hT B Φ Ψ hRight hLeft hΦ).propagator t s‖ ≤ C*g t/g s := by
  change ‖(operator μ S hS (Φ t)).comp (operator μ S hS (Ψ s))‖ ≤ _
  rw [← operator_mul]
  exact operator_norm_le μ S hS (Φ t*Ψ s) (C*g t/g s)
    (div_nonneg (mul_nonneg hC (hg t).le) (hg s).le) (hprop t s hst)

/-- The actual forced supported-L² path has the source's polynomial profile bound. -/
theorem liftedSolution_profile_bound
    (f : C(Icc (0 : ℝ) T,supportedSpace (V := V) μ S hS))
    (a₀ : supportedSpace (V := V) μ S hS)
    (g : Icc (0 : ℝ) T → ℝ) (hg : ∀ t, 0 < g t) (hg₀ : g ⟨0,le_rfl,hT⟩ = 1)
    (C D : ℝ) (hC : 0 ≤ C)
    (hprop : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x ∈ S,
      ‖(Φ t x).comp (Ψ s x)‖ ≤ C*g t/g s)
    (hf : ∀ s, ‖f s‖ ≤ D*g s) (t : Icc (0 : ℝ) T) :
    ‖(liftEvolution μ S hS T hT B Φ Ψ hRight hLeft hΦ).solution f a₀ t‖ ≤
      C*g t*(‖a₀‖+(t : ℝ)*D) :=
  (liftEvolution μ S hS T hT B Φ Ψ hRight hLeft hΦ).solution_profile_bound f a₀ g hg hg₀ C D hC
    (liftEvolution_propagator_norm μ S hS T hT B Φ Ψ hRight hLeft hΦ g hg C hC hprop) hf t

/-- This profile-bounded path solves the actual supported-L² differential equation. -/
theorem liftedSolution_hasDerivWithinAt
    (f : C(Icc (0 : ℝ) T,supportedSpace (V := V) μ S hS))
    (a₀ : supportedSpace (V := V) μ S hS) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (extendPath T hT ((liftEvolution μ S hS T hT B Φ Ψ hRight hLeft hΦ).solution f a₀))
      (operator μ S hS (B t) ((liftEvolution μ S hS T hT B Φ Ψ hRight hLeft hΦ).solution f a₀ t) + f t)
      (Icc (0 : ℝ) T) t := by
  let U := liftEvolution μ S hS T hT B Φ Ψ hRight hLeft hΦ
  have hd := U.solution_derivative f a₀ t
  apply hd.congr_of_mem _ t.property
  intro s hs
  simp only [extendPath, projIcc_of_mem hT hs]
  rfl

end EulerLpSupportedEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Construction of a homogeneous fundamental solution

Continuous bounded coefficients in a real Banach algebra have actual forward
and inverse fundamental paths. Existence is the previously proved global
Lipschitz Picard theorem; both inverse identities follow by differentiation
and ODE uniqueness. This result is qualitative. No exponential estimate from
this construction is used in the later profile estimates.
-/

noncomputable section

namespace EulerLinearFundamentalExistence

open Set ContinuousLinearMap EulerVolterraConvolution EulerPacketExistence

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T,A))

/-- A continuous coefficient field has two-sided inverse fundamental paths. -/
theorem exists_fundamental : ∃ Φ Ψ : ℝ → A,
    Φ 0 = 1 ∧ Ψ 0 = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt Φ (extendPath T hT B t * Φ t) t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt Ψ (-(Ψ t * extendPath T hT B t)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, Φ t * Ψ t = 1 ∧ Ψ t * Φ t = 1) := by
  let b := extendPath T hT B
  have hb : Continuous b := extendPath_continuous T hT B
  have hnorm (t : ℝ) : ‖b t‖ ≤ ‖B‖ := B.norm_coe_le_norm _
  have hcL : Continuous (Function.uncurry (fun (t : ℝ) (x : A) => b t*x)) :=
    (hb.comp continuous_fst).mul continuous_snd
  have hcR : Continuous (Function.uncurry (fun (t : ℝ) (x : A) => -(x*b t))) :=
    (continuous_snd.mul (hb.comp continuous_fst)).neg
  have hLipL (t : ℝ) : LipschitzWith ‖B‖₊ (fun x : A => b t*x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hnorm t) (norm_nonneg _))
  have hLipR (t : ℝ) : LipschitzWith ‖B‖₊ (fun x : A => -(x*b t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_neg_neg, dist_eq_norm, dist_eq_norm, ← sub_mul]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hnorm t) (norm_nonneg (x-y))).trans_eq (mul_comm _ _))
  obtain ⟨Φ,hΦ0,hΦ⟩ := exists_solution_on_compact_interval
    (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T) hcL hLipL (1 : A)
  obtain ⟨Ψ,hΨ0,hΨ⟩ := exists_solution_on_compact_interval
    (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T) hcR hLipR (1 : A)
  change Φ 0 = 1 at hΦ0
  change Ψ 0 = 1 at hΨ0
  have hcΦ : ContinuousOn Φ (Icc (0 : ℝ) T) := fun t ht => (hΦ t ht).continuousAt.continuousWithinAt
  have hcΨ : ContinuousOn Ψ (Icc (0 : ℝ) T) := fun t ht => (hΨ t ht).continuousAt.continuousWithinAt
  have hback (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Ψ t*Φ t = 1 := by
    have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
        HasDerivWithinAt (fun r => Ψ r*Φ r) 0 (Icc (0 : ℝ) T) s := by
      have hh := ((hΨ s hs).mul (hΦ s hs)).hasDerivWithinAt (s := Icc (0 : ℝ) T)
      convert hh using 1
      all_goals first | rfl | simp only [neg_mul, mul_assoc, neg_add_cancel]
    have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun s hs => by simp) (convex_Icc (0 : ℝ) T)
      (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) ht
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, hΦ0, hΨ0, one_mul] using hbound
  have hLipC (t : ℝ) : LipschitzWith (2*‖B‖₊) (fun x : A => b t*x-x*b t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have he : (b t*x-x*b t)-(b t*y-y*b t) = b t*(x-y)-(x-y)*b t := by noncomm_ring
    rw [he]
    calc
      _ ≤ ‖b t*(x-y)‖ + ‖(x-y)*b t‖ := norm_sub_le _ _
      _ ≤ ‖b t‖*‖x-y‖ + ‖x-y‖*‖b t‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖B‖*‖x-y‖ + ‖x-y‖*‖B‖ := add_le_add
        (mul_le_mul_of_nonneg_right (hnorm t) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hnorm t) (norm_nonneg _))
      _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm]; ring
  have hfront : EqOn (fun t => Φ t*Ψ t) (fun _ => (1 : A)) (Icc (0 : ℝ) T) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun t x => b t*x-x*b t) (s := fun _ => Set.univ)
      (fun t _ => (hLipC t).lipschitzOnWith)
      (hcΦ.mul hcΨ) ?_ (fun _ _ => mem_univ _) continuousOn_const ?_
      (fun _ _ => mem_univ _) (by change Φ 0*Ψ 0 = 1; rw [hΦ0,hΨ0,one_mul])
    · intro t ht
      have hh := ((hΦ t ⟨ht.1,ht.2.le⟩).mul (hΨ t ⟨ht.1,ht.2.le⟩)).hasDerivWithinAt (s := Ici t)
      convert hh using 1
      all_goals first | rfl | simp only [Pi.mul_apply, mul_neg, mul_assoc, sub_eq_add_neg]
    · intro t _
      simpa only [mul_one, one_mul, sub_self] using
        (hasDerivAt_const t (1 : A)).hasDerivWithinAt (s := Ici t)
  exact ⟨Φ,Ψ,hΦ0,hΨ0,hΦ,hΨ,fun t ht => ⟨hfront ht,hback t ht⟩⟩

end EulerLinearFundamentalExistence
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual continuous fundamental paths from the existence theorem

This module chooses the paths whose existence was proved by Picard iteration
and records their initial values, two-sided inverse identities, and actual
within-interval derivatives. The final specialization constructs an Evolution
for every continuous bounded operator coefficient.
-/

noncomputable section

namespace EulerLinearFundamentalExistence

open Set ContinuousLinearMap EulerVolterraConvolution EulerLinearDuhamel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T,A))

/-- The continuous paths constructed from the actual Banach-space ODE. -/
structure FundamentalPath where
  forward : C(Icc (0 : ℝ) T,A)
  backward : C(Icc (0 : ℝ) T,A)
  forward_initial : forward ⟨0,le_rfl,hT⟩ = 1
  backward_initial : backward ⟨0,le_rfl,hT⟩ = 1
  forward_backward : ∀ t, forward t * backward t = 1
  backward_forward : ∀ t, backward t * forward t = 1
  derivative : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT forward) (B t * forward t) (Icc (0 : ℝ) T) t

/-- Every continuous coefficient has such actual paths, with no smallness hypothesis. -/
theorem nonempty_fundamentalPath : Nonempty (FundamentalPath T hT B) := by
  obtain ⟨Φ,Ψ,hΦ0,hΨ0,hΦ,hΨ,hInv⟩ := exists_fundamental T hT B
  let Φc : C(Icc (0 : ℝ) T,A) := ⟨fun t => Φ t,
    (show ContinuousOn Φ (Icc (0 : ℝ) T) from
      fun t ht => (hΦ t ht).continuousAt.continuousWithinAt).domRestrict⟩
  let Ψc : C(Icc (0 : ℝ) T,A) := ⟨fun t => Ψ t,
    (show ContinuousOn Ψ (Icc (0 : ℝ) T) from
      fun t ht => (hΨ t ht).continuousAt.continuousWithinAt).domRestrict⟩
  refine ⟨{
    forward := Φc
    backward := Ψc
    forward_initial := hΦ0
    backward_initial := hΨ0
    forward_backward := fun t => (hInv t t.property).1
    backward_forward := fun t => (hInv t t.property).2
    derivative := ?_ }⟩
  intro t
  have hd : HasDerivWithinAt Φ (B t * Φ t) (Icc (0 : ℝ) T) t := by
    simpa only [extendPath, projIcc_of_mem hT t.property] using
      (hΦ t t.property).hasDerivWithinAt (s := Icc (0 : ℝ) T)
  apply hd.congr_of_mem _ t.property
  intro s hs
  simp only [extendPath, projIcc_of_mem hT hs]
  rfl

/-- A fixed choice of the genuinely constructed fundamental paths. -/
def fundamentalPath : FundamentalPath T hT B :=
  Classical.choice (nonempty_fundamentalPath T hT B)

end EulerLinearFundamentalExistence

namespace EulerLinearDuhamel

open Set EulerLinearFundamentalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T,E →L[ℝ] E))

/-- A homogeneous evolution constructed for an arbitrary continuous operator coefficient. -/
def constructedEvolution : Evolution T hT B where
  forward := (fundamentalPath T hT B).forward
  backward := (fundamentalPath T hT B).backward
  forward_backward := (fundamentalPath T hT B).forward_backward
  backward_forward := (fundamentalPath T hT B).backward_forward
  derivative := (fundamentalPath T hT B).derivative

/-- Its forward path starts at the identity. -/
theorem constructedEvolution_initial :
    (constructedEvolution T hT B).forward ⟨0,le_rfl,hT⟩ = ContinuousLinearMap.id ℝ E :=
  (fundamentalPath T hT B).forward_initial

end EulerLinearDuhamel
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Constructed spatial L² evolution from the coefficient field alone

The bounded-field Banach algebra supplies actual fundamental fields by the
proved Picard construction. Their multiplication operators give an actual
evolution on supported spatial L². The localized H3 estimate is imposed only
on this genuine homogeneous propagator and is then inherited with constant
one by the spatial L² evolution.
-/

noncomputable section

namespace EulerLpSupportedConstructedEvolution

open Set MeasureTheory ContinuousLinearMap EulerVolterraConvolution
  EulerLpSupportedSubspace EulerLpSupportedMultiplier EulerLpSupportedEvolution
  EulerLinearDuhamel EulerLinearFundamentalExistence
open scoped BoundedContinuousFunction

variable {α V : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private local instance : NormedRing (V →L[ℝ] V) := inferInstance
private local instance : NormedAlgebra ℝ (V →L[ℝ] V) := inferInstance
private local instance : NormedRing (Field (α := α) (V := V)) := inferInstance
private local instance : NormedAlgebra ℝ (Field (α := α) (V := V)) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T,Field (α := α) (V := V)))

omit [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α] in
/-- The constructed fields satisfy the literal pointwise homogeneous ODE. -/
theorem fundamental_pointwise_derivative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : α) :
    HasDerivWithinAt
      (fun s => extendPath (Y := Field (α := α) (V := V)) T hT (fundamentalPath T hT B).forward s x)
      ((extendPath (Y := Field (α := α) (V := V)) T hT B t x).comp
        (extendPath (Y := Field (α := α) (V := V)) T hT (fundamentalPath T hT B).forward t x))
      (Icc (0 : ℝ) T) t := by
  let ev : Field (α := α) (V := V) →L[ℝ] (V →L[ℝ] V) := BoundedContinuousFunction.evalCLM ℝ x
  have hd := (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := Field (α := α) (V := V)) (F := V →L[ℝ] V) ev).comp_hasDerivWithinAt t
      ((fundamentalPath T hT B).derivative ⟨t,ht⟩)
  simp only [extendPath, projIcc_of_mem hT ht]
  convert hd using 1
  all_goals rfl

/-- A genuine supported-L² evolution constructed from the original bounded coefficient. -/
def constructedSupportedEvolution (μ : Measure α) (S : Set α) (hS : MeasurableSet S) :
    Evolution T hT (operatorPath μ S hS T B) :=
  liftEvolution μ S hS T hT B (fundamentalPath T hT B).forward (fundamentalPath T hT B).backward
    (fun t x _ => congrArg (fun A : Field (α := α) (V := V) => A x)
      ((fundamentalPath T hT B).forward_backward t))
    (fun t x _ => congrArg (fun A : Field (α := α) (V := V) => A x)
      ((fundamentalPath T hT B).backward_forward t))
    (fundamental_pointwise_derivative T hT B)

/-- The actual supported-L² propagator retains the exact localized H3 bound. -/
theorem constructedSupportedEvolution_propagator_norm
    (μ : Measure α) (S : Set α) (hS : MeasurableSet S)
    (g : Icc (0 : ℝ) T → ℝ) (hg : ∀ t, 0 < g t) (C : ℝ) (hC : 0 ≤ C)
    (hprop : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x ∈ S,
      ‖((fundamentalPath T hT B).forward t x).comp ((fundamentalPath T hT B).backward s x)‖ ≤
        C*g t/g s)
    (t s : Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖(constructedSupportedEvolution T hT B μ S hS).propagator t s‖ ≤ C*g t/g s := by
  change ‖(operator μ S hS ((fundamentalPath T hT B).forward t)).comp
    (operator μ S hS ((fundamentalPath T hT B).backward s))‖ ≤ _
  rw [← operator_mul]
  exact operator_norm_le μ S hS _ (C*g t/g s)
    (div_nonneg (mul_nonneg hC (hg t).le) (hg s).le) (hprop t s hst)

end EulerLpSupportedConstructedEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Angle-independent coefficients acting on the genuine cylinder L²

Spatial coefficient fields act on R³×AddCircle by pointwise multiplication.
The mixed translation covariance is an equality of actual L² operators.
The homogeneous evolution is constructed from the spatial coefficient's
Banach-algebra fundamental fields. Its H3 bound is used only on spatial
support; no angular regularity or global extension of H3 is assumed.
-/

noncomputable section

namespace EulerLpCylinderCoefficients

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpSupportedSubspace EulerLpSupportedMultiplier EulerLpSupportedEvolution
  EulerLpSupportedConstructedEvolution EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerLinearDuhamel EulerLinearFundamentalExistence EulerMeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private local instance : NormedRing (V →L[ℝ] V) := inferInstance
private local instance : NormedRing (Space →ᵇ V →L[ℝ] V) := inferInstance
private local instance : NormedRing (LiftDomain period →ᵇ V →L[ℝ] V) := inferInstance

variable (S : Set Space) (hS : MeasurableSet S)

private local instance : NormedAddCommGroup (Supported period V S hS) := inferInstance
private local instance : InnerProductSpace ℝ (Supported period V S hS) := inferInstance
private local instance : NormedAddCommGroup (Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance
private local instance : NormedRing (Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance

/-- The actual cylinder operator of a spatial coefficient. -/
def liftedOperator (A : Space →ᵇ V →L[ℝ] V) : Supported period V S hS →L[ℝ] Supported period V S hS :=
  operator (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS) (fieldLift period A)

omit [CompleteSpace V] in
/-- Mixed translation intertwines the actual spatial multiplication operators. -/
theorem operator_intertwines (Ω : Set Space) (hΩ : MeasurableSet Ω)
    (a : LiftTangent) (ha : EulerLpSupportedTranslation.shiftedSet a.1 S ⊆ Ω)
    (A : Space →ᵇ V →L[ℝ] V) (u : Supported period V S hS) :
    liftedOperator period Ω hΩ (translated A a.1)
        (EulerLpCylinderTranslation.intoLarger period a S Ω hS hΩ ha u) =
      EulerLpCylinderTranslation.intoLarger period a S Ω hS hΩ ha (liftedOperator period S hS A u) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [full_ae (liftMeasure period) (fieldLift period (translated A a.1))
      (translate period a (u : CylinderL2 period V)),
    translate_ae period a (u : CylinderL2 period V),
    translate_ae period a (full (liftMeasure period) (fieldLift period A) (u : CylinderL2 period V)),
    (measurePreserving_translation period (coveringMap period a)).quasiMeasurePreserving.ae
      (full_ae (liftMeasure period) (fieldLift period A) (u : CylinderL2 period V))]
    with x hl hu hr hA
  change (full (liftMeasure period) (fieldLift period (translated A a.1))
    (translate period a (u : CylinderL2 period V))) x =
      (translate period a (full (liftMeasure period) (fieldLift period A) (u : CylinderL2 period V))) x
  rw [hl,hu,hr,hA]
  rfl

variable (T : ℝ)

/-- The entire coefficient time path, acting on the supported cylinder. -/
def liftedOperatorPath (A : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V)) :
    C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS) :=
  operatorPath (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS) T
    (fieldPathLift period A)

omit [CompleteSpace V] in
/-- Pointwise operator lifting does not enlarge the uniform coefficient norm. -/
theorem liftedOperatorPath_norm (A : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V)) :
    ‖liftedOperatorPath period S hS T A‖ ≤ ‖A‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  exact (operator_norm_le (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
    (fieldLift period (A t)) ‖A t‖ (norm_nonneg _)
    (fun x _ => (A t).norm_coe_le_norm x.1)).trans (A.norm_coe_le_norm t)

/-- The literal linear map underlying coefficient-path lifting. -/
def liftedOperatorPathLinear : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V) →ₗ[ℝ]
    C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS) where
  toFun := liftedOperatorPath period S hS T
  map_add' A D := by
    apply ContinuousMap.ext
    intro t
    exact operator_add (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
      (fieldLift period (A t)) (fieldLift period (D t))
  map_smul' r A := by
    apply ContinuousMap.ext
    intro t
    exact operator_smul (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
      r (fieldLift period (A t))

/-- Lifting spatial coefficient paths to actual cylinder operators is a linear contraction. -/
def liftedOperatorPathMap : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V) →L[ℝ]
    C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS) :=
  (liftedOperatorPathLinear period S hS T).mkContinuous 1 (fun A => by
    change ‖liftedOperatorPath period S hS T A‖ ≤ 1*‖A‖
    exact (liftedOperatorPath_norm period S hS T A).trans_eq (one_mul ‖A‖).symm)

omit [CompleteSpace V] in
@[simp] theorem liftedOperatorPathMap_apply (A : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V)) :
    liftedOperatorPathMap (V := V) period S hS T A = liftedOperatorPath period S hS T A := rfl

omit [CompleteSpace V] in
/-- No coefficient amplitude is lost in the actual L² lifting. -/
theorem liftedOperatorPathMap_norm : ‖liftedOperatorPathMap (V := V) period S hS T‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖liftedOperatorPath period S hS T A‖ ≤ 1*‖A‖
  exact (liftedOperatorPath_norm period S hS T A).trans_eq (one_mul ‖A‖).symm

omit [CompleteSpace V] in
/-- The actual cylinder coefficient varies smoothly with all four covering parameters. -/
theorem mixedOperator_contDiff (B : SmoothCoefficientPath (Icc (0 : ℝ) T) (V →L[ℝ] V)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => liftedOperatorPath period S hS T
      (translateCoefficientPath B.field a.1)) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))
    (F := C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS))
    (liftedOperatorPathMap period S hS T)).comp
      (B.translation_contDiff.comp (ContinuousLinearMap.fst ℝ Space ℝ).contDiff)

omit [CompleteSpace V] in
/-- Mixed coefficient jets obey the original spatial tensor bound, with constant one. -/
theorem mixedOperator_bound (B : SmoothCoefficientPath (Icc (0 : ℝ) T) (V →L[ℝ] V))
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (B.field t : Space → V →L[ℝ] V) x‖ ≤ C)
    (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent => liftedOperatorPath period S hS T
      (translateCoefficientPath B.field b.1)) a‖ ≤ C := by
  let f : Space → C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V) := translateCoefficientPath B.field
  have hf : ContDiff ℝ ∞ f := B.translation_contDiff
  have hright : ‖iteratedFDeriv ℝ n (f ∘ ContinuousLinearMap.fst ℝ Space ℝ) a‖ ≤ C := by
    rw [(ContinuousLinearMap.fst ℝ Space ℝ).iteratedFDeriv_comp_right hf a ENat.LEInfty.out]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    calc
      _ ≤ ‖iteratedFDeriv ℝ n f a.1‖ * ∏ _i : Fin n, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ Space ℝ)
      _ ≤ C := by simpa only [Finset.prod_const_one, mul_one] using B.norm_iteratedFDeriv_translation_le n C hC hb a.1
  have hleft := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := LiftTangent)
    (F := C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))
    (G := C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS))
    (liftedOperatorPathMap period S hS T)
    ((hf.comp (ContinuousLinearMap.fst ℝ Space ℝ).contDiff).contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  exact hleft.trans ((mul_le_mul_of_nonneg_right (liftedOperatorPathMap_norm period S hS T)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hright))

variable (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))

/-- The cylinder evolution is constructed from the genuine spatial fundamental fields. -/
def constructedEvolution : Evolution T hT (liftedOperatorPath (V := V) period S hS T B) :=
  liftEvolution (V := V) (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS) T hT
    (fieldPathLift period B)
    (fieldPathLift period (fundamentalPath T hT B).forward)
    (fieldPathLift period (fundamentalPath T hT B).backward)
    (fun t x _ => congrArg (fun A : Space →ᵇ V →L[ℝ] V => A x.1)
      ((fundamentalPath T hT B).forward_backward t))
    (fun t x _ => congrArg (fun A : Space →ᵇ V →L[ℝ] V => A x.1)
      ((fundamentalPath T hT B).backward_forward t))
    (fun t ht x => fundamental_pointwise_derivative T hT B t ht x.1)

/-- The cylinder propagator retains the exact relative H3 profile on spatial support. -/
theorem constructedEvolution_propagator_norm
    (g : Icc (0 : ℝ) T → ℝ) (hg : ∀ t, 0 < g t) (C : ℝ) (hC : 0 ≤ C)
    (hprop : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x ∈ S,
      ‖((fundamentalPath T hT B).forward t x).comp ((fundamentalPath T hT B).backward s x)‖ ≤ C*g t/g s)
    (t s : Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖(constructedEvolution period S hS T hT B).propagator t s‖ ≤ C*g t/g s := by
  change ‖(operator (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
      (fieldLift period ((fundamentalPath T hT B).forward t))).comp
    (operator (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
      (fieldLift period ((fundamentalPath T hT B).backward s)))‖ ≤ _
  rw [← operator_mul]
  exact operator_norm_le (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)
    _ (C*g t/g s) (div_nonneg (mul_nonneg hC (hg t).le) (hg s).le)
    (fun x hx => hprop t s hst x.1 hx)

end EulerLpCylinderCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual coefficient time derivatives on the cylinder

The rectangular multipliers agree with the square operators used in the
constructed Duhamel evolution. Literal within-time derivatives of the
coefficient fields induce true operator-path derivatives and product rules.
-/

noncomputable section

namespace EulerLpCylinderRectangular

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderCoefficients
  EulerVolterraConvolution
open scoped BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]

section Square

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set Space) (hS : MeasurableSet S)

/-- The two literal constructions are the same actual supported L² operator. -/
theorem supportedOperator_eq_square (A : Space →ᵇ V →L[ℝ] V) :
    supportedOperatorMap period S hS A = liftedOperator period S hS A := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [EulerLpOperatorField.full_ae (liftMeasure period) (fieldLift period A)
      (u : CylinderL2 period V),
    EulerLpSupportedMultiplier.full_ae (liftMeasure period) (fieldLift period A)
      (u : CylinderL2 period V)] with x hl hr
  exact hl.trans hr.symm

theorem supportedPath_eq_square (T : ℝ) (A : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V)) :
    supportedPathMap period S hS A = liftedOperatorPath period S hS T A := by
  apply ContinuousMap.ext
  intro t
  exact supportedOperator_eq_square period S hS (A t)

end Square

section Time

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (A A₁ : C(Icc (0 : ℝ) T,Space →ᵇ E →L[ℝ] F))

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (Supported period E S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period E S hS) := inferInstance
private local instance : NormedAddCommGroup (Supported period F S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period F S hS) := inferInstance
private local instance : NormedAddCommGroup (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance

variable (hA : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
  HasDerivWithinAt (fun s => extendPath T hT A s x)
    (extendPath T hT A₁ t x) (Icc (0 : ℝ) T) t)

include hA in
/-- The true derivative of the actual supported coefficient operator. -/
theorem supportedPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (supportedPathMap period S hS A))
      (supportedPathMap period S hS A₁ t) (Icc (0 : ℝ) T) t := by
  have hfield := EulerBoundedFieldTimeDerivative.hasDerivWithinAt T hT A A₁ hA t t.property
  have hlinear : HasFDerivAt
      (fun B : Space →ᵇ E →L[ℝ] F => supportedOperatorMap period S hS B)
      (supportedOperatorMap period S hS) (extendPath T hT A t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Space →ᵇ E →L[ℝ] F)
      (F := Supported period E S hS →L[ℝ] Supported period F S hS)
      (supportedOperatorMap period S hS)
  have hd := hlinear.comp_hasDerivWithinAt (t : ℝ) hfield
  change HasDerivWithinAt (fun s => supportedOperatorMap period S hS (A (projIcc 0 T hT s)))
    (supportedOperatorMap period S hS (A₁ t)) (Icc (0 : ℝ) T) t
  change HasDerivWithinAt (fun s => supportedOperatorMap period S hS (A (projIcc 0 T hT s)))
    (supportedOperatorMap period S hS (A₁ (projIcc 0 T hT t))) (Icc (0 : ℝ) T) t at hd
  rwa [projIcc_of_mem hT t.property] at hd

include hA in
/-- The product rule is a genuine within-time statement, including the interval endpoints. -/
theorem supportedProduct_hasDerivWithinAt
    (u u₁ : C(Icc (0 : ℝ) T,Supported period E S hS))
    (hu : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT u) (u₁ t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (supportedMultiplierMap period S hS A u))
      (supportedMultiplierMap period S hS A₁ u t + supportedMultiplierMap period S hS A u₁ t)
      (Icc (0 : ℝ) T) t := by
  have hd := (supportedPath_hasDerivWithinAt period S hS T hT A A₁ hA t).clm_apply (hu t)
  dsimp only [extendPath] at hd
  simp only [projIcc_of_mem hT t.property] at hd
  exact hd

end Time

end EulerLpCylinderRectangular
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Naturality of the actual Duhamel solution

A bounded linear map intertwining the coefficient operators also intertwines
the actual forced solutions. This follows from their differential equations
and uniqueness; no compatibility of the chosen homogeneous fundamental maps
is assumed. In particular it applies to inclusions and support-changing
spatial translations.
-/

noncomputable section


namespace EulerLinearDuhamel.Evolution

open Set ContinuousLinearMap EulerVolterraConvolution

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {T : ℝ} {hT : 0 ≤ T}
  {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}
  {D : C(Icc (0 : ℝ) T,F →L[ℝ] F)}
  (U : Evolution T hT B) (V : Evolution T hT D)
  (L : E →L[ℝ] F)
  (hL : ∀ t u, D t (L u) = L (B t u))

include hL

/-- Bounded linear intertwiners commute with the actual forced solution. -/
theorem solution_map (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    V.solution (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) (L a₀) =
      L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (U.solution f a₀) := by
  ext t
  symm
  apply V.solution_unique _ _ (fun s => L (U.solutionReal f a₀ s)) _ _ t
  · intro s
    have hd := (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E) (F := F) L).comp_hasDerivWithinAt
      (s : ℝ) (U.solution_derivative f a₀ s)
    change HasDerivWithinAt (fun r => L (U.solutionReal f a₀ r))
      (D s (L (U.solutionReal f a₀ s)) + L (f s)) (Icc (0 : ℝ) T) s
    simp only [map_add, solution, ContinuousMap.coe_mk] at hd
    rw [hL]
    convert hd using 1
    rfl
  · change L (U.solution f a₀ ⟨0,le_rfl,hT⟩) = L a₀
    rw [U.solution_initial]

/-- Pointwise form of the same identity, including both endpoints. -/
theorem solution_map_apply (f : C(Icc (0 : ℝ) T,E)) (a₀ : E)
    (t : Icc (0 : ℝ) T) :
    V.solution (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) (L a₀) t =
      L (U.solution f a₀ t) := by
  exact congrArg (fun p : C(Icc (0 : ℝ) T,F) => p t) (U.solution_map V L hL f a₀)

end EulerLinearDuhamel.Evolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual bounded solution and Volterra inverse

The Duhamel integral is a bounded linear map in the forcing and initial data.
It gives a two-sided inverse for the continuous-path Volterra operator. This
unweighted inverse is used only for qualitative parameter regularity; source
quantitative estimates use the original relative propagator bound directly.
-/

noncomputable section


namespace EulerLinearDuhamel

open Set ContinuousLinearMap EulerVolterraConvolution EulerContinuousTimeIntegral
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}

namespace Evolution

variable (U : Evolution T hT B)

/-- The actual zero-initial-data forcing operator. -/
def forcingOperator : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  (multiplier U.forward).comp ((integral T hT).comp (multiplier U.backward))

/-- The actual homogeneous initial-data operator. -/
def initialOperator : E →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  (multiplier U.forward).comp ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)).comp
    (U.backward ⟨0,le_rfl,hT⟩))

/-- The bounded forcing operator is exactly the Duhamel construction. -/
theorem forcingOperator_eq (f : C(Icc (0 : ℝ) T,E)) :
    U.forcingOperator f = U.solution f 0 := by
  ext t
  simp only [forcingOperator, comp_apply, multiplier_apply, EulerContinuousTimeIntegral.integral_apply, realIntegral,
    solution, ContinuousMap.coe_mk, solutionReal, transformedForcing, extendPath, map_zero,
    zero_add, projIcc_of_mem hT t.property]

/-- Splitting the actual forced solution into its two bounded data maps. -/
theorem solution_eq_operators (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    U.solution f a₀ = U.initialOperator a₀ + U.forcingOperator f := by
  ext t
  change extendPath T hT U.forward t
    (U.backward ⟨0,le_rfl,hT⟩ a₀ + ∫ s in (0 : ℝ)..(t : ℝ), U.transformedForcing f s) = _
  rw [show extendPath T hT U.forward t = U.forward t by
    simp only [extendPath, projIcc_of_mem hT t.property], map_add]
  rfl

/-- The original relative propagator bound controls the actual forcing map. -/
theorem forcingOperator_profile_bound (f : C(Icc (0 : ℝ) T,E))
    (g : Icc (0 : ℝ) T → ℝ) (hg : ∀ t, 0 < g t)
    (hg₀ : g ⟨0,le_rfl,hT⟩ = 1) (C D : ℝ) (hC : 0 ≤ C)
    (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖U.propagator t s‖ ≤ C*g t/g s)
    (hf : ∀ s, ‖f s‖ ≤ D*g s) (t : Icc (0 : ℝ) T) :
    ‖U.forcingOperator f t‖ ≤ C*g t*(t : ℝ)*D := by
  rw [U.forcingOperator_eq]
  simpa only [norm_zero, zero_add, mul_assoc] using
    U.solution_profile_bound f 0 g hg hg₀ C D hC hU hf t

omit [CompleteSpace E] in
/-- The homogeneous initial-data map has the same profile and propagator constant. -/
theorem initialOperator_profile_bound (a₀ : E)
    (g : Icc (0 : ℝ) T → ℝ) (hg₀ : g ⟨0,le_rfl,hT⟩ = 1) (C : ℝ)
    (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖U.propagator t s‖ ≤ C*g t/g s)
    (t : Icc (0 : ℝ) T) : ‖U.initialOperator a₀ t‖ ≤ C*g t*‖a₀‖ := by
  change ‖U.propagator t ⟨0,le_rfl,hT⟩ a₀‖ ≤ _
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (by simpa only [hg₀, div_one] using hU t ⟨0,le_rfl,hT⟩ t.property.1) (norm_nonneg a₀))

/-- The forced path satisfies the actual integral equation. -/
theorem solution_integral (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    U.solution f a₀ = (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) a₀ +
      integral T hT (multiplier B (U.solution f a₀) + f) := by
  ext t
  have hd : ∀ s : Icc (0 : ℝ) T,
      HasDerivWithinAt (U.solutionReal f a₀)
        ((multiplier B (U.solution f a₀) + f) s) (Icc (0 : ℝ) T) s :=
    U.solution_derivative f a₀
  have he := eq_initial_add_integral T hT (multiplier B (U.solution f a₀) + f)
    (U.solutionReal f a₀) hd t
  have h₀ : U.solutionReal f a₀ 0 = a₀ := U.solution_initial f a₀
  change U.solutionReal f a₀ t = a₀ + integral T hT (multiplier B (U.solution f a₀) + f) t
  simpa only [h₀] using he

end Evolution

/-- The ordinary continuous-path Volterra operator. -/
def volterraOperator (T : ℝ) (hT : 0 ≤ T) (B : C(Icc (0 : ℝ) T,E →L[ℝ] E)) :
    C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  ContinuousLinearMap.id ℝ _ - (integral T hT).comp (multiplier B)

namespace Evolution

variable (U : Evolution T hT B)

/-- Duhamel's formula gives an actual inverse on every continuous input. -/
def volterraInverse : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  ContinuousLinearMap.id ℝ _ + U.forcingOperator.comp (multiplier B)

/-- The Volterra operator followed by the constructed inverse is the identity. -/
theorem volterra_operator_inverse (h : C(Icc (0 : ℝ) T,E)) :
    volterraOperator T hT B (U.volterraInverse h) = h := by
  let w := U.solution (multiplier B h) 0
  have hw : w = integral T hT (multiplier B w + multiplier B h) := by
    simpa only [map_zero, zero_add] using U.solution_integral (multiplier B h) 0
  change h + U.forcingOperator (multiplier B h) -
    integral T hT (multiplier B (h + U.forcingOperator (multiplier B h))) = h
  rw [U.forcingOperator_eq]
  change h + w - integral T hT (multiplier B (h+w)) = h
  rw [map_add, add_comm (multiplier B h), ← hw]
  exact add_sub_cancel_right h w

include U in
/-- The homogeneous Volterra equation has only its zero solution. -/
theorem volterraOperator_injective : Function.Injective (volterraOperator T hT B) := by
  have hker : ∀ h, volterraOperator T hT B h = 0 → h = 0 := by
    intro h hh
    have he : h = integral T hT (multiplier B h) := sub_eq_zero.mp hh
    have hd : ∀ t : Icc (0 : ℝ) T,
        HasDerivWithinAt (extendPath T hT h)
          (B t (extendPath T hT h t) + (0 : C(Icc (0 : ℝ) T,E)) t) (Icc (0 : ℝ) T) t := by
      intro t
      have hp := integral_hasDerivWithinAt T hT (multiplier B h) t
      rw [← he] at hp
      simpa only [extendPath, projIcc_of_mem hT t.property, ContinuousMap.zero_apply,
        add_zero, multiplier_apply] using hp
    have h₀ : extendPath T hT h 0 = 0 := by
      rw [he]
      simpa only [extendPath, projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)] using
        integral_initial T hT (multiplier B h)
    have hz : U.solution (0 : C(Icc (0 : ℝ) T,E)) 0 = 0 := by
      rw [← U.forcingOperator_eq, map_zero]
    ext t
    have hu := U.solution_unique 0 0 (extendPath T hT h) hd h₀ t
    simpa only [extendPath, projIcc_of_mem hT t.property, hz, ContinuousMap.zero_apply] using hu
  intro u v huv
  have hz : volterraOperator T hT B (u-v) = 0 := by rw [map_sub, huv, sub_self]
  exact sub_eq_zero.mp (hker (u-v) hz)

/-- The constructed inverse is also a left inverse. -/
theorem volterra_inverse_operator (h : C(Icc (0 : ℝ) T,E)) :
    U.volterraInverse (volterraOperator T hT B h) = h := by
  apply U.volterraOperator_injective
  exact U.volterra_operator_inverse _

/-- The actual two-sided Volterra equivalence. -/
def volterraEquiv : C(Icc (0 : ℝ) T,E) ≃L[ℝ] C(Icc (0 : ℝ) T,E) :=
  ContinuousLinearEquiv.equivOfInverse (volterraOperator T hT B) U.volterraInverse
    U.volterra_inverse_operator U.volterra_operator_inverse

end Evolution

end EulerLinearDuhamel
end
end EulerChunkUnit


