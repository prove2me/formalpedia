-- Prove2me | Definitions.hex_9f.hex_0f.Def_EulerChunk3641_010da
-- name    : EulerChunk3641_010da
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:08:43.277508+00:00
-- url     : https://prove2.me/theorems/9f0fae62-b6d6-58d7-a304-d1b611fca2df
-- title:
--   Euler chunk 010da
-- statement:
--   Euler 010da after final 010cb piece 010cb_c2 (010cb chain complete). Predecessor EulerChunk3641_010cb_c2 job 1e805618 PUBLISHED theorem 88142ded-5aa7-5086-ae5d-1987098f42ed this run (harvest-run104-job-1e805618.json asserted; posted run103 PENDING); metadata STAGED-VERIFIED-PENDING-GATE-REPOINTED-010cb_c2 narrow-sbx lake build OK wall 15s, gate FULL64 89bf74f7 (metadata carries no top-level sha field); L1 import Definitions.Def_EulerChunk3641_010cb_c2; 0 bans incl comments; stripped name EulerChunk3641_010da.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/010da/chunk_010da.lean (gate run104).

import Definitions.hex_88.hex_14.Def_EulerChunk3641_010cb_c2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate

section EulerChunkUnit

/-!
# The actual pointwise forward equation

The L² coordinate equation and normal balance hold for the reconstructed
smooth field at every cylinder point. The scalar normal residual is the
literal source expression; its angular primitive will supply the pressure.
-/

noncomputable section

namespace EulerSourceCylinderClassical

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerMeanCoefficients EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerSourceCylinderEquation EulerCylinderSmoothOrbit EulerVolterraConvolution
open scoped ContDiff BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set Space) (hS : MeasurableSet S) (hSc : IsCompact S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] Space))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported period Space S hS)) (a₀ : Supported period U S hS)
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period S hS f)))
  (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a (a₀ : CylinderL2 period U)))
  (M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (m : SmoothCoefficientPath (Icc (0 : ℝ) T) Space)

/-- The source's literal scalar normal pressure residual. -/
def normalResidual (t : Icc (0 : ℝ) T) (x : LiftDomain period) : ℝ :=
  (⟪m.field t x.1,pointField period (includePath period S hS f) hf t x⟫_ℝ -
    2*⟪m.field t x.1,M.field t x.1 (field period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t x)⟫_ℝ) /
      ‖m.field t x.1‖^2

theorem normalResidual_continuous (hm : ∀ t x, m.field t x ≠ 0) (t : Icc (0 : ℝ) T) :
    Continuous (normalResidual period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t) := by
  have hA := smoothField_continuous period _ (field_smooth period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t)
  have hF := smoothField_continuous period _ (pointField_smooth period (includePath period S hS f) hf t)
  have hM : Continuous (fun x : LiftDomain period => M.field t x.1) := (M.field t).continuous.comp continuous_fst
  have hm' : Continuous (fun x : LiftDomain period => m.field t x.1) := (m.field t).continuous.comp continuous_fst
  exact ((hm'.inner hF).sub (continuous_const.mul (hm'.inner (hM.clm_apply hA)))).div
    (hm'.norm.pow 2) (fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hm t x.1)))

/-- The literal scalar pressure source is smooth in every spatial and angular variable. -/
theorem normalResidual_smooth (hm : ∀ t x, m.field t x ≠ 0)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period
      (normalResidual period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t) x) := by
  have hp : ContDiff ℝ ∞ (fun h : LiftTangent => x.1+h.1) := contDiff_const.add contDiff_fst
  have hm' : ContDiff ℝ ∞ (fun h : LiftTangent => m.field t (x.1+h.1)) := (m.smooth t).comp hp
  have hM : ContDiff ℝ ∞ (fun h : LiftTangent => M.field t (x.1+h.1)) := (M.smooth t).comp hp
  have hA := field_smooth period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t x
  have hF := pointField_smooth period (includePath period S hS f) hf t x
  have hd : ∀ h : LiftTangent, ⟪m.field t (x.1+h.1),m.field t (x.1+h.1)⟫_ℝ ≠ 0 := by
    intro h
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hm t (x.1+h.1)))
  have h := ((hm'.inner ℝ hF).sub ((contDiff_const (c := (2 : ℝ))).mul
    (hm'.inner ℝ (hM.clm_apply hA)))).div (hm'.inner ℝ hm') hd
  convert h using 1 <;> first
    | rfl
    | (funext z; simp only [localFieldLift,normalResidual,real_inner_self_eq_norm_sq,Pi.div_apply])

/-- Pointwise tangency follows from the actual frame representation and continuity. -/
theorem field_tangent
    (hTangent : ∀ t x v, ⟪m.field t x,Q.field t x v⟫_ℝ = 0)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ⟪m.field t x.1,field period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t x⟫_ℝ = 0 := by
  have hae : (fun y : LiftDomain period => ⟪m.field t y.1,
      field period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t y⟫_ℝ) =ᵐ[liftMeasure period] (fun _ => 0) := by
    filter_upwards [velocity_ae period S hS T hT Q Q₁ c hc hQ f a₀ t,
      field_ae period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t] with y hq ha
    rw [← ha,hq]
    exact hTangent t y.1 _
  exact congrFun (Measure.eq_of_ae_eq hae
    (((m.field t).continuous.comp continuous_fst).inner (smoothField_continuous period _
      (field_smooth period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t))) continuous_const) x

/-- Equation (11) before angular integration holds at every cylinder point. -/
theorem field_balance (hm : ∀ t x, m.field t x ≠ 0)
    (hTangent : ∀ t x v, ⟪m.field t x,Q.field t x v⟫_ℝ = 0)
    (hRange : ∀ t x η, ⟪m.field t x,η⟫_ℝ = 0 → ∃ v, Q.field t x v = η)
    (hFlow : ∀ t x, Q₁.field t x = (M.field t x).comp (Q.field t x))
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    derivativeField period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t x +
      M.field t x.1 (field period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t x) +
      normalResidual period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t x • m.field t x.1 =
        pointField period (includePath period S hS f) hf t x := by
  have hae : (fun y : LiftDomain period =>
      derivativeField period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t y +
      M.field t y.1 (field period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t y) +
      normalResidual period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t y • m.field t y.1) =ᵐ[liftMeasure period]
        pointField period (includePath period S hS f) hf t := by
    filter_upwards [velocity_balance_ae period S hS T hT Q Q₁ c hc hQ f a₀
        (fun s y => M.field s y) (fun s y => m.field s y) hm hTangent hRange hFlow t,
      field_ae period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t,
      derivativeField_ae period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t,
      pointField_ae period (includePath period S hS f) hf t] with y he ha hd hforce
    change (f t : CylinderL2 period Space) y = pointField period (includePath period S hS f) hf t y at hforce
    rw [ha,hd,hforce] at he
    exact he
  have hA := smoothField_continuous period _ (field_smooth period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t)
  have hD := smoothField_continuous period _ (derivativeField_smooth period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t)
  have hF := smoothField_continuous period _ (pointField_smooth period (includePath period S hS f) hf t)
  have hM : Continuous (fun y : LiftDomain period => M.field t y.1) := (M.field t).continuous.comp continuous_fst
  have hm' : Continuous (fun y : LiftDomain period => m.field t y.1) := (m.field t).continuous.comp continuous_fst
  exact congrFun (Measure.eq_of_ae_eq hae ((hD.add (hM.clm_apply hA)).add
    ((normalResidual_continuous period S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m hm t).smul hm')) hF) x

end EulerSourceCylinderClassical
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine bounded angular primitive on the full cylinder L² space. -/

noncomputable section

namespace EulerCylinderAnglePrimitive

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSpatialSobolevInverse EulerPressureSpatialRegularity EulerCylinderMollifier

variable (P : ℝ) [Fact (0 < P)]

def angleShift (s : ℝ) : LiftDomain P := (0,(s : AddCircle P))

omit [Fact (0 < P)] in
theorem angleShift_continuous : Continuous (angleShift P) :=
  continuous_const.prodMk (AddCircle.continuous_mk' P)

def kernelCurve (u : LiftL2 P) (s : ℝ) : LiftL2 P :=
  s • translation P (angleShift P s) u

theorem kernelCurve_continuous (u : LiftL2 P) : Continuous (kernelCurve P u) :=
  continuous_id.smul ((translation_continuous P u).comp (angleShift_continuous P))

def kernelIntegral (u : LiftL2 P) : LiftL2 P := P⁻¹ • (∫ s in (0 : ℝ)..P, kernelCurve P u s)

theorem kernelIntegral_add (u v : LiftL2 P) :
    kernelIntegral P (u+v) = kernelIntegral P u+kernelIntegral P v := by
  have he : kernelCurve P (u+v) = kernelCurve P u+kernelCurve P v := by
    funext s
    simp only [kernelCurve, map_add, smul_add, Pi.add_apply]
  rw [kernelIntegral, he]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add
    ((kernelCurve_continuous P u).intervalIntegrable 0 P)
    ((kernelCurve_continuous P v).intervalIntegrable 0 P), smul_add]
  rfl

theorem kernelIntegral_smul (r : ℝ) (u : LiftL2 P) :
    kernelIntegral P (r • u) = r • kernelIntegral P u := by
  have he : kernelCurve P (r • u) = r • kernelCurve P u := by
    funext s
    change s • translation P (angleShift P s) (r • u) = r • (s • translation P (angleShift P s) u)
    rw [map_smul, smul_comm s r]
  rw [kernelIntegral, he]
  simp only [Pi.smul_apply]
  rw [intervalIntegral.integral_smul, smul_comm P⁻¹ r]
  rfl

theorem kernelIntegral_norm (u : LiftL2 P) : ‖kernelIntegral P u‖ ≤ P*‖u‖ := by
  have hP : 0 < P := Fact.out
  have hb : ‖∫ s in (0 : ℝ)..P, kernelCurve P u s‖ ≤ (P*‖u‖)*P := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := P) (f := kernelCurve P u) (C := P*‖u‖) (fun s hs => by
        rw [uIoc_of_le hP.le] at hs
        simp only [kernelCurve, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1,
          (translation P (angleShift P s)).norm_map]
        exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg u))
    simpa only [sub_zero, abs_of_pos hP] using h
  change ‖P⁻¹ • (∫ s in (0 : ℝ)..P, kernelCurve P u s)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP)]
  calc
    _ ≤ P⁻¹*((P*‖u‖)*P) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hP.le)
    _ = P*‖u‖ := by field_simp

def primitiveLinear : LiftL2 P →ₗ[ℝ] LiftL2 P where
  toFun := kernelIntegral P
  map_add' := kernelIntegral_add P
  map_smul' := kernelIntegral_smul P

def primitive : LiftL2 P →L[ℝ] LiftL2 P :=
  (primitiveLinear P).mkContinuous P (kernelIntegral_norm P)

@[simp] theorem primitive_apply (u : LiftL2 P) : primitive P u = kernelIntegral P u := rfl

theorem primitive_norm : ‖primitive P‖ ≤ P :=
  ContinuousLinearMap.opNorm_le_bound _ (le_of_lt (Fact.out : 0 < P)) (kernelIntegral_norm P)

/-- The actual angular operator commutes with all spatial and angular translations. -/
theorem primitive_translation (a : LiftDomain P) (u : LiftL2 P) :
    primitive P (translation P a u) = translation P a (primitive P u) := by
  change P⁻¹ • (∫ s in (0 : ℝ)..P, kernelCurve P (translation P a u) s) =
    translation P a (P⁻¹ • (∫ s in (0 : ℝ)..P, kernelCurve P u s))
  rw [map_smul]
  change P⁻¹ • _ = P⁻¹ • (translation P a).toContinuousLinearMap _
  rw [← (translation P a).toContinuousLinearMap.intervalIntegral_comp_comm
    ((kernelCurve_continuous P u).intervalIntegrable 0 P)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change s • translation P (angleShift P s) (translation P a u) =
    translation P a (s • translation P (angleShift P s) u)
  rw [map_smul, translations_commute P (angleShift P s) a u]

/-- This same operator acts on every genuine Sobolev derivative coordinate. -/
def sobolevPrimitive (q : ℕ) : SobolevSpace P q →L[ℝ] SobolevSpace P q :=
  liftOperator P q (primitive P) (primitive_translation P)

theorem sobolevPrimitive_norm (q : ℕ) : ‖sobolevPrimitive P q‖ ≤ P :=
  (norm_liftOperator_le P q (primitive P) (primitive_translation P)).trans (primitive_norm P)

end EulerCylinderAnglePrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The genuine scalar angular primitive on cylinder L²

A fixed unit scalar embedding and its norm-one projection transfer the
constructed vector primitive to scalar pressure. Its mixed-translation
commutation and fixed-Hq external-word bound have no radius loss.
-/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderConstantMap EulerParameterWordGevrey
open scoped ContDiff

def unitVector : Space := EuclideanSpace.single 0 1

theorem unitVector_norm : ‖unitVector‖ = 1 := by simp [unitVector]

def scalarEmbed : ℝ →L[ℝ] Space := toSpanSingleton ℝ unitVector
def scalarProject : Space →L[ℝ] ℝ := innerSL ℝ unitVector

theorem scalarEmbed_norm : ‖scalarEmbed‖ = 1 := by
  rw [scalarEmbed,norm_toSpanSingleton,unitVector_norm]

theorem scalarProject_norm : ‖scalarProject‖ = 1 := by
  rw [scalarProject,innerSL_apply_norm,unitVector_norm]

@[simp] theorem project_embed (r : ℝ) : scalarProject (scalarEmbed r) = r := by
  change ⟪unitVector,r • unitVector⟫_ℝ = r
  rw [inner_smul_right,real_inner_self_eq_norm_sq,unitVector_norm,one_pow,mul_one]

variable (period : ℝ) [Fact (0 < period)]

def embed : CylinderL2 period ℝ →L[ℝ] LiftL2 period := EulerCylinderConstantMap.map period scalarEmbed
def project : LiftL2 period →L[ℝ] CylinderL2 period ℝ := EulerCylinderConstantMap.map period scalarProject

theorem embed_norm : ‖embed period‖ ≤ 1 :=
  (map_norm period scalarEmbed).trans_eq scalarEmbed_norm

theorem project_norm : ‖project period‖ ≤ 1 :=
  (map_norm period scalarProject).trans_eq scalarProject_norm

def primitive : CylinderL2 period ℝ →L[ℝ] CylinderL2 period ℝ :=
  (project period).comp ((EulerCylinderAnglePrimitive.primitive period).comp (embed period))

theorem primitive_norm : ‖primitive period‖ ≤ period := by
  have hP : 0 < period := Fact.out
  apply opNorm_le_bound _ hP.le
  intro u
  change ‖project period (EulerCylinderAnglePrimitive.primitive period (embed period u))‖ ≤ period*‖u‖
  calc
    _ ≤ ‖EulerCylinderAnglePrimitive.primitive period (embed period u)‖ :=
      ((project period).le_opNorm _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (project_norm period) (norm_nonneg _))
    _ ≤ period*‖embed period u‖ := ((EulerCylinderAnglePrimitive.primitive period).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (EulerCylinderAnglePrimitive.primitive_norm period) (norm_nonneg _))
    _ ≤ period*‖u‖ := mul_le_mul_of_nonneg_left (((embed period).le_opNorm u).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (embed_norm period) (norm_nonneg u))) hP.le

/-- All mixed translations commute with the actual scalar primitive. -/
theorem primitive_translation (a : LiftTangent) (u : CylinderL2 period ℝ) :
    primitive period (translate period a u) = translate period a (primitive period u) := by
  change EulerCylinderConstantMap.map period scalarProject
      (EulerCylinderAnglePrimitive.primitive period (EulerCylinderConstantMap.map period scalarEmbed
        (translate period a u))) = _
  rw [map_translation]
  have hv : EulerCylinderAnglePrimitive.primitive period
      (translate period a (EulerCylinderConstantMap.map period scalarEmbed u)) =
      translate period a (EulerCylinderAnglePrimitive.primitive period (EulerCylinderConstantMap.map period scalarEmbed u)) :=
    EulerCylinderAnglePrimitive.primitive_translation period (coveringMap period a)
      (EulerCylinderConstantMap.map period scalarEmbed u)
  rw [hv,map_translation]
  rfl

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (CylinderL2 period ℝ) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 period ℝ) := inferInstance
private local instance : NormedAddCommGroup C(K,CylinderL2 period ℝ) := inferInstance
private local instance : NormedSpace ℝ C(K,CylinderL2 period ℝ) := inferInstance

def pathPrimitive : C(K,CylinderL2 period ℝ) →L[ℝ] C(K,CylinderL2 period ℝ) :=
  (primitive period).compLeftContinuous ℝ K

theorem pathPrimitive_norm : ‖pathPrimitive (K := K) period‖ ≤ period := by
  have hP : 0 < period := Fact.out
  apply opNorm_le_bound _ hP.le
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg hP.le (norm_nonneg u))).2
  intro t
  exact ((primitive period).le_opNorm (u t)).trans
    ((mul_le_mul_of_nonneg_right (primitive_norm period) (norm_nonneg (u t))).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) hP.le))

omit [CompactSpace K] in
theorem pathPrimitive_translation (a : LiftTangent) (u : C(K,CylinderL2 period ℝ)) :
    pathPrimitive period (pathTranslate period a u) = pathTranslate period a (pathPrimitive period u) := by
  apply ContinuousMap.ext
  intro t
  exact primitive_translation period a (u t)

theorem pathPrimitive_orbit_contDiff (u : C(K,CylinderL2 period ℝ))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a u)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (pathPrimitive period u)) := by
  have he : (fun a : LiftTangent => pathTranslate period a (pathPrimitive period u)) =
      (fun a => pathPrimitive period (pathTranslate period a u)) :=
    funext (fun a => (pathPrimitive_translation period a u).symm)
  rw [he]
  exact (pathPrimitive period).contDiff.comp hu

theorem pathPrimitive_block_le {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)
    (u : C(K,CylinderL2 period ℝ)) (hu : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a u))
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b : LiftTangent => pathTranslate period b (pathPrimitive period u)) n a ≤
      period*block directions q (fun b : LiftTangent => pathTranslate period b u) n a := by
  have he : (fun b : LiftTangent => pathTranslate period b (pathPrimitive period u)) =
      (fun b => pathPrimitive period (pathTranslate period b u)) :=
    funext (fun b => (pathPrimitive_translation period b u).symm)
  rw [he]
  exact (block_comp_clm_le (P := LiftTangent) (E := C(K,CylinderL2 period ℝ))
    (F := C(K,CylinderL2 period ℝ)) directions q (pathPrimitive (K := K) period)
    (fun b : LiftTangent => pathTranslate period b u) hu n a).trans
    (mul_le_mul_of_nonneg_right (pathPrimitive_norm (K := K) period)
      (block_nonneg directions q (fun b : LiftTangent => pathTranslate period b u) n a))

end EulerCylinderScalarPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! Smooth parameter dependence of an actual integral over a compact interval. -/

noncomputable section

universe u

namespace EulerCompactParameterIntegral

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology Interval

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def parameterDerivative (F : X × ℝ → E) (p : X × ℝ) : X →L[ℝ] E :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X ℝ)

omit [ProperSpace X] [CompleteSpace E] in
theorem parameterDerivative_contDiff (F : X × ℝ → E) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (parameterDerivative F) :=
  (contDiff_infty_iff_fderiv.mp hF).2.clm_comp contDiff_const

omit [CompleteSpace E] in
theorem integral_hasFDerivAt (a b : ℝ) (hab : a ≤ b) (F : X × ℝ → E)
    (hF : ContDiff ℝ ∞ F) (x : X) :
    HasFDerivAt (fun y => ∫ t in a..b, F (y,t))
      (∫ t in a..b, parameterDerivative F (x,t)) x := by
  have hd : Continuous (parameterDerivative F) := (parameterDerivative_contDiff F hF).continuous
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod isCompact_Icc).exists_bound_of_continuousOn
    hd.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s := ball x 1) (F' := fun y t => parameterDerivative F (y,t))
    (bound := fun _ => C) (ball_mem_nhds x (by norm_num))
  · exact Eventually.of_forall fun y =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  · exact (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (Ι a b))] with t ht
    intro y hy
    rw [uIoc_of_le hab] at ht
    exact hC (y,t) ⟨ball_subset_closedBall hy, ht.1.le, ht.2⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t y _ => by
      have hin : HasFDerivAt (fun v : X => (v,t)) (ContinuousLinearMap.inl ℝ X ℝ) y :=
        (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) t y)
      exact ((hF.differentiable (by simp)) (y,t)).hasFDerivAt.comp y hin

theorem integral_contDiff_finite (n : ℕ) (a b : ℝ) (hab : a ≤ b)
    (F : X × ℝ → E) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ n (fun y => ∫ t in a..b, F (y,t)) := by
  induction n generalizing E with
  | zero =>
      change ContDiff ℝ 0 _
      rw [contDiff_zero]
      have hi := continuous_parametric_integral_of_continuous
        (μ := volume) (f := fun y t => F (y,t)) hF.continuous
        (isCompact_Icc : IsCompact (Icc a b))
      simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc] using hi
  | succ n ih =>
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨fun y => ∫ t in a..b, parameterDerivative F (y,t), ?_, ?_⟩
      · exact ih (parameterDerivative F) (parameterDerivative_contDiff F hF)
      · exact integral_hasFDerivAt a b hab F hF

theorem integral_contDiff (a b : ℝ) (hab : a ≤ b) (F : X × ℝ → E)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun y => ∫ t in a..b, F (y,t)) :=
  contDiff_infty.mpr fun n => integral_contDiff_finite n a b hab F hF

end EulerCompactParameterIntegral
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual angular primitive is jointly smooth in spatial labels and angle. -/

noncomputable section

universe u

namespace EulerAngleMeanZeroPrimitive

open Set MeasureTheory EulerCompactParameterIntegral
open scoped ContDiff

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem rawPrimitive_fixed_interval (f : ℝ → E) (θ : ℝ) :
    rawPrimitive f θ = θ • (∫ s in (0 : ℝ)..1, f (θ*s)) := by
  simpa only [rawPrimitive, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f θ).symm

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

theorem rawPrimitive_joint_contDiff (F : X × ℝ → E) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : X × ℝ => rawPrimitive (fun θ => F (p.1,θ)) p.2) := by
  have hG : ContDiff ℝ ∞ (fun z : (X × ℝ) × ℝ => F (z.1.1,z.1.2*z.2)) :=
    hF.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))
  have hi := integral_contDiff 0 1 zero_le_one _ hG
  simpa only [rawPrimitive_fixed_interval, Pi.smul_def'] using contDiff_snd.smul hi

theorem primitive_joint_contDiff (P : ℝ) (hP : 0 ≤ P) (F : X × ℝ → E)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : X × ℝ => primitive P (fun θ => F (p.1,θ)) p.2) := by
  have hr := rawPrimitive_joint_contDiff F hF
  have hm := integral_contDiff 0 P hP _ hr
  exact hr.sub (contDiff_const.smul (hm.comp contDiff_fst))

section Continuous

variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] [LocallyCompactSpace Y]

omit [CompleteSpace E] in
theorem rawPrimitive_joint_continuous (F : Y × ℝ → E) (hF : Continuous F) :
    Continuous (fun p : Y × ℝ => rawPrimitive (fun θ => F (p.1,θ)) p.2) := by
  have hG : Continuous (fun z : (Y × ℝ) × ℝ => F (z.1.1,z.1.2*z.2)) :=
    hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.mul continuous_snd))
  have hi := continuous_parametric_integral_of_continuous
    (μ := volume) (f := fun p : Y × ℝ => fun s : ℝ => F (p.1,p.2*s)) hG
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  have hi' : Continuous (fun p : Y × ℝ => ∫ s in (0 : ℝ)..1, F (p.1,p.2*s)) := by
    simpa only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      integral_Icc_eq_integral_Ioc] using hi
  simpa only [rawPrimitive_fixed_interval, Pi.smul_def'] using continuous_snd.smul hi'

omit [CompleteSpace E] in
theorem primitive_joint_continuous (P : ℝ) (hP : 0 ≤ P) (F : Y × ℝ → E)
    (hF : Continuous F) :
    Continuous (fun p : Y × ℝ => primitive P (fun θ => F (p.1,θ)) p.2) := by
  have hr := rawPrimitive_joint_continuous F hF
  have hm := continuous_parametric_integral_of_continuous
    (μ := volume) (f := fun y : Y => fun s : ℝ => rawPrimitive (fun θ => F (y,θ)) s)
    hr (isCompact_Icc : IsCompact (Icc (0 : ℝ) P))
  have hm' : Continuous (fun y : Y => ∫ s in (0 : ℝ)..P, rawPrimitive (fun θ => F (y,θ)) s) := by
    simpa only [intervalIntegral.integral_of_le hP, integral_Icc_eq_integral_Ioc] using hm
  exact hr.sub (continuous_const.smul (hm'.comp continuous_fst))

end Continuous
end EulerAngleMeanZeroPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal periodic scalar pressure primitive, with actual smoothness and normalization. -/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] (f : LiftDomain P → ℝ) (hf : Continuous f)
  (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0)

omit [Fact (0 < P)] in
theorem scalarAngle_periodic (y : Space) : Function.Periodic (fun s : ℝ => f (y,(s : AddCircle P))) P := by
  intro s
  change f (y,((s+P : ℝ) : AddCircle P)) = f (y,(s : AddCircle P))
  rw [AddCircle.coe_add_period]

/-- The normalized integral descended to the actual periodic cylinder. -/
def classicalPrimitive (x : LiftDomain P) : ℝ :=
  (EulerAngleMeanZeroPrimitive.primitive_periodic P (fun s => f (x.1,(s : AddCircle P)))
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P)))
    (scalarAngle_periodic P f x.1) (hmean x.1)).lift x.2

omit [Fact (0 < P)] in
theorem classicalPrimitive_cover (y : Space) (θ : ℝ) :
    classicalPrimitive P f hf hmean (y,(θ : AddCircle P)) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => f (y,(s : AddCircle P))) θ :=
  Function.Periodic.lift_coe _ θ

omit [Fact (0 < P)] in
/-- The literal angular derivative is the original scalar field. -/
theorem classicalPrimitive_angle (y : Space) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => classicalPrimitive P f hf hmean (y,(s : AddCircle P)))
      (f (y,(θ : AddCircle P))) θ := by
  have he : (fun s : ℝ => classicalPrimitive P f hf hmean (y,(s : AddCircle P))) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => f (y,(s : AddCircle P))) :=
    funext (classicalPrimitive_cover P f hf hmean y)
  rw [he]
  exact EulerAngleMeanZeroPrimitive.primitive_hasDerivAt P _
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))) θ

theorem classicalPrimitive_mean_zero (y : Space) :
    (∫ θ in (0 : ℝ)..P, classicalPrimitive P f hf hmean (y,(θ : AddCircle P))) = 0 := by
  simp_rw [classicalPrimitive_cover]
  exact EulerAngleMeanZeroPrimitive.primitive_mean_zero P (ne_of_gt (Fact.out : 0 < P)) _
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P)))

/-- The actual normalized integral is smooth in all cylinder variables. -/
theorem classicalPrimitive_smooth
    (hfs : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (classicalPrimitive P f hf hmean) x) := by
  let F : Space × ℝ → ℝ := localFieldLift P f 0
  have hF : ContDiff ℝ ∞ F := hfs 0
  have hq := EulerAngleMeanZeroPrimitive.primitive_joint_contDiff P (le_of_lt (Fact.out : 0 < P)) F hF
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective x.2
  have hx : x = coveringMap P (x.1,θ) := by
    apply Prod.ext
    · rfl
    · exact hθ.symm
  rw [hx,localFieldLift_cover]
  have he : localFieldLift P (classicalPrimitive P f hf hmean) 0 =
      fun z : LiftTangent => EulerAngleMeanZeroPrimitive.primitive P (fun s => F (z.1,s)) z.2 := by
    funext z
    simp only [localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add,classicalPrimitive_cover,F]
  rw [he]
  exact hq.comp (contDiff_const.add contDiff_id)

theorem classicalPrimitive_continuous
    (hfs : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) :
    Continuous (classicalPrimitive P f hf hmean) :=
  smoothField_continuous P _ (classicalPrimitive_smooth P f hf hmean hfs)

omit [Fact (0 < P)] in
/-- Angular integration does not spread spatial support. -/
theorem classicalPrimitive_zero (y : Space) (hy : ∀ θ : AddCircle P, f (y,θ) = 0) (θ : AddCircle P) :
    classicalPrimitive P f hf hmean (y,θ) = 0 := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [classicalPrimitive_cover]
  have he : (fun r : ℝ => f (y,(r : AddCircle P))) = fun _ => 0 := funext (fun r => hy r)
  simp only [he,EulerAngleMeanZeroPrimitive.primitive,EulerAngleMeanZeroPrimitive.rawPrimitive,
    intervalIntegral.integral_zero,smul_zero,sub_zero]

end EulerCylinderScalarPrimitive
end
end EulerChunkUnit


