-- Prove2me | Definitions.hex_c3.hex_f4.Def_EulerChunk3641_009
-- name    : EulerChunk3641_009
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T07:15:22.320476+00:00
-- url     : https://prove2.me/theorems/c3f4ae80-f0d2-5302-859c-b94785b540ba
-- title:
--   Euler blowup chunk 009 (#3641)
-- statement:
--   Chunk 009 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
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

section EulerChunkUnit

/-!
# Actual composition and adjoint calculus on continuous paths

The pointwise operator operations are built from bounded maps in the uniform
norm. Their regularity and factorial bounds are consequently genuine
derivative statements in that norm.
-/

noncomputable section

namespace EulerContinuousPathComposition

open ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousPathCalculus
  EulerTransverseGramInverse EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section Normed

variable {U E F : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup ((U →L[ℝ] E) →L[ℝ] U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ ((U →L[ℝ] E) →L[ℝ] U →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K,E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K,E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K,U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(K,U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(K,U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K,U →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K,(U →L[ℝ] E) →L[ℝ] U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K,(U →L[ℝ] E) →L[ℝ] U →L[ℝ] F) := inferInstance

/-- A fixed bounded map acts pointwise on continuous paths with the same norm bound. -/
theorem postcomposition_norm (A : E →L[ℝ] F) :
    ‖A.compLeftContinuous ℝ K‖ ≤ ‖A‖ := by
  apply opNorm_le_bound _ (norm_nonneg A)
  intro p
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg p))).2
  intro t
  exact (A.le_opNorm (p t)).trans
    (mul_le_mul_of_nonneg_left (p.norm_coe_le_norm t) (norm_nonneg A))

/-- Lift the actual operator composition bilinear map to the coefficient path. -/
def compositionLift : C(K,E →L[ℝ] F) →L[ℝ] C(K,(U →L[ℝ] E) →L[ℝ] U →L[ℝ] F) :=
  (compL ℝ U E F).compLeftContinuous ℝ K

include U E F in
theorem compositionLift_norm : ‖compositionLift (K := K) (U := U) (E := E) (F := F)‖ ≤ 1 :=
  (postcomposition_norm (K := K) (compL ℝ U E F)).trans (norm_compL_le ℝ U E F)

/-- Literal pointwise composition of two continuous coefficient paths. -/
def compose (A : C(K,E →L[ℝ] F)) (B : C(K,U →L[ℝ] E)) : C(K,U →L[ℝ] F) :=
  multiplier (compositionLift A) B

@[simp] theorem compose_apply (A : C(K,E →L[ℝ] F)) (B : C(K,U →L[ℝ] E)) (t : K) :
    compose A B t = (A t).comp (B t) := rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Actual uniform-norm smoothness of pointwise composition. -/
theorem contDiff_compose (A : P → C(K,E →L[ℝ] F)) (B : P → C(K,U →L[ℝ] E))
    {n : ℕ∞ω} (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun x => compose (A x) (B x)) := by
  have hLift : ContDiff ℝ n (fun x => compositionLift (U := U) (A x)) :=
    ContDiff.comp (g := compositionLift (K := K) (U := U) (E := E) (F := F)) (f := A)
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
        (E := C(K,E →L[ℝ] F)) (F := C(K,(U →L[ℝ] E) →L[ℝ] U →L[ℝ] F))
        (compositionLift (K := K) (U := U) (E := E) (F := F))) hA
  exact contDiff_apply (fun x => compositionLift (U := U) (A x)) B hLift hB

/-- Pointwise composition has the same fixed factorial product constant. -/
theorem compose_bound (A : P → C(K,E →L[ℝ] F)) (B : P → C(K,U →L[ℝ] E))
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (c d : ℕ)
    (hbA : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant R c n)
    (hbB : ∀ n x, ‖iteratedFDeriv ℝ n B x‖ ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => compose (A y) (B y)) x‖ ≤
      (3*C*D)*majorant R (c+d) n := by
  have hLift : ContDiff ℝ ∞ (fun x => compositionLift (U := U) (A x)) :=
    ContDiff.comp (g := compositionLift (K := K) (U := U) (E := E) (F := F)) (f := A)
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
        (E := C(K,E →L[ℝ] F)) (F := C(K,(U →L[ℝ] E) →L[ℝ] U →L[ℝ] F))
        (compositionLift (K := K) (U := U) (E := E) (F := F))) hA
  have hbLift := contraction_bound (compositionLift (K := K) (U := U) (E := E) (F := F))
    compositionLift_norm A hA R C hR hC c hbA
  exact apply_bound (fun y => compositionLift (U := U) (A y)) B hLift hB
    R C D hR hC hD c d hbLift hbB n x

end Normed

section Hilbert

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup C(K,U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(K,U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(K,E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ C(K,E →L[ℝ] U) := inferInstance

/-- Actual adjoint at every parameter in the compact path domain. -/
def adjointMap : C(K,U →L[ℝ] E) →L[ℝ] C(K,E →L[ℝ] U) :=
  (realAdjoint (U := U) (E := E)).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem adjointMap_apply (A : C(K,U →L[ℝ] E)) (t : K) :
    adjointMap A t = (A t).adjoint := rfl

theorem adjointMap_norm : ‖adjointMap (K := K) (U := U) (E := E)‖ ≤ 1 := by
  apply (postcomposition_norm (K := K) (realAdjoint (U := U) (E := E))).trans
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖A.adjoint‖ ≤ (1 : ℝ)*‖A‖
  simp only [LinearIsometryEquiv.norm_map, one_mul, le_refl]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem contDiff_adjoint (A : P → C(K,U →L[ℝ] E)) {n : ℕ∞ω} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x => adjointMap (A x)) :=
  ContDiff.comp (g := adjointMap (K := K) (U := U) (E := E)) (f := A)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(K,U →L[ℝ] E)) (F := C(K,E →L[ℝ] U))
      (adjointMap (K := K) (U := U) (E := E))) hA

theorem adjoint_bound (A : P → C(K,U →L[ℝ] E)) (hA : ContDiff ℝ ∞ A)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant R d n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => adjointMap (A y)) x‖ ≤ C*majorant R d n :=
  contraction_bound (adjointMap (K := K) (U := U) (E := E)) adjointMap_norm A hA R C hR hC d hb n x

end Hilbert

end EulerContinuousPathComposition
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual nonlinear products of smooth continuous cylinder paths

The existing complete H6 multiplication constructs the product. Its real
mixed translation orbit is smooth because each input has a smooth H6 orbit.
The output representative is the literal pointwise product at every point.
-/

noncomputable section

namespace EulerCylinderPathProduct

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolevSpace EulerCylinderSmoothOrbit EulerLpCylinderTranslation
  EulerSobolevL2Product EulerContinuousPathCalculus EulerContinuousTimeIntegral
  EulerContinuousPathComposition EulerMetricTransport
open scoped ContDiff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section Bilinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private local instance : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
private local instance : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
private local instance : NormedAddCommGroup C(K,E) := inferInstance
private local instance : NormedSpace ℝ C(K,E) := inferInstance
private local instance : NormedAddCommGroup C(K,F) := inferInstance
private local instance : NormedSpace ℝ C(K,F) := inferInstance
private local instance : NormedAddCommGroup C(K,G) := inferInstance
private local instance : NormedSpace ℝ C(K,G) := inferInstance
private local instance : NormedAddCommGroup (C(K,F) →L[ℝ] C(K,G)) := inferInstance
private local instance : NormedSpace ℝ (C(K,F) →L[ℝ] C(K,G)) := inferInstance

/-- A genuine bounded bilinear map acts pointwise on continuous paths. -/
def pathBilinear (B : E →L[ℝ] F →L[ℝ] G) : C(K,E) →L[ℝ] C(K,F) →L[ℝ] C(K,G) :=
  coefficientMap.comp (B.compLeftContinuous ℝ K)

@[simp] theorem pathBilinear_apply (B : E →L[ℝ] F →L[ℝ] G)
    (p : C(K,E)) (q : C(K,F)) (t : K) : pathBilinear B p q t = B (p t) (q t) := rfl

theorem pathBilinear_norm (B : E →L[ℝ] F →L[ℝ] G) :
    ‖pathBilinear (K := K) B‖ ≤ ‖B‖ :=
  (opNorm_comp_le _ _).trans ((mul_le_mul coefficientMap_norm (postcomposition_norm B)
    (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))

theorem contDiff_pathBilinear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : E →L[ℝ] F →L[ℝ] G) (f : X → C(K,E)) (g : X → C(K,F))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => pathBilinear B (f x) (g x)) :=
  ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K,E)) (F := C(K,F) →L[ℝ] C(K,G)) (pathBilinear (K := K) B)).comp hf).clm_apply hg

end Bilinear

variable (P : ℝ) [Fact (0 < P)] (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
  (p q : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))

/-- The actual continuous L² product, constructed in the complete H6 algebra. -/
def scalarProductPath : C(K,LiftL2 P) :=
  (valueOperator P 6).compLeftContinuous ℝ K
    (pathBilinear (productHqBilinear P (by norm_num : 6 ≤ 6) L hL)
      (sobolevPath P 6 p hp) (sobolevPath P 6 q hq))

theorem scalarProductPath_apply (t : K) :
    scalarProductPath P L hL p q hp hq t = scalarProduct P (by norm_num : 3 ≤ 6) L
      (sobolevPath P 6 p hp t) (q t) := by
  change value P (productHq P (by norm_num : 6 ≤ 6) L hL
    (sobolevPath P 6 p hp t) (sobolevPath P 6 q hq t)) = _
  rw [productHq_value, sobolevPath_value]

theorem scalarProductPath_orbit_formula (a : LiftTangent) :
    pathTranslate P a (scalarProductPath P L hL p q hp hq) =
      (valueOperator P 6).compLeftContinuous ℝ K
        (pathBilinear (productHqBilinear P (by norm_num : 6 ≤ 6) L hL)
          (sobolevOrbit P 6 p hp a) (sobolevOrbit P 6 q hq a)) := by
  apply ContinuousMap.ext
  intro t
  change translate P a (scalarProductPath P L hL p q hp hq t) =
    value P (productHq P (by norm_num : 6 ≤ 6) L hL
      (sobolevOrbit P 6 p hp a t) (sobolevOrbit P 6 q hq a t))
  rw [scalarProductPath_apply, productHq_value, sobolevOrbit_value]
  exact (scalarProduct_translation P (by norm_num : 3 ≤ 6) L (coveringMap P a)
    (sobolevPath P 6 p hp t) (q t)).symm

/-- Smoothness is for the actual output translation orbit, not an auxiliary family. -/
theorem scalarProductPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (scalarProductPath P L hL p q hp hq)) := by
  have he := funext (scalarProductPath_orbit_formula P L hL p q hp hq)
  rw [he]
  apply (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K,SobolevSpace P 6)) (F := C(K,LiftL2 P))
    ((valueOperator P 6).compLeftContinuous ℝ K)).comp
  exact contDiff_pathBilinear (productHqBilinear P (by norm_num : 6 ≤ 6) L hL)
    (sobolevOrbit P 6 p hp) (sobolevOrbit P 6 q hq)
    (sobolevOrbit_contDiff P 6 p hp) (sobolevOrbit_contDiff P 6 q hq)

theorem scalarProductPath_ae (t : K) :
    (scalarProductPath P L hL p q hp hq t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => L (pointField P p hp t x) • pointField P q hq t x := by
  rw [scalarProductPath_apply]
  filter_upwards [scalarProduct_ae P (by norm_num : 3 ≤ 6) L (sobolevPath P 6 p hp t) (q t),
    pointField_ae P p hp t, pointField_ae P q hq t] with x hs hp hq
  simpa only [sobolevPath_value, hp, hq] using hs

/-- The output smooth representative equals the literal nonlinear product everywhere. -/
theorem pointField_scalarProductPath (t : K) (x : LiftDomain P) :
    pointField P (scalarProductPath P L hL p q hp hq) (scalarProductPath_orbit P L hL p q hp hq) t x =
      L (pointField P p hp t x) • pointField P q hq t x := by
  have he := Measure.eq_of_ae_eq
    ((pointField_ae P _ (scalarProductPath_orbit P L hL p q hp hq) t).symm.trans
      (scalarProductPath_ae P L hL p q hp hq t))
    (smoothField_continuous P _ (pointField_smooth P _ _ t))
    ((L.continuous.comp (smoothField_continuous P _ (pointField_smooth P p hp t))).smul
      (smoothField_continuous P _ (pointField_smooth P q hq t)))
  exact congrFun he x

end EulerCylinderPathProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! Fixed bounded maps on actual cylinder L² classes and continuous paths. -/

noncomputable section

namespace EulerCylinderConstantMap

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerParameterWordGevrey
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def map (L : E →L[ℝ] F) : CylinderL2 period E →L[ℝ] CylinderL2 period F :=
  L.compLpL 2 (liftMeasure period)

theorem map_ae (L : E →L[ℝ] F) (u : CylinderL2 period E) :
    map period L u =ᵐ[liftMeasure period] fun x => L (u x) := L.coeFn_compLpL u

theorem map_norm (L : E →L[ℝ] F) : ‖map period L‖ ≤ ‖L‖ := L.norm_compLpL_le

theorem map_comp (L : F →L[ℝ] G) (M : E →L[ℝ] F) :
    map period (L.comp M) = (map period L).comp (map period M) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [map_ae period (L.comp M) u,map_ae period L (map period M u),map_ae period M u]
    with x hl hr hm
  exact hl.trans ((congrArg L hm).symm.trans hr.symm)

@[simp] theorem map_id : map period (ContinuousLinearMap.id ℝ E) =
    ContinuousLinearMap.id ℝ (CylinderL2 period E) := by
  apply ContinuousLinearMap.ext
  intro u
  exact Lp.ext (map_ae period (ContinuousLinearMap.id ℝ E) u)

theorem map_translation (L : E →L[ℝ] F) (a : LiftTangent) (u : CylinderL2 period E) :
    map period L (translate period a u) = translate period a (map period L u) := by
  apply Lp.ext
  filter_upwards [map_ae period L (translate period a u),translate_ae period a u,
    translate_ae period a (map period L u),
    (measurePreserving_translation period (coveringMap period a)).quasiMeasurePreserving.ae
      (map_ae period L u)] with x hl hu hr hm
  exact hl.trans ((congrArg L hu).trans (hm.symm.trans hr.symm))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def pathMap (L : E →L[ℝ] F) : C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F) :=
  (map period L).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem pathMap_apply (L : E →L[ℝ] F) (u : C(K,CylinderL2 period E)) (t : K) :
    pathMap period L u t = map period L (u t) := rfl

theorem pathMap_norm (L : E →L[ℝ] F) : ‖pathMap (K := K) period L‖ ≤ ‖L‖ := by
  apply opNorm_le_bound _ (norm_nonneg L)
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg u))).2
  intro t
  exact ((map period L).le_opNorm (u t)).trans
    ((mul_le_mul_of_nonneg_right (map_norm period L) (norm_nonneg (u t))).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) (norm_nonneg L)))

omit [CompactSpace K] in
theorem pathMap_translation (L : E →L[ℝ] F) (a : LiftTangent) (u : C(K,CylinderL2 period E)) :
    pathMap period L (pathTranslate period a u) = pathTranslate period a (pathMap period L u) := by
  apply ContinuousMap.ext
  intro t
  exact map_translation period L a (u t)

theorem pathMap_orbit_contDiff (L : E →L[ℝ] F) (u : C(K,CylinderL2 period E))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a u)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (pathMap period L u)) := by
  have he : (fun a : LiftTangent => pathTranslate period a (pathMap period L u)) =
      (fun a => pathMap period L (pathTranslate period a u)) :=
    funext (fun a => (pathMap_translation period L a u).symm)
  rw [he]
  exact (pathMap period L).contDiff.comp hu

end EulerCylinderConstantMap
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal bounded bilinear nonlinearities preserve smooth continuous cylinder L² paths. -/

noncomputable section

namespace EulerCylinderPathProduct

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolevSpace EulerCylinderSmoothOrbit EulerLpCylinderTranslation
  EulerCylinderConstantMap EulerMetricTransport
open scoped ContDiff

def component (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

theorem component_norm (i : Fin 3) : ‖component i‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  change ‖u i‖ ≤ (1 : ℝ)*‖u‖
  simpa only [one_mul] using PiLp.norm_apply_le u i

def basisVector (i : Fin 3) : Space := EuclideanSpace.single i 1

theorem sum_components (u : Space) : (∑ i : Fin 3, component i u • basisVector i) = u := by
  ext i
  simp [component, basisVector, Pi.single_apply, mul_ite]

theorem bilinear_components (B : Space →L[ℝ] Space →L[ℝ] Space) (u v : Space) :
    (∑ i : Fin 3, B (basisVector i) (component i u • v)) = B u v := by
  have h := congrArg (fun z : Space => B z v) (sum_components u)
  simpa only [map_sum, _root_.sum_apply, map_smul, smul_apply] using h

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (B : Space →L[ℝ] Space →L[ℝ] Space) (p q : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))

def bilinearTerm (i : Fin 3) : C(K,LiftL2 P) :=
  pathMap P (B (basisVector i))
    (scalarProductPath P (component i) (component_norm i) p q hp hq)

theorem bilinearTerm_orbit (i : Fin 3) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (bilinearTerm P B p q hp hq i)) :=
  pathMap_orbit_contDiff P (B (basisVector i)) _
    (scalarProductPath_orbit P (component i) (component_norm i) p q hp hq)

/-- An arbitrary fixed bilinear vector operation on the actual L² paths. -/
def bilinearProductPath : C(K,LiftL2 P) := ∑ i : Fin 3, bilinearTerm P B p q hp hq i

theorem bilinearProductPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (bilinearProductPath P B p q hp hq)) := by
  simp only [bilinearProductPath, map_sum]
  exact ContDiff.sum (fun i _ => bilinearTerm_orbit P B p q hp hq i)

theorem bilinearTerm_ae (i : Fin 3) (t : K) :
    (bilinearTerm P B p q hp hq i t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => B (basisVector i) (component i (pointField P p hp t x) • pointField P q hq t x) := by
  filter_upwards [map_ae P (B (basisVector i))
      (scalarProductPath P (component i) (component_norm i) p q hp hq t),
    scalarProductPath_ae P (component i) (component_norm i) p q hp hq t] with x hm hp
  exact hm.trans (congrArg (B (basisVector i)) hp)

theorem bilinearProductPath_ae (t : K) :
    (bilinearProductPath P B p q hp hq t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => B (pointField P p hp t x) (pointField P q hq t x) := by
  have ht : ∀ᶠ x in ae (liftMeasure P), ∀ i : Fin 3,
      bilinearTerm P B p q hp hq i t x =
        B (basisVector i) (component i (pointField P p hp t x) • pointField P q hq t x) :=
    Filter.eventually_all.mpr (fun i => bilinearTerm_ae P B p q hp hq i t)
  have hs := Lp.coeFn_fun_finsetSum (univ : Finset (Fin 3))
    (fun i => bilinearTerm P B p q hp hq i t)
  filter_upwards [hs,ht] with x hs ht
  change (∑ i : Fin 3, bilinearTerm P B p q hp hq i t) x = _
  rw [hs]
  exact (sum_congr rfl (fun i _ => ht i)).trans
    (bilinear_components B (pointField P p hp t x) (pointField P q hq t x))

/-- The reconstructed field agrees everywhere with the literal nonlinearity. -/
theorem pointField_bilinearProductPath (t : K) (x : LiftDomain P) :
    pointField P (bilinearProductPath P B p q hp hq)
      (bilinearProductPath_orbit P B p q hp hq) t x =
        B (pointField P p hp t x) (pointField P q hq t x) := by
  have he := Measure.eq_of_ae_eq
    ((pointField_ae P _ (bilinearProductPath_orbit P B p q hp hq) t).symm.trans
      (bilinearProductPath_ae P B p q hp hq t))
    (smoothField_continuous P _ (pointField_smooth P _ _ t))
    ((B.continuous.comp (smoothField_continuous P _ (pointField_smooth P p hp t))).clm_apply
      (smoothField_continuous P _ (pointField_smooth P q hq t)))
  exact congrFun he x

end EulerCylinderPathProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact shift gains and the final coarse factorial splitting for finite packets. -/

namespace EulerGevrey

theorem majorant_succ_identity (R : ℝ) (d n : ℕ) :
    majorant R (d+1) n=R*((n+d+1 : ℕ) : ℝ)^2*majorant R d n := by
  simp only [majorant, show n+(d+1)=n+d+1 by omega, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]
  ring

theorem majorant_mono_shift (R : ℝ) (hR : 1 ≤ R) (d D n : ℕ) (h : d ≤ D) :
    majorant R d n ≤ majorant R D n := by
  have hf : ((n+d).factorial : ℝ) ≤ ((n+D).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.add_le_add_left h n)
  have hs : ((n+d).factorial : ℝ)^2 ≤ ((n+D).factorial : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hf 2
  exact mul_le_mul (pow_le_pow_right₀ hR (Nat.add_le_add_left h n)) hs
    (sq_nonneg _) (pow_nonneg (by linarith) _)

/-- A single spare shift pays a linear number of grade terms at one fixed radius. -/
theorem linear_grade_cost_absorbed (C R : ℝ) (hC : 0 ≤ C) (hR : C ≤ R)
    (p d n : ℕ) (hd : 0 < d) (hpd : p ≤ d) :
    (C*(p : ℝ))*majorant R (d-1) n ≤ majorant R d n := by
  have hR0 : 0 ≤ R := hC.trans hR
  have hnd : (1 : ℝ) ≤ ((n+d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n+d by omega)
  have hpnd : (p : ℝ) ≤ ((n+d : ℕ) : ℝ) := by exact_mod_cast (show p ≤ n+d by omega)
  have hpsq : (p : ℝ) ≤ ((n+d : ℕ) : ℝ)^2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ ((n+d : ℕ) : ℝ) by positivity) (sub_nonneg.mpr hnd)]
  have hcost : C*(p : ℝ) ≤ R*((n+d : ℕ) : ℝ)^2 :=
    (mul_le_mul_of_nonneg_left hpsq hC).trans (mul_le_mul_of_nonneg_right hR (sq_nonneg _))
  calc
    _ ≤ (R*((n+d : ℕ) : ℝ)^2)*majorant R (d-1) n :=
      mul_le_mul_of_nonneg_right hcost (majorant_nonneg R hR0 _ _)
    _ = majorant R d n := by
      have h := majorant_succ_identity R (d-1) n
      rw [show d-1+1=d by omega, show n+(d-1)+1=n+d by omega] at h
      exact h.symm

theorem factorial_sum_split (n d : ℕ) :
    (n+d).factorial ≤ 2^(n+d)*n.factorial*d.factorial := by
  calc
    (n+d).factorial=(n+d).choose n*n.factorial*d.factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul_factorial_mul_factorial (show n ≤ n+d by omega)).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (n+d) n))

/-- Used once at the final coarse split, or for a fixed coefficient shift. -/
theorem majorant_coarse_split (R : ℝ) (hR : 0 ≤ R) (d n : ℕ) :
    majorant R d n ≤ ((4*R)^d*(d.factorial : ℝ)^2)*majorant (4*R) 0 n := by
  have hf : ((n+d).factorial : ℝ) ≤ (2 : ℝ)^(n+d)*(n.factorial : ℝ)*(d.factorial : ℝ) := by
    exact_mod_cast factorial_sum_split n d
  have hs := pow_le_pow_left₀ (show (0 : ℝ) ≤ ((n+d).factorial : ℝ) by positivity) hf 2
  have hpow : ((2 : ℝ)^(n+d))^2=(4 : ℝ)^(n+d) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  calc
    majorant R d n ≤ R^(n+d)*((2 : ℝ)^(n+d)*(n.factorial : ℝ)*(d.factorial : ℝ))^2 :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg hR _)
    _ = (4*R)^(n+d)*(n.factorial : ℝ)^2*(d.factorial : ℝ)^2 := by
      simp only [mul_pow, hpow]
      ring
    _ = _ := by
      simp only [majorant, Nat.add_zero, pow_add]
      ring

end EulerGevrey
end EulerChunkUnit

section EulerChunkUnit

/-!
# Absorbing a fixed Sobolev coefficient order once

The actual coefficient blocks are finite sums of ordinary coefficient jets.
Their alphabet count and fixed base derivative order enlarge only the
coefficient radius, once. No forcing or solution radius is changed.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset EulerGevrey
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The actual fixed-base block is the finite sum of the higher word levels. -/
theorem block_eq_sum_levels (directions : ι → P) (q : ℕ) (f : P → E)
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    block directions q f n x = ∑ k ∈ range (q+1), wordSum directions f (n+k) x := by
  induction n generalizing f with
  | zero => simp only [block_zero, baseSize, Nat.zero_add]
  | succ n ih =>
    rw [block_succ directions q f hf n x]
    simp_rw [ih _ (directional_contDiff directions f hf _)]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    simpa only [show n+1+k=n+k+1 by omega] using
      (wordSum_succ directions f hf (n+k) x).symm

/-- The enlarged radius is a property only of the coefficient alphabet. -/
def sobolevCoefficientRadius (ι : Type*) [Fintype ι] (Rc : ℝ) : ℝ :=
  4*(max 1 (Fintype.card ι : ℝ)*Rc)

/-- For fixed q this is a literal polynomial in the original coefficient
radius and amplitude, with numerical factorial coefficients. -/
def sobolevCoefficientAmplitude (ι : Type*) [Fintype ι] (q : ℕ) (Rc C : ℝ) : ℝ :=
  (2 : ℝ)^q*C*∑ k ∈ range (q+1), sobolevCoefficientRadius ι Rc^k*(k.factorial : ℝ)^2

theorem sobolevCoefficientRadius_nonneg (Rc : ℝ) (hRc : 0 ≤ Rc) :
    0 ≤ sobolevCoefficientRadius ι Rc := by
  unfold sobolevCoefficientRadius
  positivity

theorem sobolevCoefficientAmplitude_nonneg (q : ℕ) (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) :
    0 ≤ sobolevCoefficientAmplitude ι q Rc C := by
  have hr := sobolevCoefficientRadius_nonneg (ι := ι) Rc hRc
  unfold sobolevCoefficientAmplitude
  positivity

/-- All actual fixed-Sobolev coefficient blocks have an unshifted factorial
bound after a single coefficient-radius enlargement. -/
theorem coefficientBlock_of_tensor_bound (directions : ι → P)
    (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ) (A : P → E) (hA : ContDiff ℝ ∞ A)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hAb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant Rc 0 n) (n : ℕ) (x : P) :
    coefficientBlock directions q A n x ≤
      sobolevCoefficientAmplitude ι q Rc C*majorant (sobolevCoefficientRadius ι Rc) 0 n := by
  let r₀ : ℝ := max 1 (Fintype.card ι : ℝ)*Rc
  have hr₀ : 0 ≤ r₀ := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hRc
  have hk (k : ℕ) : wordSum directions A (n+k) x ≤
      C*(sobolevCoefficientRadius ι Rc^k*(k.factorial : ℝ)^2)*
        majorant (sobolevCoefficientRadius ι Rc) 0 n := by
    have hword := wordSum_gevrey directions hd A Rc C hRc hC 0 hAb (n+k) x
    have hword' : wordSum directions A (n+k) x ≤ C*majorant r₀ k n := by
      simpa only [majorant, Nat.add_zero, r₀] using hword
    have hs := mul_le_mul_of_nonneg_left (majorant_coarse_split r₀ hr₀ k n) hC
    exact hword'.trans (hs.trans_eq (by
      change C*((4*r₀)^k*(k.factorial : ℝ)^2*majorant (4*r₀) 0 n) =
        C*((4*r₀)^k*(k.factorial : ℝ)^2)*majorant (4*r₀) 0 n
      ring))
  change (2 : ℝ)^q*block directions q A n x ≤ _
  rw [block_eq_sum_levels directions q A hA n x]
  calc
    _ ≤ (2 : ℝ)^q*∑ k ∈ range (q+1),
        C*(sobolevCoefficientRadius ι Rc^k*(k.factorial : ℝ)^2)*
          majorant (sobolevCoefficientRadius ι Rc) 0 n :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => hk k)) (by positivity)
    _ = _ := by
      unfold sobolevCoefficientAmplitude
      rw [← sum_mul, ← mul_sum]
      ring

theorem baseSize_le_coefficientBlock_zero (directions : ι → P) (q : ℕ) (A : P → E) (x : P) :
    baseSize directions q A x ≤ coefficientBlock directions q A 0 x := by
  change _ ≤ (2 : ℝ)^q*block directions q A 0 x
  rw [block_zero]
  have hp : (1 : ℝ) ≤ (2 : ℝ)^q := one_le_pow₀ (by norm_num)
  exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hp (baseSize_nonneg directions q A x))

theorem baseSize_of_tensor_bound (directions : ι → P)
    (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ) (A : P → E) (hA : ContDiff ℝ ∞ A)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hAb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant Rc 0 n) (x : P) :
    baseSize directions q A x ≤ sobolevCoefficientAmplitude ι q Rc C := by
  have h := (baseSize_le_coefficientBlock_zero directions q A x).trans
    (coefficientBlock_of_tensor_bound directions hd q A hA Rc C hRc hC hAb 0 x)
  simpa only [majorant, Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using h

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! The finite sum of nested genuine derivative words is the corresponding longer word sum. -/

noncomputable section

namespace EulerParameterWordGevrey

open Finset
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem sum_wordSum_wordDerivative (directions : ι → P) (f : P → E)
    (hf : ContDiff ℝ ∞ f) (k n : ℕ) (x : P) :
    (∑ w : Fin k → ι, wordSum directions (wordDerivative directions f w) n x) =
      wordSum directions f (k+n) x := by
  induction k generalizing f with
  | zero =>
    have he (w : Fin 0 → ι) : wordDerivative directions f w = f :=
      funext (wordDerivative_zero directions f w)
    simp only [he, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
      one_smul, Nat.zero_add]
  | succ k ih =>
    rw [sum_words_snoc]
    have he (i : ι) (w : Fin k → ι) :
        wordDerivative directions f (Fin.snoc w i) =
          wordDerivative directions (directional directions f i) w :=
      funext (wordDerivative_snoc directions f hf w i)
    simp_rw [he, ih _ (directional_contDiff directions f hf _)]
    simpa only [show k+1+n=k+n+1 by omega] using (wordSum_succ directions f hf (k+n) x).symm

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Fixed Sobolev path norms and actual external word sums

The finite Sobolev array gives equivalent norms with constants depending
only on its fixed order. No tensor norm conversion or external-order
alphabet factor enters either comparison.
-/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolevSpace EulerLpCylinderTranslation EulerParameterWordGevrey
  EulerCylinderSobolev
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]

def pathWordOperator {q : ℕ} (w : SobolevWord q) :
    C(K,SobolevSpace P q) →L[ℝ] C(K,LiftL2 P) :=
  (wordOperator P w).compLeftContinuous ℝ K

theorem pathWordOperator_norm_le {q : ℕ} (w : SobolevWord q) (u : C(K,SobolevSpace P q)) :
    ‖pathWordOperator P w u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  intro t
  exact (word_norm_le P (u t) w).trans (u.norm_coe_le_norm t)

theorem path_norm_le_sum_words {q : ℕ} (u : C(K,SobolevSpace P q)) :
    ‖u‖ ≤ ∑ w : SobolevWord q, ‖pathWordOperator P w u‖ := by
  apply (ContinuousMap.norm_le _ (sum_nonneg (fun _ _ => norm_nonneg _))).mpr
  intro t
  apply (norm_le_sumNorm P (u t)).trans
  exact sum_le_sum (fun w _ => (pathWordOperator P w u).norm_coe_le_norm t)

variable (q : ℕ) (p : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

theorem pathWordOperator_sobolevOrbit (w : SobolevWord q) :
    pathWordOperator P w ∘ sobolevOrbit P q p hp =
      wordDerivative standardDirection (fun a : LiftTangent => pathTranslate P a p) w.2 := by
  funext a
  apply ContinuousMap.ext
  intro t
  exact sobolevOrbit_coordinate P q p hp a t w

theorem sobolevOrbit_word_coordinate {n : ℕ} (v : Fin n → Fin 4)
    (w : SobolevWord q) (a : LiftTangent) :
    pathWordOperator P w (wordDerivative standardDirection (sobolevOrbit P q p hp) v a) =
      wordDerivative standardDirection
        (wordDerivative standardDirection (fun b : LiftTangent => pathTranslate P b p) w.2) v a := by
  have h := wordDerivative_comp_clm standardDirection (pathWordOperator P w)
    (sobolevOrbit P q p hp) (sobolevOrbit_contDiff P q p hp) v a
  rw [pathWordOperator_sobolevOrbit P q p hp w] at h
  exact h.symm

include hp in
theorem sum_sobolev_word_levels (n : ℕ) (a : LiftTangent) :
    (∑ w : SobolevWord q,
      wordSum standardDirection
        (wordDerivative standardDirection (fun b : LiftTangent => pathTranslate P b p) w.2) n a) =
      block standardDirection q (fun b : LiftTangent => pathTranslate P b p) n a := by
  simp only [Fintype.sum_sigma]
  simp_rw [sum_wordSum_wordDerivative standardDirection _ hp]
  rw [block_eq_sum_levels standardDirection q _ hp]
  rw [← Fin.sum_univ_eq_sum_range (fun k =>
    wordSum standardDirection (fun b : LiftTangent => pathTranslate P b p) (n+k) a) (q+1)]
  exact sum_congr rfl (fun k _ => by rw [Nat.add_comm k.val n])

/-- Promotion to the actual Hq path norm costs no external-order factor. -/
theorem sobolevOrbit_wordSum_le_block (n : ℕ) (a : LiftTangent) :
    wordSum standardDirection (sobolevOrbit P q p hp) n a ≤
      block standardDirection q (fun b : LiftTangent => pathTranslate P b p) n a := by
  rw [← sum_sobolev_word_levels P q p hp n a]
  unfold wordSum
  calc
    _ ≤ ∑ v : Fin n → Fin 4, ∑ w : SobolevWord q,
        ‖pathWordOperator P w (wordDerivative standardDirection (sobolevOrbit P q p hp) v a)‖ :=
      sum_le_sum (fun v _ => path_norm_le_sum_words P _)
    _ = _ := by
      rw [sum_comm]
      simp_rw [sobolevOrbit_word_coordinate P q p hp]

/-- Returning to the source derivative sum costs only the fixed Hq array size. -/
theorem block_le_card_sobolevOrbit_wordSum (n : ℕ) (a : LiftTangent) :
    block standardDirection q (fun b : LiftTangent => pathTranslate P b p) n a ≤
      (Fintype.card (SobolevWord q) : ℝ)*wordSum standardDirection (sobolevOrbit P q p hp) n a := by
  rw [← sum_sobolev_word_levels P q p hp n a]
  calc
    _ ≤ ∑ _w : SobolevWord q, wordSum standardDirection (sobolevOrbit P q p hp) n a := by
      apply sum_le_sum
      intro w _
      unfold wordSum
      apply sum_le_sum
      intro v _
      rw [← sobolevOrbit_word_coordinate P q p hp v w a]
      exact pathWordOperator_norm_le P w _
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Same-radius fixed-H6 estimates for actual cylinder products

The product is the literal pointwise product already constructed in H6.
Both input word sums pass directly through the bilinear Leibniz formula.
The only norm equivalence constant is the fixed size of the H6 array.
-/

noncomputable section

namespace EulerCylinderPathProduct

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolevSpace EulerCylinderSmoothOrbit EulerLpCylinderTranslation
  EulerSobolevL2Product EulerParameterWordGevrey EulerCylinderSobolev
  EulerJetProductBounds EulerGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (C(K,SobolevSpace P 6)) := inferInstance
private local instance : NormedSpace ℝ (C(K,SobolevSpace P 6)) := inferInstance
private local instance : NormedAddCommGroup (C(K,SobolevSpace P 6) →L[ℝ] C(K,SobolevSpace P 6)) := inferInstance
private local instance : NormedSpace ℝ (C(K,SobolevSpace P 6) →L[ℝ] C(K,SobolevSpace P 6)) := inferInstance

variable (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (p q : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))

theorem scalarProductPath_sobolevOrbit (a : LiftTangent) :
    sobolevOrbit P 6 (scalarProductPath P L hL p q hp hq)
        (scalarProductPath_orbit P L hL p q hp hq) a =
      pathBilinear (productHqBilinear P (by norm_num : 6 ≤ 6) L hL)
        (sobolevOrbit P 6 p hp a) (sobolevOrbit P 6 q hq a) := by
  apply ContinuousMap.ext
  intro t
  apply value_injective P
  exact (sobolevOrbit_value P 6 (scalarProductPath P L hL p q hp hq)
    (scalarProductPath_orbit P L hL p q hp hq) a t).trans
      (congrArg (fun u : C(K,LiftL2 P) => u t)
        (scalarProductPath_orbit_formula P L hL p q hp hq a))

/-- A numerical fixed-order constant, independent of external derivative order and grade. -/
def productBlockConstant : ℝ :=
  (Fintype.card (SobolevWord 6) : ℝ)*sobolevProductConstant P 6

theorem productBlockConstant_nonneg : 0 ≤ productBlockConstant P :=
  mul_nonneg (Nat.cast_nonneg _) (sobolevProductConstant_nonneg P 6)

theorem productH6PathBilinear_norm :
    ‖pathBilinear (K := K) (productHqBilinear P (by norm_num : 6 ≤ 6) L hL)‖ ≤
      sobolevProductConstant P 6 := by
  apply (pathBilinear_norm _).trans
  exact opNorm_le_bound _ (sobolevProductConstant_nonneg P 6)
    (productHqRight_norm P (by norm_num : 6 ≤ 6) L hL)

/-- Actual external word blocks of the genuine product obey the H6 algebra convolution. -/
theorem scalarProductPath_block_bound (n : ℕ) (a : LiftTangent) :
    block standardDirection 6
      (fun b : LiftTangent => pathTranslate P b (scalarProductPath P L hL p q hp hq)) n a ≤
      productBlockConstant P * leibnizConvolution
        (fun k => block standardDirection 6 (fun b : LiftTangent => pathTranslate P b p) k a)
        (fun k => block standardDirection 6 (fun b : LiftTangent => pathTranslate P b q) k a) n := by
  let B := pathBilinear (K := K) (productHqBilinear P (by norm_num : 6 ≤ 6) L hL)
  have he := funext (scalarProductPath_sobolevOrbit P L hL p q hp hq)
  have hc : leibnizConvolution
      (fun k => wordSum standardDirection (sobolevOrbit P 6 p hp) k a)
      (fun k => wordSum standardDirection (sobolevOrbit P 6 q hq) k a) n ≤
      leibnizConvolution
        (fun k => block standardDirection 6 (fun b : LiftTangent => pathTranslate P b p) k a)
        (fun k => block standardDirection 6 (fun b : LiftTangent => pathTranslate P b q) k a) n := by
    unfold leibnizConvolution
    apply sum_le_sum
    intro k _
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (sobolevOrbit_wordSum_le_block P 6 p hp k a) (Nat.cast_nonneg _))
      (sobolevOrbit_wordSum_le_block P 6 q hq (n-k) a)
      (wordSum_nonneg _ _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (block_nonneg _ _ _ _ _))
  have hn : 0 ≤ leibnizConvolution
      (fun k => wordSum standardDirection (sobolevOrbit P 6 p hp) k a)
      (fun k => wordSum standardDirection (sobolevOrbit P 6 q hq) k a) n :=
    sum_nonneg (fun k _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (wordSum_nonneg _ _ _ _)) (wordSum_nonneg _ _ _ _))
  have hprod := wordSum_bilinear_le standardDirection B
    (sobolevOrbit P 6 p hp) (sobolevOrbit P 6 q hq)
    (sobolevOrbit_contDiff P 6 p hp) (sobolevOrbit_contDiff P 6 q hq) n a
  have hb := hprod.trans (mul_le_mul (productH6PathBilinear_norm (K := K) P L hL)
    hc hn (sobolevProductConstant_nonneg P 6))
  have h := block_le_card_sobolevOrbit_wordSum P 6
    (scalarProductPath P L hL p q hp hq) (scalarProductPath_orbit P L hL p q hp hq) n a
  rw [he] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq
    (by unfold productBlockConstant; ring))

/-- The actual product retains the input radius and adds only the two factorial shifts. -/
theorem scalarProductPath_majorant (R A C : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (d e : ℕ) (a : LiftTangent)
    (hb : ∀ n, block standardDirection 6 (fun b : LiftTangent => pathTranslate P b p) n a ≤
      A*majorant R d n)
    (hc : ∀ n, block standardDirection 6 (fun b : LiftTangent => pathTranslate P b q) n a ≤
      C*majorant R e n) (n : ℕ) :
    block standardDirection 6
      (fun b : LiftTangent => pathTranslate P b (scalarProductPath P L hL p q hp hq)) n a ≤
      (3*productBlockConstant P*A*C)*majorant R (d+e) n := by
  have hs := sequence_product_majorant R A C hR hA hC d e
    (fun k => block standardDirection 6 (fun b : LiftTangent => pathTranslate P b p) k a)
    (fun k => block standardDirection 6 (fun b : LiftTangent => pathTranslate P b q) k a)
    (fun k => by rw [abs_of_nonneg (block_nonneg _ _ _ _ _)]; exact hb k)
    (fun k => by rw [abs_of_nonneg (block_nonneg _ _ _ _ _)]; exact hc k) n
  have hs' := (le_abs_self _).trans hs
  exact (scalarProductPath_block_bound P L hL p q hp hq n a).trans
    ((mul_le_mul_of_nonneg_left hs' (productBlockConstant_nonneg P)).trans_eq
      (by ring))

end EulerCylinderPathProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! A literal product with one mixed cylinder derivative consumes exactly one shift. -/

noncomputable section

namespace EulerCylinderPathProduct

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerCylinderSobolev
  EulerParameterWordGevrey EulerGevrey EulerMetricTransport EulerLiftedWeakDerivative
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (p q : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))
  (i : Fin 4)

/-- The continuous L² path for one factor times an actual spatial or angular derivative. -/
def scalarDerivativeProductPath : C(K,LiftL2 P) :=
  scalarProductPath P L hL p (derivativePath P q i) hp (derivativePath_orbit P q hq i)

theorem scalarDerivativeProductPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent =>
      pathTranslate P a (scalarDerivativeProductPath P L hL p q hp hq i)) :=
  scalarProductPath_orbit P L hL p (derivativePath P q i) hp (derivativePath_orbit P q hq i)

theorem pointField_scalarDerivativeProductPath (t : K) (x : LiftDomain P) :
    pointField P (scalarDerivativeProductPath P L hL p q hp hq i)
      (scalarDerivativeProductPath_orbit P L hL p q hp hq i) t x =
      L (pointField P p hp t x) •
        fieldFDeriv P (pointField P q hq t) x (standardDirection i) := by
  have h := pointField_scalarProductPath P L hL p (derivativePath P q i)
    hp (derivativePath_orbit P q hq i) t x
  rw [pointField_derivativePath P q hq] at h
  exact h

/-- Fixed-H6 external word bounds preserve the same radius, with one derivative shift. -/
theorem scalarDerivativeProductPath_majorant (R A C : ℝ)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C) (d e : ℕ) (a : LiftTangent)
    (hb : ∀ n, block standardDirection 6 (fun b : LiftTangent => pathTranslate P b p) n a ≤
      A*majorant R d n)
    (hc : ∀ n, block standardDirection 6 (fun b : LiftTangent => pathTranslate P b q) n a ≤
      C*majorant R e n) (n : ℕ) :
    block standardDirection 6 (fun b : LiftTangent =>
      pathTranslate P b (scalarDerivativeProductPath P L hL p q hp hq i)) n a ≤
      (3*productBlockConstant P*A*C)*majorant R (d+e+1) n := by
  have hd (j : ℕ) : block standardDirection 6
      (fun b : LiftTangent => pathTranslate P b (derivativePath P q i)) j a ≤
        C*majorant R (e+1) j := by
    have h := (derivativePath_block_bound P q hq i 6 j a).trans (hc (j+1))
    simpa only [majorant, show j+1+e=j+(e+1) by omega] using h
  simpa only [scalarDerivativeProductPath, Nat.add_assoc] using
    scalarProductPath_majorant P L hL p (derivativePath P q i)
      hp (derivativePath_orbit P q hq i) R A C hR hA hC d (e+1) a hb hd n

end EulerCylinderPathProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! Time regularity of the full genuine covering derivative, reconstructed from its four directions. -/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerTransportDerivatives EulerCylinderCoordinates EulerCylinderSobolev
  EulerLpCylinderTranslation EulerVolterraConvolution EulerLiftedWeakDerivative
open scoped ContDiff

def tangentCoordinate (i : Fin 4) : LiftTangent →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp coordinateEquiv.symm.toContinuousLinearMap

def fromCoordinates : (Fin 4 → Space) →L[ℝ] (LiftTangent →L[ℝ] Space) :=
  ∑ i : Fin 4, (ContinuousLinearMap.smulRightL ℝ LiftTangent Space (tangentCoordinate i)).comp
    (ContinuousLinearMap.proj i)

theorem fromCoordinates_apply (u : Fin 4 → Space) (v : LiftTangent) :
    fromCoordinates u v = ∑ i : Fin 4, (coordinateEquiv.symm v i) • u i := by
  simp [fromCoordinates, tangentCoordinate]

theorem tangent_sum_coordinates (v : LiftTangent) :
    (∑ i : Fin 4, (coordinateEquiv.symm v i) • standardDirection i) = v := by
  have he : (∑ i : Fin 4, (coordinateEquiv.symm v i) • EuclideanSpace.single i (1 : ℝ)) =
      coordinateEquiv.symm v := by
    ext i
    simp [Pi.single_apply, mul_ite]
  change (∑ i : Fin 4, (coordinateEquiv.symm v i) • coordinateEquiv (EuclideanSpace.single i (1 : ℝ))) = v
  simp_rw [← map_smul]
  rw [← map_sum, he, ContinuousLinearEquiv.apply_symm_apply]

theorem fromCoordinates_eq (D : LiftTangent →L[ℝ] Space) :
    fromCoordinates (fun i => D (standardDirection i)) = D := by
  apply ContinuousLinearMap.ext
  intro v
  rw [fromCoordinates_apply]
  calc
    _ = D (∑ i : Fin 4, (coordinateEquiv.symm v i) • standardDirection i) := by
      simp only [map_sum, map_smul]
    _ = D v := congrArg D (tangent_sum_coordinates v)

variable (P : ℝ) [Fact (0 < P)]

theorem pointField_fderiv_joint_continuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (p : C(K,LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) :
    Continuous (fun z : K × LiftDomain P => fieldFDeriv P (pointField P p hp z.1) z.2) := by
  have hc : Continuous (fun z : K × LiftDomain P =>
      fun i : Fin 4 => fieldFDeriv P (pointField P p hp z.1) z.2 (standardDirection i)) := by
    apply continuous_pi
    intro i
    exact pointField_word_joint_continuous P p hp 1 (fun _ => i)
  simpa only [Function.comp_def, fromCoordinates_eq] using fromCoordinates.continuous.comp hc

variable (T : ℝ) (hT : 0 ≤ T) (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hd in
/-- Differentiating the full covering derivative in time gives the covering derivative of the true RHS. -/
theorem pointField_fderiv_hasDerivWithinAt (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    HasDerivWithinAt
      (fun r => fieldFDeriv P (pointField P p hp (projIcc 0 T hT r)) x)
      (fieldFDeriv P (pointField P f hf t) x) (Icc (0 : ℝ) T) t := by
  have hD : HasDerivWithinAt
      (fun r => fun i : Fin 4 => fieldFDeriv P (pointField P p hp (projIcc 0 T hT r)) x (standardDirection i))
      (fun i : Fin 4 => fieldFDeriv P (pointField P f hf t) x (standardDirection i))
      (Icc (0 : ℝ) T) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact pointField_word_hasDerivWithinAt P T hT p f hp hf hd 1 (fun _ => i) t x
  have h := fromCoordinates.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hD
  simpa only [Function.comp_def, fromCoordinates_eq] using h

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Multiplication preserves the radius of genuine fixed-Sobolev word blocks

Only coefficient blocks are compared with the coefficient radius. The input
field's ordered word sum passes directly through the Leibniz estimate.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap EulerGevrey EulerOperatorGevreyCalculus
open scoped ContDiff

variable {P E F ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

theorem block_clm_apply_gevrey (directions : ι → P) (q : ℕ)
    (A : P → E →L[ℝ] F) (f : P → E)
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (Rc R C D : ℝ) (hRc : 0 ≤ Rc) (hRcR : Rc ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcoeff : ∀ n x, coefficientBlock directions q A n x ≤ C*majorant Rc 0 n)
    (d : ℕ) (hfield : ∀ n x, block directions q f n x ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (fun y => A y (f y)) n x ≤ (3*C*D)*majorant R d n := by
  have hR : 0 ≤ R := hRc.trans hRcR
  have hc (k : ℕ) : |coefficientBlock directions q A k x| ≤ C*majorant R 0 k := by
    rw [abs_of_nonneg (coefficientBlock_nonneg directions q A k x)]
    exact (hcoeff k x).trans (mul_le_mul_of_nonneg_left
      (majorant_radius_mono Rc R hRc hRcR 0 k) hC)
  have hf' (k : ℕ) : |block directions q f k x| ≤ D*majorant R d k := by
    rw [abs_of_nonneg (block_nonneg directions q f k x)]
    exact hfield k x
  have hp := sequence_product_majorant R C D hR hC hD 0 d
    (fun k => coefficientBlock directions q A k x)
    (fun k => block directions q f k x) hc hf' n
  exact (block_clm_apply_le directions q A f hA hf n x).trans
    ((le_abs_self _).trans (by simpa only [Nat.zero_add, EulerJetProductBounds.leibnizConvolution] using hp))

theorem block_linear_gevrey (directions : ι → P) (q : ℕ)
    (L : E →L[ℝ] F) (f : P → E) (hf : ContDiff ℝ ∞ f)
    (R C : ℝ) (d : ℕ) (hb : ∀ n x, block directions q f n x ≤ C*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (fun y => L (f y)) n x ≤ (‖L‖*C)*majorant R d n :=
  (block_comp_clm_le directions q L f hf n x).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg L))

theorem block_add_gevrey (directions : ι → P) (q : ℕ)
    (f g : P → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (R C D : ℝ) (d : ℕ)
    (hb : ∀ n x, block directions q f n x ≤ C*majorant R d n)
    (hc : ∀ n x, block directions q g n x ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (f+g) n x ≤ (C+D)*majorant R d n :=
  (block_add_le directions q f g hf hg n x).trans
    (by simpa only [add_mul] using add_le_add (hb n x) (hc n x))

end EulerParameterWordGevrey
end
end EulerChunkUnit


