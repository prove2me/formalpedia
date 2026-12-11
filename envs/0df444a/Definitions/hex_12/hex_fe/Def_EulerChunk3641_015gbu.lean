-- Prove2me | Definitions.hex_12.hex_fe.Def_EulerChunk3641_015gbu
-- name    : EulerChunk3641_015gbu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:24:28.210922+00:00
-- url     : https://prove2.me/theorems/12fe9d1c-28e7-519f-a2f7-4debcf4284dc
-- title:
--   EulerChunk3641_015gbu
-- statement:
--   EulerChunk3641_015gbu is a chunk in the Euler development, the 015gb successor importing only the published Def_EulerChunk3641_015gau module. It develops the affine-terminal cylinder inverse bounds, source guards for the radius conditions needed for the cylinder field argument.

import Definitions.hex_5a.hex_0c.Def_EulerChunk3641_015gau
section EulerChunkUnit

/-!
Source-only guards for the affine-terminal cylinder inverse. The affine
forcing is bounded for unit terminal data; no terminal amplitude, derivative
shift, or recursive grade occurs in the radius conditions.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerGevrey
  EulerParameterWordGevrey EulerTransverseFixedSobolev EulerFixedEvolutionSobolev
  EulerTimeLpGramSobolev EulerTimeLpAccelerationSobolev
open scoped ContDiff BoundedContinuousFunction

def endpointForcingCost (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₁ : ℝ) : ℝ :=
  6*sobolevCoefficientAmplitude ι q Rc C₁*T⁻¹

variable {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure EndpointBudget (D : Coefficients T U E) (ι : Type*) [Fintype ι] (q : ℕ) where
  Rc : ℝ
  C₀ : ℝ
  C₁ : ℝ
  CH : ℝ
  R : ℝ
  Rc_nonneg : 0 ≤ Rc
  C₀_nonneg : 0 ≤ C₀
  C₁_nonneg : 0 ≤ C₁
  CH_nonneg : 0 ≤ CH
  time_le_one : T ≤ 1
  frame_smooth : ContDiff ℝ ∞ (translateCoefficientPath D.Q)
  frameDerivative_smooth : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁)
  hessian_smooth : ContDiff ℝ ∞ (translateCoefficientPath D.H)
  frame_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q) a‖ ≤ C₀*majorant Rc 0 n
  frameDerivative_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.Q₁) a‖ ≤ C₁*majorant Rc 0 n
  hessian_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.H) a‖ ≤ CH*majorant Rc 0 n
  weak_radius : 2*blockCost ι q T Rc C₀ C₁ CH D.lower (endpointForcingCost ι q T Rc C₁)*
    (sobolevCoefficientRadius ι Rc+1) ≤ R
  strong_radius : 2*gramBlockCost ι q D.lower Rc C₀
    (accelerationBlockAmplitude ι q Rc C₀ C₁ (endpointForcingCost ι q T Rc C₁) 1)*
      (sobolevCoefficientRadius ι Rc+1) ≤ R
  uniform_radius : 2*gramBlockCost ι q D.lower Rc C₀
    (accelerationBlockAmplitude ι q Rc C₀ C₁ (endpointForcingCost ι q T Rc C₁) (traceCost T))*
      (sobolevCoefficientRadius ι Rc+1) ≤ R

namespace EndpointBudget

variable {D : Coefficients T U E} {ι : Type*} [Fintype ι] {q : ℕ} (L : EndpointBudget D ι q)

theorem forcingCost_nonneg : 0 ≤ endpointForcingCost ι q T L.Rc L.C₁ :=
  mul_nonneg (mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg q L.Rc L.C₁ L.Rc_nonneg L.C₁_nonneg))
      (inv_nonneg.mpr D.time_pos.le)

theorem radius_bounds : 1 ≤ L.R ∧ sobolevCoefficientRadius ι L.Rc ≤ L.R :=
  weak_radius_bounds ι q T L.Rc L.C₀ L.C₁ L.CH D.lower
    (endpointForcingCost ι q T L.Rc L.C₁) L.R D.time_pos.le L.Rc_nonneg
    L.C₀_nonneg L.C₁_nonneg L.CH_nonneg L.forcingCost_nonneg L.weak_radius

def coordinateCost (_L : EndpointBudget D ι q) : ℝ := T⁻¹+traceCost T
def velocityCost : ℝ := 3*sobolevCoefficientAmplitude ι q L.Rc L.C₀*L.coordinateCost
def derivativeCost : ℝ := 3*sobolevCoefficientAmplitude ι q L.Rc L.C₁*L.coordinateCost+
  3*sobolevCoefficientAmplitude ι q L.Rc L.C₀

theorem coordinateCost_nonneg : 0 ≤ L.coordinateCost :=
  add_nonneg (inv_nonneg.mpr D.time_pos.le) (traceCost_nonneg T D.time_pos.le)

end EndpointBudget
end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Scalar amplitudes for actual terminal L² data. A unit-input estimate for a
genuine linear endpoint map gives the identical coefficient/radius guard
for every nonnegative amplitude, including zero.
-/

noncomputable section

namespace EulerLpCylinderTranslation

open ContinuousLinearMap EulerLiftedGradientSpace EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K U V ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Embedding terminal data as a constant time path has block norm at most one. -/
theorem constantPath_block_le (directions : ι → LiftTangent) (q : ℕ)
    (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Y))
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b : LiftTangent => pathTranslate P b (ContinuousMap.const K Y)) n a ≤
      block directions q (fun b : LiftTangent => translate P b Y) n a := by
  have hb := block_comp_clm_le directions q
    (ContinuousLinearMap.const ℝ K : CylinderL2 P U →L[ℝ] C(K,CylinderL2 P U))
    (fun b : LiftTangent => translate P b Y) hY n a
  have hn : ‖(ContinuousLinearMap.const ℝ K : CylinderL2 P U →L[ℝ] C(K,CylinderL2 P U))‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg u)).2 (fun _ => le_rfl)
  exact hb.trans ((mul_le_mul_of_nonneg_right hn (block_nonneg directions q _ n a)).trans_eq
    (one_mul _))

theorem terminal_amplitude_bound (directions : ι → LiftTangent) (q : ℕ)
    (S : CylinderL2 P U →L[ℝ] C(K,CylinderL2 P V))
    (hs : ∀ Y : CylinderL2 P U, ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Y) →
      ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (S Y)))
    (R C : ℝ) (d e : ℕ)
    (hunit : ∀ Y : CylinderL2 P U, ∀ _hY : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Y),
      (∀ n, block directions q (fun a : LiftTangent => translate P a Y) n 0 ≤ majorant R d n) →
      ∀ n, block directions q (fun a : LiftTangent => pathTranslate P a (S Y)) n 0 ≤ C*majorant R e n)
    (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Y))
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ n, block directions q (fun a : LiftTangent => translate P a Y) n 0 ≤ A*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (S Y)) n 0 ≤ (C*A)*majorant R e n := by
  by_cases hAz : A = 0
  · have hy : Y = 0 := by
      have hh := value_zero_of_block_zero_bound directions q
        (fun a : LiftTangent => translate P a Y) 0 (by simpa only [hAz,zero_mul] using hb 0)
      simpa only [translate_zero] using hh
    simp only [hy,map_zero,block_zero_function,hAz,mul_zero,zero_mul,le_refl]
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    let Z : CylinderL2 P U := A⁻¹ • Y
    have hZ : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Z) := by
      simpa only [Z,map_smul] using hY.const_smul A⁻¹
    have hbZ (k : ℕ) : block directions q (fun a : LiftTangent => translate P a Z) k 0 ≤
        majorant R d k := by
      have hz := block_normalize_bound directions q (fun a : LiftTangent => translate P a Y)
        hY A hAp R 1 d k 0 (by simpa only [one_mul] using hb k)
      simpa only [Z,map_smul,one_mul] using hz
    have hr := block_restore_bound directions q
      (fun a : LiftTangent => pathTranslate P a (S Z))
      (fun a : LiftTangent => pathTranslate P a (S Y)) (hs Z hZ) A hA (by
        intro a
        simp only [Z,map_smul,smul_smul,mul_inv_cancel₀ hAz,one_smul]) R C e n 0
      (hunit Z hZ hbZ n)
    exact hr.trans_eq (by ring)

end EulerLpCylinderTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Actual fixed-Hq mixed-word estimates for unit terminal data. The spatial
radius is unchanged; the coordinate/velocity use two shifts and the true
time derivative uses three. Every inverse guard is source-only.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients.EndpointBudget

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerGevrey EulerParameterWordGevrey EulerFixedEvolutionSobolev
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D : Coefficients T U E} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : EndpointBudget D ι q) (directions : ι → LiftTangent)
  (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Y))
  (d : ℕ) (hYb : ∀ n, block directions q (fun a : LiftTangent => translate P a Y) n 0 ≤ majorant L.R d n)

include hY hYb in
omit [CompleteSpace U] [CompleteSpace E] in
theorem constant_unit_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a
      (ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y))) n 0 ≤ T⁻¹*majorant L.R d n := by
  have hs := block_smul_le directions q T⁻¹
    (fun a : LiftTangent => pathTranslate P a (ContinuousMap.const (Icc (0 : ℝ) T) Y))
    (constantPath_orbit_contDiff P Y hY) n 0
  rw [abs_of_nonneg (inv_nonneg.mpr D.time_pos.le)] at hs
  have hb := (constantPath_block_le (K := Icc (0 : ℝ) T) P directions q Y hY n 0).trans (hYb n)
  have he : ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y) =
      T⁻¹ • ContinuousMap.const (Icc (0 : ℝ) T) Y := rfl
  rw [he]
  simp only [map_smul]
  exact hs.trans (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr D.time_pos.le))

include hdir hY hYb

omit [CompleteSpace U] [CompleteSpace E] in
theorem forcing_unit_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointForcing P Y)) n 0 ≤
      endpointForcingCost ι q T L.Rc L.C₁*majorant L.R d n := by
  let Z := ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y)
  have hz : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a Z) :=
    endpointConstant_orbit_contDiff P Y hY
  have hp := product_orbit_block_bound P D.Q₁ L.frameDerivative_smooth directions hdir q Z hz
    L.Rc L.C₁ L.R T⁻¹ L.Rc_nonneg L.C₁_nonneg (inv_nonneg.mpr D.time_pos.le)
    L.radius_bounds.2 L.frameDerivative_bound d (L.constant_unit_bound P directions Y hY d hYb) n
  have hs := block_smul_le directions q (2 : ℝ)
    (fun a : LiftTangent => pathTranslate P a (fullMultiplierMap P D.Q₁ Z))
    (product_orbit_contDiff P D.Q₁ L.frameDerivative_smooth Z hz) n 0
  have he : D.endpointForcing P Y = (2 : ℝ) • fullMultiplierMap P D.Q₁ Z := rfl
  rw [he]
  simp only [map_smul]
  apply (hs.trans (mul_le_mul_of_nonneg_left hp (abs_nonneg (2 : ℝ)))).trans_eq
  unfold endpointForcingCost
  norm_num
  ring

theorem coordinate_unit_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointCoordinate P Y)) n 0 ≤
      L.coordinateCost*majorant L.R (d+2) n := by
  have hf := D.endpointForcing_orbit_contDiff P L.frameDerivative_smooth Y hY
  have hv := D.velocityPath_orbit_contDiff P L.frame_smooth L.frameDerivative_smooth L.hessian_smooth
    (D.endpointForcing P Y) hf
  have hb := D.continuousVelocity_block_bound P directions hdir q
    L.frame_smooth L.frameDerivative_smooth L.hessian_smooth L.Rc L.C₀ L.C₁ L.CH
    (endpointForcingCost ι q T L.Rc L.C₁) L.R L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg
    L.CH_nonneg L.forcingCost_nonneg L.frame_bound L.frameDerivative_bound L.hessian_bound
    L.weak_radius L.strong_radius L.time_le_one (D.endpointForcing P Y) hf d
    (L.forcing_unit_bound P directions hdir Y hY d hYb) n 0
  have hc := (L.constant_unit_bound P directions Y hY d hYb n).trans
    (mul_le_mul_of_nonneg_left (majorant_mono_shift L.R L.radius_bounds.1 d (d+2) n (by omega))
      (inv_nonneg.mpr D.time_pos.le))
  rw [D.endpointCoordinate_eq_forced P Y]
  simp only [map_sub]
  exact (block_sub_le directions q _ _ (endpointConstant_orbit_contDiff P Y hY) hv n 0).trans
    (by simpa only [coordinateCost,add_mul] using add_le_add hc hb)

theorem acceleration_unit_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointAcceleration P Y)) n 0 ≤
      majorant L.R (d+3) n := by
  have hf := D.endpointForcing_orbit_contDiff P L.frameDerivative_smooth Y hY
  have ha := D.accelerationPath_orbit_contDiff P L.frame_smooth L.frameDerivative_smooth L.hessian_smooth
    (D.endpointForcing P Y) hf
  have hb := D.accelerationPath_block_bound P directions hdir q
    L.frame_smooth L.frameDerivative_smooth L.hessian_smooth L.Rc L.C₀ L.C₁ L.CH
    (endpointForcingCost ι q T L.Rc L.C₁) L.R L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg
    L.CH_nonneg L.forcingCost_nonneg L.frame_bound L.frameDerivative_bound L.hessian_bound
    L.weak_radius L.strong_radius L.time_le_one L.uniform_radius (D.endpointForcing P Y) hf d
    (L.forcing_unit_bound P directions hdir Y hY d hYb) n 0
  have hs := block_smul_le directions q (-1 : ℝ)
    (fun a : LiftTangent => pathTranslate P a (D.accelerationPath P (D.endpointForcing P Y))) ha n 0
  rw [D.endpointAcceleration_eq_forced P Y]
  simp only [map_neg]
  have hn : block directions q
      (fun a : LiftTangent => -pathTranslate P a (D.accelerationPath P (D.endpointForcing P Y))) n 0 ≤
      block directions q
        (fun a : LiftTangent => pathTranslate P a (D.accelerationPath P (D.endpointForcing P Y))) n 0 := by
    simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using hs
  exact hn.trans hb

theorem velocity_unit_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointVelocity P Y)) n 0 ≤
      L.velocityCost*majorant L.R (d+2) n := by
  change block directions q (fun a : LiftTangent => pathTranslate P a
    (fullMultiplierMap P D.Q (D.endpointCoordinate P Y))) n 0 ≤ _
  exact product_orbit_block_bound P D.Q L.frame_smooth directions hdir q (D.endpointCoordinate P Y)
    (D.endpointCoordinate_orbit_contDiff P L.frame_smooth L.frameDerivative_smooth L.hessian_smooth Y hY)
    L.Rc L.C₀ L.R L.coordinateCost L.Rc_nonneg L.C₀_nonneg L.coordinateCost_nonneg
    L.radius_bounds.2 L.frame_bound (d+2) (L.coordinate_unit_bound P directions hdir Y hY d hYb) n

theorem derivative_unit_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointDerivative P Y)) n 0 ≤
      L.derivativeCost*majorant L.R (d+3) n := by
  have hv := D.endpointCoordinate_orbit_contDiff P L.frame_smooth L.frameDerivative_smooth L.hessian_smooth Y hY
  have ha := D.endpointAcceleration_orbit_contDiff P L.frame_smooth L.frameDerivative_smooth L.hessian_smooth Y hY
  have hbv (k) : block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointCoordinate P Y)) k 0 ≤
      L.coordinateCost*majorant L.R (d+3) k :=
    (L.coordinate_unit_bound P directions hdir Y hY d hYb k).trans
      (mul_le_mul_of_nonneg_left (majorant_mono_shift L.R L.radius_bounds.1 (d+2) (d+3) k (by omega))
        L.coordinateCost_nonneg)
  have hba (k) : block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointAcceleration P Y)) k 0 ≤
      1*majorant L.R (d+3) k := by
    simpa only [one_mul] using L.acceleration_unit_bound P directions hdir Y hY d hYb k
  have h₁ := product_orbit_block_bound P D.Q₁ L.frameDerivative_smooth directions hdir q
    (D.endpointCoordinate P Y) hv L.Rc L.C₁ L.R L.coordinateCost L.Rc_nonneg L.C₁_nonneg
    L.coordinateCost_nonneg L.radius_bounds.2 L.frameDerivative_bound (d+3) hbv n
  have h₂ := product_orbit_block_bound P D.Q L.frame_smooth directions hdir q
    (D.endpointAcceleration P Y) ha L.Rc L.C₀ L.R 1 L.Rc_nonneg L.C₀_nonneg
    zero_le_one L.radius_bounds.2 L.frame_bound (d+3) hba n
  have he : D.endpointDerivative P Y = fullMultiplierMap P D.Q₁ (D.endpointCoordinate P Y)+
      fullMultiplierMap P D.Q (D.endpointAcceleration P Y) := rfl
  rw [he]
  simp only [map_add]
  exact (block_add_le directions q _ _
    (product_orbit_contDiff P D.Q₁ L.frameDerivative_smooth _ hv)
    (product_orbit_contDiff P D.Q L.frame_smooth _ ha) n 0).trans
    (by simpa only [derivativeCost,mul_one,add_mul] using add_le_add h₁ h₂)

end EulerCylinderDirichlet.Coefficients.EndpointBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The actual primary endpoint map at arbitrary terminal amplitude. These
fixed-Hq external-word estimates retain the same radius for every amplitude
and shift. The radius guards depend only on the coefficient budget.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients.EndpointBudget

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerGevrey EulerParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D : Coefficients T U E} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : EndpointBudget D ι q) (directions : ι → LiftTangent)
  (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Y))
  (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hYb : ∀ n, block directions q (fun a : LiftTangent => translate P a Y) n 0 ≤ A*majorant L.R d n)

include hdir hY hA hYb

theorem coordinate_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointCoordinate P Y)) n 0 ≤
      (L.coordinateCost*A)*majorant L.R (d+2) n :=
  terminal_amplitude_bound P directions q (D.endpointCoordinate P)
    (fun Z hZ => D.endpointCoordinate_orbit_contDiff P L.frame_smooth
      L.frameDerivative_smooth L.hessian_smooth Z hZ)
    L.R L.coordinateCost d (d+2)
    (fun Z hZ hb => L.coordinate_unit_bound P directions hdir Z hZ d hb)
    Y hY A hA hYb n

theorem acceleration_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointAcceleration P Y)) n 0 ≤
      A*majorant L.R (d+3) n := by
  simpa only [one_mul] using terminal_amplitude_bound P directions q (D.endpointAcceleration P)
    (fun Z hZ => D.endpointAcceleration_orbit_contDiff P L.frame_smooth
      L.frameDerivative_smooth L.hessian_smooth Z hZ)
    L.R 1 d (d+3)
    (fun Z hZ hb k => by
      simpa only [one_mul] using L.acceleration_unit_bound P directions hdir Z hZ d hb k)
    Y hY A hA hYb n

theorem velocity_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointVelocity P Y)) n 0 ≤
      (L.velocityCost*A)*majorant L.R (d+2) n :=
  terminal_amplitude_bound P directions q (D.endpointVelocity P)
    (fun Z hZ => D.endpointVelocity_orbit_contDiff P L.frame_smooth
      L.frameDerivative_smooth L.hessian_smooth Z hZ)
    L.R L.velocityCost d (d+2)
    (fun Z hZ hb => L.velocity_unit_bound P directions hdir Z hZ d hb)
    Y hY A hA hYb n

theorem derivative_bound (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (D.endpointDerivative P Y)) n 0 ≤
      (L.derivativeCost*A)*majorant L.R (d+3) n :=
  terminal_amplitude_bound P directions q (D.endpointDerivative P)
    (fun Z hZ => D.endpointDerivative_orbit_contDiff P L.frame_smooth
      L.frameDerivative_smooth L.hessian_smooth Z hZ)
    L.R L.derivativeCost d (d+3)
    (fun Z hZ hb => L.derivative_unit_bound P directions hdir Z hZ d hb)
    Y hY A hA hYb n

end EulerCylinderDirichlet.Coefficients.EndpointBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Additional source-only radius guards for the primary endpoint history.
The forced-profile budget supplies the original coefficient and propagator
bounds. These extra guards use only the unit terminal-data cost, never the
terminal amplitude or a recursive derivative shift.
-/

noncomputable section

namespace EulerTransversePacketPrimary

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerTransversePacketProvider
  EulerTimeIntervalRestriction EulerGevrey EulerParameterWordGevrey EulerTransverseFixedSobolev
  EulerTimeLpGramSobolev EulerTimeLpAccelerationSobolev EulerFixedEvolutionSobolev
  EulerCylinderDirichlet.Coefficients EulerSourceCylinderForwardSobolev EulerSourceCylinderTimeBounds
  EulerLinearDuhamel
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B ι q)

structure Budget where
  history_weak :
    2*blockCost ι q τ L.Rc L.C₀ L.C₁ L.CH (D.initial τ hτ hτT.le).frameLower
      (endpointForcingCost ι q τ L.Rc L.C₁)*(sobolevCoefficientRadius ι L.Rc+1) ≤ L.R
  history_strong :
    2*gramBlockCost ι q (D.initial τ hτ hτT.le).frameLower L.Rc L.C₀
      (accelerationBlockAmplitude ι q L.Rc L.C₀ L.C₁ (endpointForcingCost ι q τ L.Rc L.C₁) 1)*
        (sobolevCoefficientRadius ι L.Rc+1) ≤ L.R
  history_uniform :
    2*gramBlockCost ι q (D.initial τ hτ hτT.le).frameLower L.Rc L.C₀
      (accelerationBlockAmplitude ι q L.Rc L.C₀ L.C₁
        (endpointForcingCost ι q τ L.Rc L.C₁) (traceCost τ))*
          (sobolevCoefficientRadius ι L.Rc+1) ≤ L.R
  forward_radius :
    2*forwardSobolevCost ι q (D.T-τ) L.C (τ⁻¹+traceCost τ)
      (forcingCost ι q L.Ri L.C₀*0)
      (18*L.Ri*L.C₀*L.C₁) (4*L.Ri)*(sobolevCoefficientRadius ι (4*L.Ri)+1) ≤ L.R

namespace Budget

variable {L} (H : Budget L)

def endpointBudget : EndpointBudget B.coefficients ι q where
  Rc := L.Rc
  C₀ := L.C₀
  C₁ := L.C₁
  CH := L.CH
  R := L.R
  Rc_nonneg := L.Rc_nonneg
  C₀_nonneg := L.C₀_nonneg
  C₁_nonneg := L.C₁_nonneg
  CH_nonneg := L.CH_nonneg
  time_le_one := L.history_length
  frame_smooth := (D.initial τ hτ hτT.le).frame.translation_contDiff
  frameDerivative_smooth := (D.initial τ hτ hτT.le).frameDerivative.translation_contDiff
  hessian_smooth := B.H.translation_contDiff
  frame_bound n a := (D.initial τ hτ hτT.le).frame.norm_iteratedFDeriv_translation_le n _
    (mul_nonneg L.C₀_nonneg (majorant_nonneg L.Rc L.Rc_nonneg 0 n))
    ((D.initial τ hτ hτT.le).frame_spatial_bound n _
      (fun t x => L.frame_bound n (initialInclusion D.T τ hτT.le t) x)) a
  frameDerivative_bound n a := (D.initial τ hτ hτT.le).frameDerivative.norm_iteratedFDeriv_translation_le n _
    (mul_nonneg L.C₁_nonneg (majorant_nonneg L.Rc L.Rc_nonneg 0 n))
    ((D.initial τ hτ hτT.le).frameDerivative_spatial_bound n _
      (fun t x => L.frameDerivative_bound n (initialInclusion D.T τ hτT.le t) x)) a
  hessian_bound n a := B.H.norm_iteratedFDeriv_translation_le n _
    (mul_nonneg L.CH_nonneg (majorant_nonneg L.Rc L.Rc_nonneg 0 n)) (L.hessian_bound n) a
  weak_radius := H.history_weak
  strong_radius := H.history_strong
  uniform_radius := H.history_uniform

def velocityCost : ℝ := H.endpointBudget.velocityCost + 3*sobolevCoefficientAmplitude ι q L.Rc L.C₀

def derivativeCost : ℝ := H.endpointBudget.derivativeCost + physicalCost ι q L.Ri L.C₀ L.C₁ 0 1

theorem velocityCost_nonneg : 0 ≤ H.velocityCost := by
  have hC := sobolevCoefficientAmplitude_nonneg (ι := ι) q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg
  have hA := H.endpointBudget.coordinateCost_nonneg
  change 0 ≤ 3*sobolevCoefficientAmplitude ι q L.Rc L.C₀*H.endpointBudget.coordinateCost+
    3*sobolevCoefficientAmplitude ι q L.Rc L.C₀
  positivity

end Budget
end EulerTransversePacketPrimary
end
end EulerChunkUnit


