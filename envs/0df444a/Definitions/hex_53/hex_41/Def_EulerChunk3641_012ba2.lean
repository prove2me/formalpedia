-- Prove2me | Definitions.hex_53.hex_41.Def_EulerChunk3641_012ba2
-- name    : EulerChunk3641_012ba2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:55:12.090231+00:00
-- url     : https://prove2.me/theorems/53418805-12cf-5314-bcca-7b330e9e42ee
-- title:
--   EulerChunk3641_012ba2
-- statement:
--   EulerChunk3641_012ba2 following staged handoff handoffs/euler/012ba2/chunk_012ba2.lean (gate run151 restage of EulerChunk3641_012ba). Euler chunk 012ba2 continuing the EulerChunk3641 sequence; predecessor EulerChunk3641_012bz2 is now published (job e078e5f8 PUBLISHED tid 6c856b39-ce38-54c0-8fe1-a70f429f8a07, published module Definitions.Def_EulerChunk3641_012bz2). The staged 012ba file imported the never-published Def_EulerChunk3641_012bz; gate151 re-pointed only that import line to Def_EulerChunk3641_012bz2, remaining imports and body byte-identical. Sandbox-validated under Lean v4.33.1 (lake build EXIT0).
-- source:
--   Local v4.33.1 port; see handoffs/euler/012ba2/chunk_012ba2.lean (gate run151).

import Definitions.hex_6c.hex_85.Def_EulerChunk3641_012bz2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.MeanValue

section EulerChunkUnit

/-!
# The actual mean velocity and pressure-gradient residual

From a genuine strong mean evolution, construct B=F z_t in Bochner L², its
actual time derivative, and the residual f-B_t-MB. Its F-adjoint transform is
in the ordinary L² gradient space by the proved strong projected equation.
-/

noncomputable section


namespace EulerMeanVariationalInverse.StrongMeanEvolution

open MeasureTheory Set EulerTimeLp EulerTerminalTimePrimitive EulerMeanSolenoidal
  EulerVolterraConvolution EulerTimeH1FieldProduct

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The actual physical velocity B=F z_t as a Bochner L² field. -/
def velocityField : TimeLp T L2 :=
  timeMultiplier T hT (solenoidalFrame T F) s.velocityLp

/-- The actual continuous physical-velocity representative. -/
def physicalPath : ℝ → L2 := fun t => extendPath T hT F t (s.velocity t : L2)

/-- The product-rule candidate for B_t, constructed in actual Bochner L². -/
def velocityDerivative : TimeLp T L2 :=
  fieldProductDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    s.velocityLp s.acceleration

/-- This field really is B_t, and B has an actual absolutely continuous representative. -/
theorem physical_h1
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t) :
    AbsolutelyContinuousOnInterval s.physicalPath 0 T ∧
      (s.velocityField : ℝ → L2) =ᵐ[timeMeasure T] s.physicalPath ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt s.physicalPath (s.velocityDerivative t) t :=
  fieldProduct_h1 T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF) s.velocityLp s.acceleration
    s.velocity s.velocity_ac s.velocity_ae s.velocity_derivative

/-- In label coordinates the actual physical velocity is solenoidal at every time. -/
theorem inversePhysicalPath_solenoidal
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x) (t : ℝ) :
    extendPath T hT FInv t (s.physicalPath t) ∈ solenoidalSpace := by
  change FInv (projIcc 0 T hT t) (F (projIcc 0 T hT t) (s.velocity t : L2)) ∈ solenoidalSpace
  rw [hInv]
  exact (s.velocity t).property

/-- The pressure residual in the strong equation, before using F_t=MF. -/
def pressureResidual : TimeLp T L2 :=
  f - timeMultiplier T hT (solenoidalFrame T F) s.acceleration -
    (2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp

/-- The residual has its literal pointwise strong-equation representative. -/
theorem pressureResidual_ae :
    (s.pressureResidual : ℝ → L2) =ᵐ[timeMeasure T] fun t =>
      f t - extendPath T hT F t (s.acceleration t : L2) -
        (2 : ℝ) • extendPath T hT F₁ t (s.velocity t : L2) := by
  filter_upwards [Lp.coeFn_sub (f-timeMultiplier T hT (solenoidalFrame T F) s.acceleration)
      ((2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp),
    Lp.coeFn_sub f (timeMultiplier T hT (solenoidalFrame T F) s.acceleration),
    Lp.coeFn_smul (2 : ℝ) (timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp),
    timeMultiplier_ae T hT (solenoidalFrame T F) s.acceleration,
    timeMultiplier_ae T hT (solenoidalFrame T F₁) s.velocityLp, s.velocity_ae]
    with t hs₂ hs₁ hsmul ha hv hvrep
  simp only [Pi.sub_apply, Pi.smul_apply] at hs₂ hs₁ hsmul
  change (f-timeMultiplier T hT (solenoidalFrame T F) s.acceleration-
    (2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp) t = _
  have hv' := hv.trans (congrArg
    (fun w : solenoidalSpace => F₁ (projIcc 0 T hT t) (w : L2)) hvrep)
  exact hs₂.trans (congrArg₂ (fun x y : L2 => x-y)
    (hs₁.trans (congrArg (fun x : L2 => f t-x) ha))
    (hsmul.trans (congrArg (fun x : L2 => (2 : ℝ) • x) hv')))

/-- The actual pressure residual has an ordinary weak L² gradient after F-adjoint
transformation. This follows from the proved projected equation. -/
theorem pressureResidual_gradient_ae :
    ∀ᵐ t ∂timeMeasure T,
      (extendPath T hT F t).adjoint (s.pressureResidual t) ∈ gradientSpace := by
  filter_upwards [s.pressureResidual_ae, s.equation] with t hp he
  apply (solenoidalProjection_eq_zero_iff _).1
  have hb : f t - extendPath T hT F t (s.acceleration t : L2) -
      (2 : ℝ) • extendPath T hT F₁ t (s.velocity t : L2) =
      (f t - (2 : ℝ) • extendPath T hT F₁ t (s.velocity t : L2))-
        extendPath T hT F t (s.acceleration t : L2) := by abel
  have hh := congrArg (fun x : L2 => solenoidalProjection ((F (projIcc 0 T hT t)).adjoint x))
    (hp.trans hb)
  have hl := (solenoidalProjection.comp (F (projIcc 0 T hT t)).adjoint).map_sub
    (f t - (2 : ℝ) • extendPath T hT F₁ t (s.velocity t : L2))
    (extendPath T hT F t (s.acceleration t : L2))
  exact hh.trans (hl.trans (sub_eq_zero.mpr he.symm))

/-- The prescribed coefficient identity F_t=MF holds for the actual velocity field. -/
theorem movingVelocityField_eq (M : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (hM : ∀ (t : Icc (0 : ℝ) T) (x : L2), F₁ t x = M t (F t x)) :
    timeMultiplier T hT M s.velocityField =
      timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT M s.velocityField,
    timeMultiplier_ae T hT (solenoidalFrame T F) s.velocityLp,
    timeMultiplier_ae T hT (solenoidalFrame T F₁) s.velocityLp] with t hmul hv hv₁
  exact hmul.trans ((congrArg (fun x : L2 => M (projIcc 0 T hT t) x) hv).trans
    ((hM (projIcc 0 T hT t) (s.velocityLp t : L2)).symm.trans hv₁.symm))

/-- The reconstructed fields satisfy the actual evolution B_t+MB+dq=f in L². -/
theorem velocity_evolution (M : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (hM : ∀ (t : Icc (0 : ℝ) T) (x : L2), F₁ t x = M t (F t x)) :
    s.velocityDerivative + timeMultiplier T hT M s.velocityField + s.pressureResidual = f := by
  calc
    _ = s.velocityDerivative + timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp +
        s.pressureResidual := congrArg
      (fun x : TimeLp T L2 => s.velocityDerivative+x+s.pressureResidual)
      (s.movingVelocityField_eq M hM)
    _ = f := by
      simp only [velocityDerivative, fieldProductDerivative, pressureResidual, two_smul]
      abel

/-- The initial physical velocity is exactly the source's localized boundary value. -/
theorem physicalPath_initial
    (hF₀ : F ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2) :
    s.physicalPath 0 = L • A (s.label 0 : L2) := by
  change F (projIcc 0 T hT 0) (s.velocity 0 : L2) = _
  rw [projIcc_of_mem hT ⟨le_rfl, hT⟩, hF₀, ContinuousLinearMap.id_apply]
  exact s.initial_velocity

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual bounded linear mean velocity inverse

The physical velocity is `η_t-F_t F⁻¹η`. This formula constructs a bounded
linear map on the original derivative variable, and the genuine H² evolution
identifies it with `F z_t`. Composing with the variational solver gives the
actual linear velocity inverse with an explicit finite-time bound.
-/

noncomputable section

open scoped Topology


namespace EulerMeanVariationalInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerTimeLp
  EulerTerminalTimePrimitive EulerMeanSolenoidal EulerVolterraConvolution EulerTimeH1FieldProduct

/-- The physical velocity formula on actual Bochner derivative fields. -/
def meanVelocityMap (T : ℝ) (hT : 0 ≤ T)
    (FInv F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) : TimeLp T L2 →L[ℝ] TimeLp T L2 :=
  ContinuousLinearMap.id ℝ _ -
    (timeMultiplier T hT F₁).comp ((timeMultiplier T hT FInv).comp (primitiveTimeLp T hT))

/-- The bounded linear formula has its literal pointwise representative. -/
theorem meanVelocityMap_ae (T : ℝ) (hT : 0 ≤ T)
    (FInv F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T L2) :
    (meanVelocityMap T hT FInv F₁ u : ℝ → L2) =ᵐ[timeMeasure T]
      fun t => u t - extendPath T hT F₁ t (extendPath T hT FInv t (realPrimitive T u t)) := by
  filter_upwards [Lp.coeFn_sub u
      (timeMultiplier T hT F₁ (timeMultiplier T hT FInv (primitiveTimeLp T hT u))),
    timeMultiplier_ae T hT F₁ (timeMultiplier T hT FInv (primitiveTimeLp T hT u)),
    timeMultiplier_ae T hT FInv (primitiveTimeLp T hT u), primitiveTimeLp_ae T hT u]
    with t hsub hF₁ hInv hp
  simp only [Pi.sub_apply] at hsub
  change (u-timeMultiplier T hT F₁ (timeMultiplier T hT FInv (primitiveTimeLp T hT u))) t = _
  rw [hsub, hF₁, hInv, hp]

/-- A quantitative bound for the actual linear velocity formula. -/
theorem meanVelocityMap_apply_norm (T : ℝ) (hT : 0 ≤ T)
    (FInv F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T L2) :
    ‖meanVelocityMap T hT FInv F₁ u‖ ≤
      (1+‖F₁‖*‖FInv‖*Real.sqrt (T^2/2))*‖u‖ := by
  have hp : ‖primitiveTimeLp T hT u‖ ≤ Real.sqrt (T^2/2)*‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    calc
      _ ≤ (T^2/2)*‖u‖^2 := primitiveTimeLp_norm_sq_le T hT u
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  change ‖u-timeMultiplier T hT F₁ (timeMultiplier T hT FInv (primitiveTimeLp T hT u))‖ ≤ _
  calc
    _ ≤ ‖u‖+‖timeMultiplier T hT F₁ (timeMultiplier T hT FInv (primitiveTimeLp T hT u))‖ :=
      norm_sub_le _ _
    _ ≤ ‖u‖+‖F₁‖*‖timeMultiplier T hT FInv (primitiveTimeLp T hT u)‖ :=
      add_le_add le_rfl (timeApply_bound T hT F₁ _)
    _ ≤ ‖u‖+‖F₁‖*(‖FInv‖*‖primitiveTimeLp T hT u‖) := by
      gcongr
      exact timeApply_bound T hT FInv _
    _ ≤ ‖u‖+‖F₁‖*(‖FInv‖*(Real.sqrt (T^2/2)*‖u‖)) := by
      gcongr
    _ = _ := by ring

namespace StrongMeanEvolution

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- Differentiating the actual displacement reconstruction gives the kinetic identity. -/
theorem kinetic_ae
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) :
    ∀ᵐ t ∂timeMeasure T,
      u t = extendPath T hT F₁ t (s.label t : L2) + s.physicalPath t := by
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem, operatorPath_hasDerivAt_ae T hT F F₁ hF,
    s.label_derivative, realPrimitive_hasDerivAt_ae T u] with t ht hFt hzt hut
  have hzt' := solenoidalSpace.subtypeL.hasFDerivAt.comp_hasDerivAt t hzt
  have hprod := hFt.clm_apply hzt'
  have heq : realPrimitive T u =ᶠ[𝓝 t]
      fun r => extendPath T hT F r (s.label r : L2) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    have h := ((congrArg (fun x : L2 => F ⟨r, hr⟩ x) (s.label_eq ⟨r, hr⟩)).trans
      (hRight ⟨r, hr⟩ _)).symm
    simpa only [extendPath, projIcc_of_mem hT hr] using h
  exact hut.unique (hprod.congr_of_eventuallyEq heq)

/-- The actual velocity constructed by strong regularity equals the bounded
linear formula on the original solved derivative field. -/
theorem velocityField_eq_meanVelocityMap
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) :
    s.velocityField = meanVelocityMap T hT FInv F₁ u := by
  apply Lp.ext
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T := ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem, s.kinetic_ae hF hRight, (s.physical_h1 hF).2.1,
    meanVelocityMap_ae T hT FInv F₁ u] with t ht hk hB hv
  have hz : (s.label t : L2) = extendPath T hT FInv t (realPrimitive T u t) := by
    simpa only [extendPath, projIcc_of_mem hT ht] using s.label_eq ⟨t, ht⟩
  rw [hB, hv, hk, ← hz]
  abel

end StrongMeanEvolution

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2)
  (L K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
  (hFInv₀ : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K*‖z‖^2)
  (hboundary : ∀ z : L2, z ∈ solenoidalSpace →
    -B*‖z‖^2 ≤ ⟪M0 z, z⟫_ℝ+L*⟪A z, z⟫_ℝ)
  (hsmall : K*(T^2/2)+B*T ≤ 1/2)

/-- The genuine bounded linear mean velocity inverse on actual forcing classes. -/
def meanVelocitySolver : TimeLp T L2 →L[ℝ] TimeLp T L2 :=
  (meanVelocityMap T hT FInv F₁).comp ((meanDerivatives T hT FInv).subtypeL.comp
    (meanSolver T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall))

/-- The actual mean velocity inverse has an explicit finite-time bound. -/
theorem meanVelocitySolver_norm (f : TimeLp T L2) :
    ‖meanVelocitySolver T hT FInv F₁ H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f‖ ≤
      (1+‖F₁‖*‖FInv‖*Real.sqrt (T^2/2))*(2*T*‖f‖) := by
  apply (meanVelocityMap_apply_norm T hT FInv F₁
    (meanSolver T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f : TimeLp T L2)).trans
  exact mul_le_mul_of_nonneg_left
    (meanSolver_norm T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f) (by positivity)

end EulerMeanVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Quantitative time estimates for the genuine mean inverse

The constants depend explicitly and polynomially on the time interval,
coefficient bounds, and the inverse-frame bound. The only square roots are the
proved finite-time trace/Poincaré factors. These are estimates of the actual
Bochner fields and continuous representatives constructed by the inverse.
-/

noncomputable section


namespace EulerMeanVariationalInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerTimeLp
  EulerTerminalTimePrimitive EulerMeanSolenoidal EulerVolterraConvolution
  EulerTimeH1FieldProduct EulerTimeH1PointwiseBounds EulerTransverseGramInverse
  EulerTransverseStrongEstimates

-- Cache the inherited structures before forming norms of nested operator paths.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance

/-- Restricting F to the actual solenoidal subspace does not increase its norm. -/
theorem solenoidalFrame_norm_le (T : ℝ) (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    ‖solenoidalFrame T F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg F)).2
  intro t
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro z
  exact ((F t).le_opNorm (z : L2)).trans
    (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm t) (norm_nonneg z))

/-- The ordinary projection equation is exactly the Gram equation on L²σ. -/
theorem gram_equation_of_ordinary (F F₁ : L2 →L[ℝ] L2) (f : L2) (a v : solenoidalSpace)
    (h : solenoidalProjection (F.adjoint (F (a : L2))) =
      solenoidalProjection (F.adjoint (f-(2 : ℝ) • F₁ (v : L2)))) :
    gram (F.comp solenoidalSpace.subtypeL) a =
      (F.comp solenoidalSpace.subtypeL).adjoint (f-(2 : ℝ) • F₁ (v : L2)) := by
  apply Subtype.ext
  simpa only [gram, adjoint_comp, Submodule.adjoint_subtypeL, comp_apply,
    Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    solenoidalProjection] using h

private theorem norm_sub_sub_two_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f a b : E) : ‖f-a-(2 : ℝ) • b‖ ≤ ‖f‖+‖a‖+2*‖b‖ := by
  calc
    _ ≤ ‖f-a‖+‖(2 : ℝ) • b‖ := norm_sub_le _ _
    _ = ‖f-a‖+2*‖b‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := add_le_add (norm_sub_le f a) le_rfl

namespace StrongMeanEvolution

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- Inverse-frame application bounds the actual coordinate velocity by B. -/
theorem velocityLp_norm_le
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x) :
    ‖s.velocityLp‖ ≤ ‖FInv‖*‖s.velocityField‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [timeMultiplier_ae T hT (solenoidalFrame T F) s.velocityLp] with t ht
  have hi := (congrArg (fun x : L2 => FInv (projIcc 0 T hT t) x) ht).trans
    (hInv (projIcc 0 T hT t) (s.velocityLp t : L2))
  calc
    ‖s.velocityLp t‖ = ‖FInv (projIcc 0 T hT t) (s.velocityField t)‖ :=
      (congrArg norm hi).symm
    _ ≤ ‖FInv (projIcc 0 T hT t)‖*‖s.velocityField t‖ := (FInv _).le_opNorm _
    _ ≤ ‖FInv‖*‖s.velocityField t‖ :=
      mul_le_mul_of_nonneg_right (FInv.norm_coe_le_norm _) (norm_nonneg _)

/-- The actual physical velocity obeys the explicit derivative-variable bound. -/
theorem velocityField_norm
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) :
    ‖s.velocityField‖ ≤ (1+‖F₁‖*‖FInv‖*Real.sqrt (T^2/2))*‖u‖ := by
  calc
    ‖s.velocityField‖ = ‖meanVelocityMap T hT FInv F₁ u‖ :=
      congrArg norm (s.velocityField_eq_meanVelocityMap hF hRight)
    _ ≤ _ := meanVelocityMap_apply_norm T hT FInv F₁ u

/-- Combining the two actual bounds controls z_t by the original variational variable. -/
theorem velocityLp_norm_from_input
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) :
    ‖s.velocityLp‖ ≤ ‖FInv‖*((1+‖F₁‖*‖FInv‖*Real.sqrt (T^2/2))*‖u‖) :=
  (s.velocityLp_norm_le hInv).trans
    (mul_le_mul_of_nonneg_left (s.velocityField_norm hF hRight) (norm_nonneg FInv))

/-- The actual strong acceleration pays only the inverse Gram and coefficient norms. -/
theorem acceleration_norm
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x) :
    ‖s.acceleration‖ ≤ (‖FInv‖+1)^2*‖F‖*(‖f‖+2*‖F₁‖*‖s.velocityLp‖) := by
  have heq : ∀ᵐ t ∂timeMeasure T,
      gram (extendPath T hT (solenoidalFrame T F) t) (s.acceleration t) =
      (solenoidalFrame T F (projIcc 0 T hT t)).adjoint
        (f t-(2 : ℝ) • solenoidalFrame T F₁ (projIcc 0 T hT t) (s.velocityLp t)) := by
    filter_upwards [s.equation, s.velocity_ae] with t ht hv
    have hh := congrArg (fun v : solenoidalSpace =>
      solenoidalProjection ((F (projIcc 0 T hT t)).adjoint
        (f t-(2 : ℝ) • F₁ (projIcc 0 T hT t) (v : L2)))) hv
    exact gram_equation_of_ordinary (F (projIcc 0 T hT t)) (F₁ (projIcc 0 T hT t))
      (f t) (s.acceleration t) (s.velocityLp t) (ht.trans hh.symm)
  have h := EulerTransverseStrongEstimates.acceleration_norm T (solenoidalFrame T F)
    (solenoidalFrame T F₁) (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
    (solenoidalFrame_lower T FInv F hInv) hT s.velocityLp s.acceleration f heq
  have h' : ‖s.acceleration‖ ≤ (‖FInv‖+1)^2*‖solenoidalFrame T F‖*
      (‖f‖+2*‖solenoidalFrame T F₁‖*‖s.velocityLp‖) := by
    simpa only [meanFrameCoercivity, inv_inv] using h
  apply h'.trans
  gcongr
  · exact solenoidalFrame_norm_le T F
  · exact solenoidalFrame_norm_le T F₁

/-- The product-rule derivative B_t has the corresponding actual L² bound. -/
theorem velocityDerivative_norm :
    ‖s.velocityDerivative‖ ≤ ‖F₁‖*‖s.velocityLp‖+‖F‖*‖s.acceleration‖ := by
  apply (fieldProductDerivative_norm_le T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    s.velocityLp s.acceleration).trans
  exact add_le_add
    (mul_le_mul_of_nonneg_right (solenoidalFrame_norm_le T F₁) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (solenoidalFrame_norm_le T F) (norm_nonneg _))

/-- The actual pressure-gradient residual is controlled without differentiating H. -/
theorem pressureResidual_norm :
    ‖s.pressureResidual‖ ≤ ‖f‖+‖F‖*‖s.acceleration‖+2*‖F₁‖*‖s.velocityLp‖ := by
  have hfa : ‖timeMultiplier T hT (solenoidalFrame T F) s.acceleration‖ ≤ ‖F‖*‖s.acceleration‖ :=
    (timeApply_bound T hT (solenoidalFrame T F) _).trans
      (mul_le_mul_of_nonneg_right (solenoidalFrame_norm_le T F) (norm_nonneg _))
  have hfv : ‖timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp‖ ≤ ‖F₁‖*‖s.velocityLp‖ :=
    (timeApply_bound T hT (solenoidalFrame T F₁) _).trans
      (mul_le_mul_of_nonneg_right (solenoidalFrame_norm_le T F₁) (norm_nonneg _))
  calc
    ‖s.pressureResidual‖ ≤ ‖f‖+
        ‖timeMultiplier T hT (solenoidalFrame T F) s.acceleration‖+
        2*‖timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp‖ :=
      norm_sub_sub_two_smul f
        (timeMultiplier T hT (solenoidalFrame T F) s.acceleration)
        (timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp)
    _ ≤ ‖f‖+‖F‖*‖s.acceleration‖+2*(‖F₁‖*‖s.velocityLp‖) :=
      add_le_add (add_le_add le_rfl hfa) (mul_le_mul_of_nonneg_left hfv (by norm_num))
    _ = _ := by ring

/-- The derived compact-initial-data law has an actual quantitative trace bound. -/
theorem initialPhysicalVelocity_norm
    (hFInv₀ : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (hF₀ : F ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2) :
    ‖s.physicalPath 0‖ ≤ |L| * ‖A‖*Real.sqrt T*‖u‖ := by
  have hz : (s.label 0 : L2) = realPrimitive T u 0 := by
    simpa only [hFInv₀, id_apply] using s.label_eq ⟨0, le_rfl, hT⟩
  have hzbound : ‖(s.label 0 : L2)‖ ≤ Real.sqrt T*‖u‖ := by
    have h := realPrimitive_norm_le T u 0 ⟨le_rfl, hT⟩
    simp only [sub_zero] at h
    exact (congrArg norm hz).trans_le h
  calc
    ‖s.physicalPath 0‖ = |L| * ‖A (s.label 0 : L2)‖ := by
      rw [s.physicalPath_initial hF₀, norm_smul, Real.norm_eq_abs]
    _ ≤ |L| * (‖A‖*‖(s.label 0 : L2)‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) (abs_nonneg L)
    _ ≤ |L| * (‖A‖*(Real.sqrt T*‖u‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzbound (norm_nonneg A)) (abs_nonneg L)
    _ = _ := by ring

/-- The actual continuous velocity is uniformly controlled in time by its
initial trace and the proved L² derivative bound. -/
theorem physicalPath_norm_uniform
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hFInv₀ : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (hF₀ : F ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖s.physicalPath t‖ ≤ |L| * ‖A‖*Real.sqrt T*‖u‖+Real.sqrt T*‖s.velocityDerivative‖ := by
  have hV := s.physical_h1 hF
  apply (norm_le_initial_add_uniform T hT s.velocityDerivative s.physicalPath hV.1 hV.2.2 t ht).trans
  exact add_le_add (s.initialPhysicalVelocity_norm hFInv₀ hF₀) le_rfl

end StrongMeanEvolution
end EulerMeanVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine parameter regularity of the fixed mean form

Restricting a coefficient to the ordinary solenoidal space is itself a bounded
linear map. The actual time multipliers, H¹ transport, trace, and full mean
form therefore inherit parameter regularity from the coefficient paths.
-/

noncomputable section

namespace EulerMeanFixedCoefficientRegularity

open Set ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive EulerMeanSolenoidal
  EulerMeanVariationalInverse EulerMeanFixedSpaceInverse EulerMeanVariationalOperator
  EulerTimeLpCoefficientMap EulerTransverseGramInverse EulerTransverseVariationalInverse
  EulerHilbertCoerciveTransport EulerVolterraConvolution
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance

/-- The actual continuous linear restriction of spatial operators to L²σ. -/
def frameRestriction : (L2 →L[ℝ] L2) →L[ℝ] (solenoidalSpace →L[ℝ] L2) :=
  (compL ℝ solenoidalSpace L2 L2).flip solenoidalSpace.subtypeL

/-- The actual continuous linear restriction of time-dependent spatial operators. -/
def framePathRestriction (T : ℝ) :
    C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) →L[ℝ] C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  frameRestriction.compLeftContinuous ℝ (Icc (0 : ℝ) T)

@[simp] theorem framePathRestriction_apply (T : ℝ) (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    framePathRestriction T F = solenoidalFrame T F := rfl

/-- Solenoidal frame restriction is a norm contraction. -/
theorem framePathRestriction_norm (T : ℝ) : ‖framePathRestriction T‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro F
  simpa only [framePathRestriction_apply, one_mul] using solenoidalFrame_norm_le T F

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : P → C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (M0 A : P → L2 →L[ℝ] L2) (L : ℝ) {n : ℕ∞ω}

/-- The actual restricted frame has the given parameter regularity. -/
theorem contDiff_solenoidalFrame (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun p => solenoidalFrame T (F p)) := by
  change ContDiff ℝ n ((framePathRestriction T) ∘ F)
  exact ContDiff.comp (g := framePathRestriction T) (f := F)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
      (F := C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2)) (framePathRestriction T)) hF

/-- The genuine physical derivative map inherits parameter regularity. -/
theorem contDiff_fixedMeanDerivative (hF : ContDiff ℝ n F) (hF₁ : ContDiff ℝ n F₁) :
    ContDiff ℝ n (fun p => fixedMeanDerivative T hT (F p) (F₁ p)) :=
  contDiff_productDerivative T hT (fun p => solenoidalFrame T (F p))
    (fun p => solenoidalFrame T (F₁ p)) (contDiff_solenoidalFrame T F hF)
    (contDiff_solenoidalFrame T F₁ hF₁)

/-- The genuine displacement primitive map inherits parameter regularity. -/
theorem contDiff_fixedMeanPrimitive (hF : ContDiff ℝ n F) (hF₁ : ContDiff ℝ n F₁) :
    ContDiff ℝ n (fun p => fixedMeanPrimitive T hT (F p) (F₁ p)) :=
  contDiff_const.clm_comp (contDiff_fixedMeanDerivative T hT F F₁ hF hF₁)

/-- The actual initial-trace map inherits parameter regularity. -/
theorem contDiff_fixedMeanTrace (hF : ContDiff ℝ n F) (hF₁ : ContDiff ℝ n F₁) :
    ContDiff ℝ n (fun p => fixedMeanTrace T hT (F p) (F₁ p)) :=
  contDiff_const.clm_comp (contDiff_fixedMeanDerivative T hT F F₁ hF hF₁)

/-- The full mean form, including the nonlocal boundary term, is a genuinely
regular family whenever its actual coefficient paths are. -/
theorem contDiff_fixedMeanOperator
    (hF : ContDiff ℝ n F) (hF₁ : ContDiff ℝ n F₁) (hH : ContDiff ℝ n H)
    (hM0 : ContDiff ℝ n M0) (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun p => fixedMeanOperator T hT (F p) (F₁ p) (H p) (M0 p) (A p) L) := by
  have hD := contDiff_fixedMeanDerivative T hT F F₁ hF hF₁
  have hDadj : ContDiff ℝ n (fun p => (fixedMeanDerivative T hT (F p) (F₁ p)).adjoint) :=
    (realAdjoint (U := TimeLp T solenoidalSpace) (E := TimeLp T L2)).contDiff.comp hD
  have hHC := contDiff_timeMultiplier T hT H hH
  have hC : ContDiff ℝ n (fun p => M0 p+L • A p) := hM0.add (hA.const_smul L)
  have hbase : ContDiff ℝ n (fun p =>
      meanOperator (primitiveTimeLp T hT) (initialTrace T hT)
        (timeMultiplier T hT (H p)) (M0 p+L • A p)) := by
    exact (contDiff_const.sub (contDiff_const.clm_comp (hHC.clm_comp contDiff_const))).add
      (contDiff_const.clm_comp (hC.clm_comp contDiff_const))
  exact hDadj.clm_comp (hbase.clm_comp hD)

end EulerMeanFixedCoefficientRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Spatial translation covariance of the actual fixed mean form

The full form, including its nonlocal initial boundary operator, transforms by
ordinary spatial translation. Consequently its coercivity persists with the
same constant throughout the translated coefficient family.
-/

noncomputable section

namespace EulerMeanFixedTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerTimeLp EulerTerminalTimePrimitive EulerTimeLpBoundedMap
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerVolterraConvolution
  EulerMeanFixedSpaceInverse

-- Reuse the nested Hilbert-space instances in the translation and adjoint identities.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T) (a : Space)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L : ℝ)

/-- The fixed mean operator with genuinely translated spatial coefficients. -/
def translatedMeanOperator : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  fixedMeanOperator T hT (translatePath T a F) (translatePath T a F₁) (translatePath T a H)
    (translateOperator a M0) (translateOperator a A) L

/-- The physical primitive map with genuinely translated coefficients. -/
def translatedMeanPrimitive : TimeLp T solenoidalSpace →L[ℝ] TimeLp T L2 :=
  fixedMeanPrimitive T hT (translatePath T a F) (translatePath T a F₁)

/-- Covariance of the actual physical derivative. -/
theorem fixedMeanDerivative_translate (u : TimeLp T solenoidalSpace) :
    fixedMeanDerivative T hT (translatePath T a F) (translatePath T a F₁)
      (timeSolenoidalTranslation T a u) = timeTranslation T a (fixedMeanDerivative T hT F F₁ u) :=
  frameDerivative_translate T hT a F F₁ u

/-- Covariance of the actual physical primitive. -/
theorem fixedMeanPrimitive_translate (u : TimeLp T solenoidalSpace) :
    translatedMeanPrimitive T hT a F F₁ (timeSolenoidalTranslation T a u) =
      timeTranslation T a (fixedMeanPrimitive T hT F F₁ u) :=
  (congrArg (primitiveTimeLp T hT) (fixedMeanDerivative_translate T hT a F F₁ u)).trans
    (timeTranslation_primitiveTimeLp T hT a (fixedMeanDerivative T hT F F₁ u))

/-- Covariance includes the actual initial trace. -/
theorem fixedMeanTrace_translate (u : TimeLp T solenoidalSpace) :
    fixedMeanTrace T hT (translatePath T a F) (translatePath T a F₁)
      (timeSolenoidalTranslation T a u) = translation a (fixedMeanTrace T hT F F₁ u) :=
  (congrArg (initialTrace T hT) (fixedMeanDerivative_translate T hT a F F₁ u)).trans
    (timeTranslation_initialTrace T hT a (fixedMeanDerivative T hT F F₁ u))

/-- The two actual initial boundary terms transform together. -/
theorem boundaryCoefficient_translate (u : L2) :
    (translateOperator a M0 + L • translateOperator a A) (translation a u) =
      translation a ((M0+L • A) u) := by
  simp only [add_apply, smul_apply, translateOperator_translation, map_add, map_smul]

/-- The whole physical bilinear form is invariant under simultaneous translation. -/
theorem fixedMeanForm_translate (u v : TimeLp T solenoidalSpace) :
    ⟪translatedMeanOperator T hT a F F₁ H M0 A L (timeSolenoidalTranslation T a u),
      timeSolenoidalTranslation T a v⟫_ℝ = ⟪fixedMeanOperator T hT F F₁ H M0 A L u, v⟫_ℝ := by
  have hD (z) := fixedMeanDerivative_translate T hT a F F₁ z
  have hJ (z) := fixedMeanPrimitive_translate T hT a F F₁ z
  have hR (z) := fixedMeanTrace_translate T hT a F F₁ z
  have hkin := (congrArg₂ (fun x y : TimeLp T L2 => ⟪x,y⟫_ℝ) (hD u) (hD v)).trans
    ((timeTranslation T a).inner_map_map (fixedMeanDerivative T hT F F₁ u) (fixedMeanDerivative T hT F F₁ v))
  have hHJ := (congrArg (timeMultiplier T hT (translatePath T a H)) (hJ u)).trans
    (timeMultiplier_translate T hT a H (fixedMeanPrimitive T hT F F₁ u))
  have hpot := (congrArg₂ (fun x y : TimeLp T L2 => ⟪x,y⟫_ℝ) hHJ (hJ v)).trans
    ((timeTranslation T a).inner_map_map
      (timeMultiplier T hT H (fixedMeanPrimitive T hT F F₁ u)) (fixedMeanPrimitive T hT F F₁ v))
  have hCR := (congrArg (translateOperator a M0+L • translateOperator a A) (hR u)).trans
    (boundaryCoefficient_translate a M0 A L (fixedMeanTrace T hT F F₁ u))
  have hboundary := (congrArg₂ (fun x y : L2 => ⟪x,y⟫_ℝ) hCR (hR v)).trans
    ((translation a).inner_map_map ((M0+L • A) (fixedMeanTrace T hT F F₁ u)) (fixedMeanTrace T hT F F₁ v))
  exact (fixedMeanOperator_inner T hT (translatePath T a F) (translatePath T a F₁)
      (translatePath T a H) (translateOperator a M0) (translateOperator a A) L
      (timeSolenoidalTranslation T a u) (timeSolenoidalTranslation T a v)).trans
    ((congrArg₂ (fun x y : ℝ => x+y) (congrArg₂ (fun x y : ℝ => x-y) hkin hpot) hboundary).trans
      (fixedMeanOperator_inner T hT F F₁ H M0 A L u v).symm)

private theorem timeSolenoidalTranslation_neg_cancel (v : TimeLp T solenoidalSpace) :
    timeSolenoidalTranslation T a (timeSolenoidalTranslation T (-a) v) = v :=
  (timeSolenoidalTranslation_add T a (-a) v).trans
    ((congrArg (fun b : Space => timeSolenoidalTranslation T b v) (add_neg_cancel a)).trans
      (timeSolenoidalTranslation_zero T v))

/-- Testing after every spatial translation still determines a Hilbert vector. -/
theorem eq_of_translated_pairing (x y : TimeLp T solenoidalSpace)
    (h : ∀ v, ⟪x, timeSolenoidalTranslation T a v⟫_ℝ = ⟪y, timeSolenoidalTranslation T a v⟫_ℝ) :
    x = y := by
  apply ext_inner_right ℝ
  intro v
  have hv := timeSolenoidalTranslation_neg_cancel T a v
  exact (congrArg (fun w : TimeLp T solenoidalSpace => ⟪x,w⟫_ℝ) hv).symm.trans
    ((h (timeSolenoidalTranslation T (-a) v)).trans
      (congrArg (fun w : TimeLp T solenoidalSpace => ⟪y,w⟫_ℝ) hv))

/-- Covariance is an equality of the actual fixed-space bounded operators. -/
theorem fixedMeanOperator_translate (u : TimeLp T solenoidalSpace) :
    translatedMeanOperator T hT a F F₁ H M0 A L (timeSolenoidalTranslation T a u) =
      timeSolenoidalTranslation T a (fixedMeanOperator T hT F F₁ H M0 A L u) := by
  apply eq_of_translated_pairing T a
  intro v
  exact (fixedMeanForm_translate T hT a F F₁ H M0 A L u v).trans
    ((timeSolenoidalTranslation T a).inner_map_map (fixedMeanOperator T hT F F₁ H M0 A L u) v).symm

/-- The same positive coercivity constant holds for all genuinely translated coefficients. -/
theorem translatedMeanOperator_coercive (c : ℝ)
    (hcoercive : ∀ v, c*‖v‖^2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v,v⟫_ℝ)
    (v : TimeLp T solenoidalSpace) :
    c*‖v‖^2 ≤ ⟪translatedMeanOperator T hT a F F₁ H M0 A L v,v⟫_ℝ := by
  have h := hcoercive (timeSolenoidalTranslation T (-a) v)
  have heq := fixedMeanForm_translate T hT a F F₁ H M0 A L
    (timeSolenoidalTranslation T (-a) v) (timeSolenoidalTranslation T (-a) v)
  have hpair := congrArg (fun w : TimeLp T solenoidalSpace =>
    ⟪translatedMeanOperator T hT a F F₁ H M0 A L w,w⟫_ℝ)
    (timeSolenoidalTranslation_neg_cancel T a v)
  have hnorm := congrArg (fun r : ℝ => c*r^2) ((timeSolenoidalTranslation T (-a)).norm_map v)
  exact hnorm.symm.trans_le (h.trans_eq (heq.symm.trans hpair))

/-- The forcing adjoint transforms by the same actual spatial action. -/
theorem fixedMeanPrimitive_adjoint_translate (f : TimeLp T L2) :
    (translatedMeanPrimitive T hT a F F₁).adjoint (timeTranslation T a f) =
      timeSolenoidalTranslation T a ((fixedMeanPrimitive T hT F F₁).adjoint f) := by
  apply eq_of_translated_pairing T a
  intro v
  exact (adjoint_inner_left (translatedMeanPrimitive T hT a F F₁)
      (timeSolenoidalTranslation T a v) (timeTranslation T a f)).trans
    ((congrArg (fun z : TimeLp T L2 => ⟪timeTranslation T a f,z⟫_ℝ)
        (fixedMeanPrimitive_translate T hT a F F₁ v)).trans
      (((timeTranslation T a).inner_map_map f (fixedMeanPrimitive T hT F F₁ v)).trans
        ((adjoint_inner_left (fixedMeanPrimitive T hT F F₁) v f).symm.trans
          ((timeSolenoidalTranslation T a).inner_map_map ((fixedMeanPrimitive T hT F F₁).adjoint f) v).symm)))

end EulerMeanFixedTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual mean inverse on translated coefficient families

The inverse is built from the translated fixed form with the original proved
coercivity constant. Its solution for translated forcing is exactly the
spatial translation of the original solution. Thus regularity of known
coefficient families yields genuine spatial regularity of the solved field.
-/

noncomputable section

namespace EulerMeanTranslatedInverse

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerTimeLp EulerMeanTimeTranslation EulerMeanFixedSpaceInverse
  EulerMeanFixedTranslation EulerCoerciveProjection EulerHilbertCoerciveParameter
  EulerTransverseGramInverse
open scoped ContDiff

-- Reuse the nested Hilbert-space instances in the inverse and adjoint identities.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L c : ℝ)
  (hc : 0 < c)
  (hcoercive : ∀ v, c*‖v‖^2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v,v⟫_ℝ)

/-- The genuine inverse of the translated fixed mean operator. -/
def translatedMeanInverse (a : Space) : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  coerciveInverse (translatedMeanOperator T hT a F F₁ H M0 A L) c hc
    (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive)

/-- The actual translated forcing-to-coordinate-derivative solver. -/
def translatedMeanSolver (a : Space) : TimeLp T L2 →L[ℝ] TimeLp T solenoidalSpace :=
  (translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive a).comp
    (-(translatedMeanPrimitive T hT a F F₁).adjoint)

/-- The coercive inverse commutes with simultaneous translation of all coefficients. -/
theorem translatedMeanInverse_covariance (a : Space) (g : TimeLp T solenoidalSpace) :
    translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive a (timeSolenoidalTranslation T a g) =
      timeSolenoidalTranslation T a (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive g) := by
  apply (coerciveEquiv (translatedMeanOperator T hT a F F₁ H M0 A L) c hc
    (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive)).injective
  simp only [coerciveEquiv_apply]
  have hl := operator_inverse_apply (translatedMeanOperator T hT a F F₁ H M0 A L) c hc
    (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive) (timeSolenoidalTranslation T a g)
  have hr := (fixedMeanOperator_translate T hT a F F₁ H M0 A L
    (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive g)).trans
    (congrArg (timeSolenoidalTranslation T a)
      (operator_inverse_apply (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive g))
  exact hl.trans hr.symm

/-- The translated actual solve is the spatial orbit of the original solve. -/
theorem translatedMeanSolver_covariance (a : Space) (f : TimeLp T L2) :
    translatedMeanSolver T hT F F₁ H M0 A L c hc hcoercive a (timeTranslation T a f) =
      timeSolenoidalTranslation T a
        (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
          (-(fixedMeanPrimitive T hT F F₁).adjoint f)) := by
  have hforce := (congrArg (fun z : TimeLp T solenoidalSpace => -z)
    (fixedMeanPrimitive_adjoint_translate T hT a F F₁ f)).trans
      ((timeSolenoidalTranslation T a).map_neg ((fixedMeanPrimitive T hT F F₁).adjoint f)).symm
  exact (congrArg (translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive a) hforce).trans
    (translatedMeanInverse_covariance T hT F F₁ H M0 A L c hc hcoercive a
      (-(fixedMeanPrimitive T hT F F₁).adjoint f))

/-- Uniform coercivity gives a uniform inverse norm for the actual translated family. -/
theorem translatedMeanInverse_norm (a : Space) :
    ‖translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive a‖ ≤ c⁻¹ :=
  coerciveInverse_norm_le (translatedMeanOperator T hT a F F₁ H M0 A L) c hc
    (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive)

/-- Known coefficient and forcing smoothness gives actual spatial translation
smoothness of the field solved by the genuine mean inverse. -/
theorem solution_translation_contDiff (f : TimeLp T L2) {n : ℕ∞ω}
    (hO : ContDiff ℝ n (fun a : Space => translatedMeanOperator T hT a F F₁ H M0 A L))
    (hJ : ContDiff ℝ n (fun a : Space => translatedMeanPrimitive T hT a F F₁))
    (hf : ContDiff ℝ n (fun a : Space => timeTranslation T a f)) :
    ContDiff ℝ n (fun a : Space => timeSolenoidalTranslation T a
      (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
        (-(fixedMeanPrimitive T hT F F₁).adjoint f))) := by
  have hAdj : ContDiff ℝ n (fun a : Space => (translatedMeanPrimitive T hT a F F₁).adjoint) :=
    (realAdjoint (U := TimeLp T solenoidalSpace) (E := TimeLp T L2)).contDiff.comp hJ
  have hforce : ContDiff ℝ n (fun a : Space =>
      -(translatedMeanPrimitive T hT a F F₁).adjoint (timeTranslation T a f)) :=
    (hAdj.clm_apply hf).neg
  have hsol := contDiff_coerciveSolution_variable
    (fun a : Space => translatedMeanOperator T hT a F F₁ H M0 A L) (fun _ => c) (fun _ => hc)
    (fun a => translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive)
    (fun a : Space => -(translatedMeanPrimitive T hT a F F₁).adjoint (timeTranslation T a f)) hO hforce
  have heq : (fun a : Space => translatedMeanSolver T hT F F₁ H M0 A L c hc hcoercive a (timeTranslation T a f)) =
      (fun a : Space => timeSolenoidalTranslation T a
        (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
          (-(fixedMeanPrimitive T hT F F₁).adjoint f))) :=
    funext (fun a => translatedMeanSolver_covariance T hT F F₁ H M0 A L c hc hcoercive a f)
  exact Eq.mp (congrArg (fun g : Space → TimeLp T solenoidalSpace => ContDiff ℝ n g) heq) hsol

end EulerMeanTranslatedInverse
end
end EulerChunkUnit


