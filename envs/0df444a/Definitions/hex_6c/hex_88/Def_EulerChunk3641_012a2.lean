-- Prove2me | Definitions.hex_6c.hex_88.Def_EulerChunk3641_012a2
-- name    : EulerChunk3641_012a2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:36:16.234148+00:00
-- url     : https://prove2.me/theorems/6c88b5b6-5229-55bb-94d5-d976ec259e34
-- title:
--   EulerChunk3641_012a2
-- statement:
--   EulerChunk3641_012a2 following staged handoff handoffs/euler/012a2/chunk_012a2.lean (gate run148 restage of EulerChunk3641_012a). Euler chunk 012a2 continuing the EulerChunk3641 sequence; predecessor EulerChunk3641_011gb2 is now published (job 613e2d3f PUBLISHED tid e0c45471-7fcb-570f-8a5d-9332674cc1ab, published module Definitions.Def_EulerChunk3641_011gb2). The staged 012a file imported the never-published Def_EulerChunk3641_011gb; gate148 re-pointed only that import line to Def_EulerChunk3641_011gb2, with the remaining imports and body byte-identical. Sandbox-validated under Lean v4.33.1 (lake build EXIT0).
-- source:
--   Local v4.33.1 port; see handoffs/euler/012a2/chunk_012a2.lean (gate run148).

import Definitions.hex_e0.hex_c4.Def_EulerChunk3641_011gb2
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
# The actual mean strong equation and initial velocity condition

The time variational solution is upgraded to genuine H² solenoidal coordinates
using its derived AC momentum and the constructed coercive Gram inverse. The
initial momentum trace then cancels the original M0 boundary term. The final
fields contain the actual projected equation (9) and `z_t(0)=L A z(0)`.
-/

noncomputable section


namespace EulerMeanVariationalInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerTimeLp
  EulerTerminalTimePrimitive EulerMeanSolenoidal EulerVolterraConvolution
  EulerTransverseGramInverse EulerTransverseGramPath EulerTransverseCoordinateRegularity
  EulerTransverseMomentumRegularity EulerTransverseStrongAlgebra EulerTransverseStrongEquation

/-- The source's strong mean evolution, with actual time functions and actual
Bochner L² acceleration. Every derivative assertion concerns these functions. -/
structure StrongMeanEvolution (T : ℝ) (hT : 0 ≤ T)
    (FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (A : L2 →L[ℝ] L2) (L : ℝ) (u f : TimeLp T L2) where
  label : ℝ → solenoidalSpace
  velocity : ℝ → solenoidalSpace
  velocityLp : TimeLp T solenoidalSpace
  velocity_ae : (velocityLp : ℝ → solenoidalSpace) =ᵐ[timeMeasure T] velocity
  acceleration : TimeLp T solenoidalSpace
  label_eq : ∀ t : Icc (0 : ℝ) T,
    (label t : L2) = FInv t (realPrimitive T u t)
  label_ac : AbsolutelyContinuousOnInterval label 0 T
  velocity_ac : AbsolutelyContinuousOnInterval velocity 0 T
  terminal : label T = 0
  initial_velocity : (velocity 0 : L2) = L • A (label 0 : L2)
  label_derivative : ∀ᵐ t ∂timeMeasure T, HasDerivAt label (velocity t) t
  velocity_derivative : ∀ᵐ t ∂timeMeasure T, HasDerivAt velocity (acceleration t) t
  equation : ∀ᵐ t ∂timeMeasure T,
    solenoidalProjection ((extendPath T hT F t).adjoint
      (extendPath T hT F t (acceleration t : L2))) =
    solenoidalProjection ((extendPath T hT F t).adjoint
      (f t - (2 : ℝ) • extendPath T hT F₁ t (velocity t : L2)))

/-- At the initial identity frame, the derived momentum condition cancels M0.
The range assumption here is only the genuine solenoidal range of A. -/
theorem initial_momentum_cancellation (F₀ F₁ M0 A : L2 →L[ℝ] L2) (L : ℝ)
    (hF₀ : F₀ = ContinuousLinearMap.id ℝ L2) (hF₁ : F₁ = M0)
    (z v : solenoidalSpace) (hAz : A (z : L2) ∈ solenoidalSpace)
    (hm : gram (F₀.comp solenoidalSpace.subtypeL) v +
      (F₀.comp solenoidalSpace.subtypeL).adjoint (F₁ (z : L2)) =
      (F₀.comp solenoidalSpace.subtypeL).adjoint ((M0+L • A) (z : L2))) :
    (v : L2) = L • A (z : L2) := by
  subst F₀ F₁
  have hm' : v + solenoidalSpace.orthogonalProjectionOnto (M0 (z : L2)) =
      solenoidalSpace.orthogonalProjectionOnto ((M0+L • A) (z : L2)) := by
    simpa only [id_comp, gram, Submodule.adjoint_subtypeL, comp_apply,
      Submodule.subtypeL_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using hm
  simp only [add_apply, smul_apply, map_add, map_smul] at hm'
  have hv : v = L • solenoidalSpace.orthogonalProjectionOnto (A (z : L2)) := by
    apply add_left_cancel (a := solenoidalSpace.orthogonalProjectionOnto (M0 (z : L2)))
    exact (add_comm _ _).trans hm'
  have hproj : (solenoidalSpace.orthogonalProjectionOnto (A (z : L2)) : L2) = A (z : L2) :=
    congrArg (fun w : solenoidalSpace => (w : L2))
      (solenoidalSpace.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A (z : L2), hAz⟩)
  have he := congrArg (fun w : solenoidalSpace => (w : L2)) hv
  change (v : L2) = L • (solenoidalSpace.orthogonalProjectionOnto (A (z : L2)) : L2) at he
  exact he.trans (congrArg (fun x : L2 => L • x) hproj)

/-- A frame Gram equation on L²σ is exactly the ordinary projected spatial equation. -/
theorem ordinary_projected_equation (F F₁ : L2 →L[ℝ] L2) (f : L2)
    (a v : solenoidalSpace)
    (h : gram (F.comp solenoidalSpace.subtypeL) a =
      (F.comp solenoidalSpace.subtypeL).adjoint (f-(2 : ℝ) • F₁ (v : L2))) :
    solenoidalProjection (F.adjoint (F (a : L2))) =
      solenoidalProjection (F.adjoint (f-(2 : ℝ) • F₁ (v : L2))) := by
  have he := congrArg (fun w : solenoidalSpace => (w : L2)) h
  simpa only [gram, adjoint_comp, Submodule.adjoint_subtypeL, comp_apply,
    Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    solenoidalProjection] using he

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv F F₁ F₂ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (M0 A : L2 →L[ℝ] L2) (L : ℝ)

/-- A genuine mean weak solution has actual H² label coordinates, the literal
projected equation, and the original initial velocity condition. -/
theorem meanWeakSolution_strong
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hF₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F₁) (F₂ t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (hFInv₀ : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (hF₁₀ : F₁ ⟨0, le_rfl, hT⟩ = M0)
    (hODE : ∀ t, F₂ t = -(H t).comp (F t))
    (hAσ : ∀ z : L2, z ∈ solenoidalSpace → A z ∈ solenoidalSpace)
    (u : meanDerivatives T hT FInv) (f : TimeLp T L2)
    (hu : ∀ w : meanDerivatives T hT FInv,
      ⟪(u : TimeLp T L2), (w : TimeLp T L2)⟫_ℝ-
        ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv w⟫_ℝ+
        ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv w⟫_ℝ+
        L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv w⟫_ℝ =
        -⟪f, meanPrimitive T hT FInv w⟫_ℝ) :
    Nonempty (StrongMeanEvolution T hT FInv F F₁ A L (u : TimeLp T L2) f) := by
  let Q := solenoidalFrame T F
  let Q₁ := solenoidalFrame T F₁
  let Q₂ := solenoidalFrame T F₂
  let c := meanFrameCoercivity T FInv
  have hc : 0 < c := meanFrameCoercivity_pos T FInv
  have hQ : ∀ t x, c*‖x‖^2 ≤ ‖Q t x‖^2 := solenoidalFrame_lower T FInv F hInv
  have hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t :=
    solenoidalFrame_hasDerivWithinAt T hT F F₁ hF
  have hd₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t :=
    solenoidalFrame_hasDerivWithinAt T hT F₁ F₂ hF₁
  have hRange : ∀ t : Icc (0 : ℝ) T, ∃ x : solenoidalSpace, Q t x = realPrimitive T (u : TimeLp T L2) t :=
    meanPrimitive_in_frame_range T hT FInv F hRight u
  have hframe : ∀ t, Q₂ t = -(H t).comp (Q t) := solenoidalFrame_ode T F F₂ H hODE
  obtain ⟨p, hpAC, hp₀, hp, hpder⟩ :=
    meanMomentum_with_initial T hT FInv F F₁ hF hInv H M0 A L u f hu
  let z := coordinatePrimitive T hT Q c hc hQ (u : TimeLp T L2)
  let v := velocityRepresentative T hT Q Q₁ c hc hQ (u : TimeLp T L2) p
  let a := coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H (u : TimeLp T L2) f
  have hV := velocityRepresentative_h1 T hT Q Q₁ Q₂ c hc hQ hd hd₁
    H (u : TimeLp T L2) f hRange p hpAC hp hpder
  have hz : ∀ t : Icc (0 : ℝ) T, (z t : L2) = FInv t (realPrimitive T (u : TimeLp T L2) t) := by
    intro t
    have hrec := coordinatePrimitive_reconstruct_of_range T hT Q c hc hQ
      (u : TimeLp T L2) hRange t
    have hi := congrArg (fun x : L2 => FInv t x) hrec
    change FInv t (F t (z t : L2)) = _ at hi
    exact (hInv t (z t : L2)).symm.trans hi
  have hF₀ : F ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2 := by
    apply ContinuousLinearMap.ext
    intro x
    simpa only [hFInv₀, id_apply] using hInv ⟨0, le_rfl, hT⟩ x
  have hz₀ : (z 0 : L2) = meanTrace T hT FInv u := by
    have h := hz ⟨0, le_rfl, hT⟩
    exact h.trans (congrArg (fun G : L2 →L[ℝ] L2 =>
      G (realPrimitive T (u : TimeLp T L2) 0)) hFInv₀)
  refine ⟨{
    label := z
    velocity := v
    velocityLp := coordinateDerivative T hT Q Q₁ c hc hQ (u : TimeLp T L2)
    velocity_ae := hV.2.1
    acceleration := a
    label_eq := hz
    label_ac := coordinatePrimitive_absolutelyContinuous T hT Q Q₁ c hc hQ hd (u : TimeLp T L2)
    velocity_ac := hV.1
    terminal := coordinatePrimitive_terminal T hT Q c hc hQ (u : TimeLp T L2)
    initial_velocity := ?_
    label_derivative := ?_
    velocity_derivative := hV.2.2
    equation := ?_
  }⟩
  · have hm := velocityRepresentative_momentum T hT Q Q₁ c hc hQ (u : TimeLp T L2) p 0
    simp only [extendPath, projIcc_of_mem hT ⟨le_rfl, hT⟩,
      gramPath, mixedPath] at hm
    have hm := hm.trans hp₀
    change gram ((F ⟨0, le_rfl, hT⟩).comp solenoidalSpace.subtypeL) (v 0) +
      ((F ⟨0, le_rfl, hT⟩).comp solenoidalSpace.subtypeL).adjoint
        (F₁ ⟨0, le_rfl, hT⟩ (z 0 : L2)) =
      ((F ⟨0, le_rfl, hT⟩).comp solenoidalSpace.subtypeL).adjoint
        ((M0+L • A) (meanTrace T hT FInv u)) at hm
    have hb := congrArg (fun x : L2 =>
      ((F ⟨0, le_rfl, hT⟩).comp solenoidalSpace.subtypeL).adjoint ((M0+L • A) x)) hz₀.symm
    exact initial_momentum_cancellation _ _ M0 A L hF₀ hF₁₀ (z 0) (v 0)
      (hAσ (z 0 : L2) (z 0).property) (hm.trans hb)
  · filter_upwards [coordinatePrimitive_hasDerivAt_ae T hT Q Q₁ c hc hQ hd
      (u : TimeLp T L2), hV.2.1] with t hdt hvt
    exact hdt.congr_deriv hvt
  · filter_upwards [velocityRepresentative_projected_equation T hT Q Q₁ Q₂ c hc hQ hd hd₁
      H (u : TimeLp T L2) f hRange hframe p hpAC hp hpder, hV.2.1] with t he hvt
    have hr := congrArg (fun w : solenoidalSpace =>
      (Q (projIcc 0 T hT t)).adjoint (f t - (2 : ℝ) • Q₁ (projIcc 0 T hT t) w)) hvt
    exact ordinary_projected_equation (F (projIcc 0 T hT t)) (F₁ (projIcc 0 T hT t))
      (f t) (a t) (v t) (he.trans hr)

end EulerMeanVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Strong regularity of the genuinely constructed mean inverse

The result applies the strong-coordinate theorem to the actual coercive solve.
The input boundary inequality still has to be supplied by the concrete cutoff
operator and harmonic localization. No solution, momentum equation, acceleration,
or initial velocity condition is included in the hypotheses.
-/

noncomputable section

namespace EulerMeanVariationalInverse

open Set InnerProductSpace EulerTimeLp EulerTerminalTimePrimitive EulerMeanSolenoidal
  EulerVolterraConvolution

/-- The actual bounded mean solution operator produces a strong mean evolution
with the literal projected equation and original initial velocity condition. -/
theorem meanSolver_strong (T : ℝ) (hT : 0 ≤ T)
    (FInv F F₁ F₂ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (M0 A : L2 →L[ℝ] L2) (L K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hFInv₀ : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K*‖z‖^2)
    (hboundary : ∀ z : L2, z ∈ solenoidalSpace →
      -B*‖z‖^2 ≤ ⟪M0 z, z⟫_ℝ+L*⟪A z, z⟫_ℝ)
    (hsmall : K*(T^2/2)+B*T ≤ 1/2)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hF₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F₁) (F₂ t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (hF₁₀ : F₁ ⟨0, le_rfl, hT⟩ = M0)
    (hODE : ∀ t, F₂ t = -(H t).comp (F t))
    (hAσ : ∀ z : L2, z ∈ solenoidalSpace → A z ∈ solenoidalSpace)
    (f : TimeLp T L2) :
    Nonempty (StrongMeanEvolution T hT FInv F F₁ A L
      (meanSolver T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f) f) :=
  meanWeakSolution_strong T hT FInv F F₁ F₂ H M0 A L hF hF₁ hInv hRight hFInv₀ hF₁₀ hODE hAσ
    (meanSolver T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f) f
    (meanSolver_weak T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f)

end EulerMeanVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual initial support in physical-label coordinates for the mean boundary operator. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal

theorem scaledBoundary_zero_outside (ℓ : ℝ) (hℓ : 0 < ℓ) (z : L2) :
    ∀ᵐ x ∂volume, 2 < ‖ℓ • x‖ → boundaryOperator (scaledCutoff ℓ hℓ) z x = 0 := by
  have H := (ae_restrict_iff' (isClosed_tsupport (scaledCutoff ℓ hℓ).field).measurableSet.compl).1
    (boundaryOperator_zero_off_support (scaledCutoff ℓ hℓ) z)
  filter_upwards [H] with x hx
  intro hnorm
  apply hx
  intro hm
  exact (not_le_of_gt hnorm) (scaledCutoff_support ℓ hℓ hm)

theorem scaledBoundary_multiple_zero_outside (ℓ : ℝ) (hℓ : 0 < ℓ) (L : ℝ) (z : L2) :
    ∀ᵐ x ∂volume, 2 < ‖ℓ • x‖ → (L • boundaryOperator (scaledCutoff ℓ hℓ) z : L2) x = 0 := by
  filter_upwards [scaledBoundary_zero_outside ℓ hℓ z,
    Lp.coeFn_smul L (boundaryOperator (scaledCutoff ℓ hℓ) z)] with x hx hs
  intro hnorm
  rw [hs]
  change L • boundaryOperator (scaledCutoff ℓ hℓ) z x = 0
  rw [hx hnorm, smul_zero]

/-- Any continuous representative of the actual initial boundary velocity has this support. -/
theorem scaledBoundary_continuous_support (ℓ : ℝ) (hℓ : 0 < ℓ) (L : ℝ) (z : L2)
    (b : Space → Space) (hb : Continuous b)
    (hrep : b =ᵐ[volume] (L • boundaryOperator (scaledCutoff ℓ hℓ) z : L2)) :
    tsupport b ⊆ {x : Space | ‖ℓ • x‖ ≤ 2} := by
  have hU : IsOpen {x : Space | 2 < ‖ℓ • x‖} :=
    isOpen_lt continuous_const (continuous_const_smul ℓ).norm
  have hae : b =ᵐ[volume.restrict {x : Space | 2 < ‖ℓ • x‖}] 0 := by
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [hrep, scaledBoundary_multiple_zero_outside ℓ hℓ L z] with x hx hz
    intro hnorm
    exact hx.trans (hz hnorm)
  have hzero := MeasureTheory.Measure.eqOn_open_of_ae_eq hae hU hb.continuousOn
    continuous_const.continuousOn
  apply closure_minimal _ (isClosed_le (continuous_const_smul ℓ).norm continuous_const)
  intro x hx
  by_contra h
  have hnorm : 2 < ‖ℓ • x‖ := lt_of_not_ge h
  exact hx (hzero hnorm)

theorem scaledBoundary_continuous_compact (ℓ : ℝ) (hℓ : 0 < ℓ) (L : ℝ) (z : L2)
    (b : Space → Space) (hb : Continuous b)
    (hrep : b =ᵐ[volume] (L • boundaryOperator (scaledCutoff ℓ hℓ) z : L2)) :
    HasCompactSupport b := by
  apply (isCompact_closedBall (0 : Space) (2/ℓ)).of_isClosed_subset (isClosed_tsupport b)
  intro x hx
  have hs := scaledBoundary_continuous_support ℓ hℓ L z b hb hrep hx
  change ‖ℓ • x‖ ≤ 2 at hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ] at hs
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact (le_div_iff₀ hℓ).2 (by simpa only [mul_comm] using hs)

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual strong mean inverse under the manuscript's spatial hypotheses. -/

noncomputable section

namespace EulerMeanSourceInverse

open MeasureTheory Set InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanHarmonic EulerMeanBoundary EulerLiftedPressure EulerTimeLp
  EulerMeanVariationalInverse EulerVolterraConvolution
open scoped NNReal

/-- The constructed source mean inverse has H² solenoidal coordinates and the
original compact-support-producing initial velocity condition. -/
theorem sourceMeanSolver_strong (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (M : Space → Space →L[ℝ] Space) (hM : AEStronglyMeasurable M volume)
    (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
    (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4)
    (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : Space, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v : Space, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (FInv F F₁ F₂ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (K : ℝ) (hK : 0 ≤ K)
    (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K*‖z‖^2)
    (hsmall : K*(T^2/2) + Be*T + boundaryLocalizationC2*Bc*r^3*T ≤ 1/2)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hF₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F₁) (F₂ t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (hF₁₀ : F₁ ⟨0, le_rfl, hT⟩ = coefficientOperator M hM C hC)
    (hODE : ∀ t, F₂ t = -(H t).comp (F t)) (f : TimeLp T L2) :
    Nonempty (StrongMeanEvolution T hT FInv F F₁ (boundaryOperator (scaledCutoff ℓ hℓ)) L
      (sourceMeanSolver T hT ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter
        hext hcore FInv H K hK hF0 hH hsmall f) f) :=
  meanSolver_strong T hT FInv F F₁ F₂ H (coefficientOperator M hM C hC)
    (boundaryOperator (scaledCutoff ℓ hℓ)) L K (effectiveNegativeBound Be Bc r)
    hK (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0 hH
    (scaled_mean_boundary_lower_bound ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (source_smallness T K Be Bc r hsmall)
    hF hF₁ hInv hRight hF₁₀ hODE
    (fun z _ => boundaryOperator_solenoidal (scaledCutoff ℓ hℓ) z) f

theorem sourceStrong_initial_ae_support (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (L : ℝ) (u f : TimeLp T L2)
    (S : StrongMeanEvolution T hT FInv F F₁ (boundaryOperator (scaledCutoff ℓ hℓ)) L u f) :
    ∀ᵐ x ∂volume, 2 < ‖ℓ • x‖ → (S.velocity 0 : L2) x = 0 := by
  have H := scaledBoundary_multiple_zero_outside ℓ hℓ L (S.label 0 : L2)
  rw [← S.initial_velocity] at H
  exact H

/-- A continuous representative of the actual initial mean velocity is compactly supported. -/
theorem sourceStrong_initial_compact (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (L : ℝ) (u f : TimeLp T L2)
    (S : StrongMeanEvolution T hT FInv F F₁ (boundaryOperator (scaledCutoff ℓ hℓ)) L u f)
    (b : Space → Space) (hb : Continuous b) (hrep : b =ᵐ[volume] (S.velocity 0 : L2)) :
    HasCompactSupport b := by
  apply scaledBoundary_continuous_compact ℓ hℓ L (S.label 0 : L2) b hb
  rw [← S.initial_velocity]
  exact hrep

end EulerMeanSourceInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual translated coefficient operators for the mean equation

The translated operator is literal conjugation by spatial translation on
ordinary L². Its Bochner multiplier and H¹ frame derivative obey exact
covariance, including the terminal primitive and initial trace.
-/

noncomputable section

namespace EulerMeanOperatorTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerTimeLp EulerTerminalTimePrimitive EulerTimeLpBoundedMap
  EulerMeanTimeTranslation EulerVolterraConvolution EulerMeanVariationalInverse
  EulerTimeH1OperatorProduct

/-- Literal spatial conjugation of a bounded operator on ordinary L². -/
def translateOperator (a : Space) (A : L2 →L[ℝ] L2) : L2 →L[ℝ] L2 :=
  (translation a).toContinuousLinearMap.comp
    (A.comp (translation (-a)).toContinuousLinearMap)

@[simp] theorem translateOperator_apply (a : Space) (A : L2 →L[ℝ] L2) (u : L2) :
    translateOperator a A u = translation a (A (translation (-a) u)) := rfl

/-- Applying the translated coefficient to the translated field is exact covariance. -/
theorem translateOperator_translation (a : Space) (A : L2 →L[ℝ] L2) (u : L2) :
    translateOperator a A (translation a u) = translation a (A u) := by
  simp only [translateOperator_apply, translation_add, neg_add_cancel, translation_zero]

@[simp] theorem translateOperator_zero (A : L2 →L[ℝ] L2) : translateOperator 0 A = A := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [translateOperator_apply, neg_zero, translation_zero]

theorem translateOperator_add (a : Space) (A B : L2 →L[ℝ] L2) :
    translateOperator a (A+B) = translateOperator a A + translateOperator a B := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [translateOperator_apply, add_apply, map_add]

theorem translateOperator_smul (a : Space) (c : ℝ) (A : L2 →L[ℝ] L2) :
    translateOperator a (c • A) = c • translateOperator a A := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [translateOperator_apply, smul_apply, map_smul]

theorem translateOperator_neg_cancel (a : Space) (A : L2 →L[ℝ] L2) :
    translateOperator (-a) (translateOperator a A) = A := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [translateOperator_apply, neg_neg, translation_add, neg_add_cancel, translation_zero]

theorem translateOperator_norm_le (a : Space) (A : L2 →L[ℝ] L2) :
    ‖translateOperator a A‖ ≤ ‖A‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro u
  calc
    ‖translateOperator a A u‖ = ‖A (translation (-a) u)‖ := (translation a).norm_map _
    _ ≤ ‖A‖*‖translation (-a) u‖ := A.le_opNorm _
    _ = ‖A‖*‖u‖ := by rw [(translation (-a)).norm_map]

theorem translateOperator_norm (a : Space) (A : L2 →L[ℝ] L2) :
    ‖translateOperator a A‖ = ‖A‖ := by
  apply le_antisymm (translateOperator_norm_le a A)
  have h := translateOperator_norm_le (-a) (translateOperator a A)
  simpa only [translateOperator_neg_cancel] using h

/-- Translate the spatial operator at every time in the coefficient path. -/
def translatePath (T : ℝ) (a : Space) (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) :=
  ⟨fun t => translateOperator a (F t),
    continuous_const.clm_comp (F.continuous.clm_comp continuous_const)⟩

@[simp] theorem translatePath_apply (T : ℝ) (a : Space)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (t : Icc (0 : ℝ) T) :
    translatePath T a F t = translateOperator a (F t) := rfl

theorem translatePath_norm_le (T : ℝ) (a : Space)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) : ‖translatePath T a F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le (translatePath T a F) (norm_nonneg F)).2
  intro t
  exact (translateOperator_norm_le a (F t)).trans (F.norm_coe_le_norm t)

/-- Translation commutes with the genuine time multiplier. -/
theorem timeMultiplier_translate (T : ℝ) (hT : 0 ≤ T) (a : Space)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T L2) :
    timeMultiplier T hT (translatePath T a F) (timeTranslation T a u) =
      timeTranslation T a (timeMultiplier T hT F u) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT (translatePath T a F) (timeTranslation T a u),
    timeTranslation_ae T a u, timeTranslation_ae T a (timeMultiplier T hT F u),
    timeMultiplier_ae T hT F u] with t ht hu hτ hF
  exact (ht.trans (congrArg (translateOperator a (F (projIcc 0 T hT t))) hu)).trans
    ((translateOperator_translation a (F (projIcc 0 T hT t)) (u t)).trans
      ((congrArg (translation a) hF).symm.trans hτ.symm))

/-- The actual solenoidal frame multiplier has the corresponding covariance. -/
theorem frameMultiplier_translate (T : ℝ) (hT : 0 ≤ T) (a : Space)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T solenoidalSpace) :
    timeMultiplier T hT (solenoidalFrame T (translatePath T a F))
        (timeSolenoidalTranslation T a u) =
      timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) u) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT (solenoidalFrame T (translatePath T a F))
      (timeSolenoidalTranslation T a u), timeSolenoidalTranslation_ae T a u,
    timeTranslation_ae T a (timeMultiplier T hT (solenoidalFrame T F) u),
    timeMultiplier_ae T hT (solenoidalFrame T F) u] with t ht hu hτ hF
  have hu' := congrArg (fun z : solenoidalSpace => (z : L2)) hu
  change (timeSolenoidalTranslation T a u t : L2) = translation a (u t : L2) at hu'
  exact (ht.trans (congrArg (translateOperator a (F (projIcc 0 T hT t))) hu')).trans
    ((translateOperator_translation a (F (projIcc 0 T hT t)) (u t : L2)).trans
      ((congrArg (translation a) hF).symm.trans hτ.symm))

/-- The genuine H¹ product derivative commutes with translated coefficients. -/
theorem frameDerivative_translate (T : ℝ) (hT : 0 ≤ T) (a : Space)
    (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T solenoidalSpace) :
    productDerivative T hT (solenoidalFrame T (translatePath T a F))
        (solenoidalFrame T (translatePath T a F₁)) (timeSolenoidalTranslation T a u) =
      timeTranslation T a
        (productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁) u) := by
  change timeMultiplier T hT (solenoidalFrame T (translatePath T a F₁))
      (primitiveTimeLp T hT (timeSolenoidalTranslation T a u))+
    timeMultiplier T hT (solenoidalFrame T (translatePath T a F)) (timeSolenoidalTranslation T a u) = _
  have h₁ := (congrArg (timeMultiplier T hT (solenoidalFrame T (translatePath T a F₁)))
    (timeSolenoidalTranslation_primitiveTimeLp T hT a u)).trans
    (frameMultiplier_translate T hT a F₁ (primitiveTimeLp T hT u))
  exact (congrArg₂ (fun x y : TimeLp T L2 => x+y) h₁ (frameMultiplier_translate T hT a F u)).trans
    ((timeTranslation T a).map_add _ _).symm

end EulerMeanOperatorTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Identification of the translated mean coefficients

Literal L² operator conjugation agrees with translation of the actual bounded
matrix fields and the actual smooth compact cutoffs in the Newtonian boundary
operator. These identities connect the fixed inverse to spatial coefficient
calculus.
-/

noncomputable section

namespace EulerMeanOperatorTranslation

open ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanCoefficients
  EulerMeanBoundary

/-- Conjugation of the genuine multiplier is multiplication by the translated field. -/
theorem translateOperator_multiplier (a : Space) (A : Field) :
    translateOperator a (multiplier A) = multiplier (translated A a) := by
  apply ContinuousLinearMap.ext
  intro u
  have h := multiplier_translation A a (translation (-a) u)
  change translateOperator a (multiplier A) u = _ at h
  simpa only [translation_add, add_neg_cancel, translation_zero] using h

/-- The actual uniformly continuous coefficient path translates by spatial conjugation. -/
theorem translatePath_operatorPath (T : ℝ)
    (A : C(Set.Icc (0 : ℝ) T, Field)) (a : Space) :
    translatePath T a (operatorPath T A) = operatorPath T (translatedPath T A a) := by
  apply ContinuousMap.ext
  intro t
  exact translateOperator_multiplier a (A t)

/-- Conjugation translates both actual cutoffs in the Newtonian boundary operator. -/
theorem translateOperator_mixedBoundary (a : Space) (χ ψ : Cutoff) :
    translateOperator a (mixedBoundaryOperator χ ψ) =
      mixedBoundaryOperator (χ.translate a) (ψ.translate a) := by
  apply ContinuousLinearMap.ext
  intro u
  have h := mixedBoundaryOperator_translation a χ ψ (translation (-a) u)
  change translateOperator a (mixedBoundaryOperator χ ψ) u = _ at h
  simpa only [translation_add, add_neg_cancel, translation_zero] using h

/-- The source's diagonal boundary operator is exactly translated in the fixed inverse. -/
theorem translateOperator_boundary (a : Space) (χ : Cutoff) :
    translateOperator a (boundaryOperator χ) = boundaryOperator (χ.translate a) :=
  translateOperator_mixedBoundary a χ χ

end EulerMeanOperatorTranslation
end
end EulerChunkUnit


