-- Prove2me | Definitions.hex_0d.hex_70.Def_EulerChunk3641_013ea2
-- name    : EulerChunk3641_013ea2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:44:19.277029+00:00
-- url     : https://prove2.me/theorems/0d700a65-6a7d-5231-a4cd-d10de2b199d2
-- title:
--   EulerChunk3641_013ea2
-- statement:
--   EulerChunk3641_013ea2 is a continuation chunk in the Euler mean-packet development, following the published chunk 013db2. It continues the Euler chunk development with the same proofs as the staged 013ea development repointed to the published 013db2 predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/euler/013ea2/chunk_013ea2.lean (gate run194).

import Definitions.hex_04.hex_2a.Def_EulerChunk3641_013db2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

section EulerChunkUnit

/-!
The actual endpoint energy in the activation argument.  Paths are genuine
initial-zero Bochner H¹ paths, and the zero-terminal correction is solved in
the existing closed transverse derivative space.  Symmetry, positivity and
minimum energy are conclusions of the construction.
-/

noncomputable section


namespace EulerTransverseEndpointEnergy

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTransverseVariationalInverse
  EulerDirichletEndpointReduction

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

variable (T : ℝ) (hT : 0 ≤ T) (m : Icc (0 : ℝ) T → E)
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))

/-- The physical kinetic-minus-potential form on all initial-zero H¹ paths. -/
def energyOperator : TimeLp T E →L[ℝ] TimeLp T E :=
  dirichletOperator (initialPrimitiveTimeLp T hT) (timeMultiplier T hT H)

theorem energyOperator_inner (u v : TimeLp T E) :
    ⟪energyOperator T hT H u, v⟫_ℝ = ⟪u, v⟫_ℝ -
      ⟪timeMultiplier T hT H (initialPrimitiveTimeLp T hT u),
        initialPrimitiveTimeLp T hT v⟫_ℝ :=
  dirichletOperator_inner _ _ u v

/-- The source upper Hessian bound and time smallness give actual coercivity,
also when the terminal value is nonzero. -/
theorem energyOperator_coercive (K : ℝ) (hK : 0 ≤ K)
    (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
    (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2) (u : TimeLp T E) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ⟪energyOperator T hT H u, u⟫_ℝ :=
  dirichletOperator_coercive (initialPrimitiveTimeLp (E := E) T hT)
    (timeMultiplier T hT H) (T ^ 2 / 2) K hK
    (initialPrimitiveTimeLp_norm_sq_le T hT)
    (timeMultiplier_quadratic_upper T hT H K hH) hsmall u

omit [CompleteSpace E] in
theorem timeMultiplier_symmetric (hH : ∀ t, (H t).IsSymmetric) :
    (timeMultiplier T hT H).IsSymmetric := by
  intro u v
  change ⟪timeMultiplier T hT H u, v⟫_ℝ = ⟪u, timeMultiplier T hT H v⟫_ℝ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeMultiplier_ae T hT H u, timeMultiplier_ae T hT H v]
    with t hu hv
  rw [hu, hv]
  exact hH (projIcc 0 T hT t) (u t) (v t)

theorem energyOperator_symmetric (hH : ∀ t, (H t).IsSymmetric) :
    (energyOperator T hT H).IsSymmetric := by
  intro u v
  change ⟪energyOperator T hT H u, v⟫_ℝ = ⟪u, energyOperator T hT H v⟫_ℝ
  rw [energyOperator_inner, real_inner_comm (energyOperator T hT H v) u,
    energyOperator_inner, real_inner_comm u v]
  congr 1
  have hs := timeMultiplier_symmetric T hT H hH
    (initialPrimitiveTimeLp T hT u) (initialPrimitiveTimeLp T hT v)
  change ⟪timeMultiplier T hT H (initialPrimitiveTimeLp T hT u),
      initialPrimitiveTimeLp T hT v⟫_ℝ =
    ⟪initialPrimitiveTimeLp T hT u, timeMultiplier T hT H (initialPrimitiveTimeLp T hT v)⟫_ℝ at hs
  exact hs.trans (real_inner_comm _ _)

omit [CompleteSpace E] in
theorem initialPrimitive_transverse (u : transverseDerivatives T hT m)
    (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT (u : TimeLp T E) t =
      terminalPrimitive T hT (u : TimeLp T E) t := by
  rw [initialPrimitive_eq_terminal_sub, u.property.1, sub_zero]

omit [CompleteSpace E] in
theorem initialPrimitiveTimeLp_transverse (u : transverseDerivatives T hT m) :
    initialPrimitiveTimeLp T hT (u : TimeLp T E) = transversePrimitive T hT m u := by
  change pathLpOperator T hT (initialPrimitive T hT (u : TimeLp T E)) =
    pathLpOperator T hT (terminalPrimitive T hT (u : TimeLp T E))
  congr 1
  ext t
  exact initialPrimitive_transverse T hT m u t

variable (K : ℝ) (hK : 0 ≤ K)
  (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

/-- Solve the zero-endpoint variation problem for an explicit terminal trial lift. -/
def endpointDerivative (L : U →L[ℝ] TimeLp T E) : U →L[ℝ] TimeLp T E :=
  endpointExtension (transverseDerivatives T hT m) (energyOperator T hT H)
    (1 / 2) (by norm_num) (energyOperator_coercive T hT H K hK hH hsmall) L

/-- The constructed physical stationary path. -/
def endpointDisplacement (L : U →L[ℝ] TimeLp T E) : U →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (initialPrimitive T hT).comp (endpointDerivative T hT m H K hK hH hsmall L)

/-- The genuine endpoint quadratic form represented by a bounded operator. -/
def dirichletToNeumann (L : U →L[ℝ] TimeLp T E) : U →L[ℝ] U :=
  endpointOperator (transverseDerivatives T hT m) (energyOperator T hT H)
    (1 / 2) (by norm_num) (energyOperator_coercive T hT H K hK hH hsmall) L

omit [CompleteSpace U] in
theorem endpointDisplacement_initial (L : U →L[ℝ] TimeLp T E) (Y : U) :
    endpointDisplacement T hT m H K hK hH hsmall L Y ⟨0, le_rfl, hT⟩ = 0 :=
  initialPrimitive_initial T hT _

omit [CompleteSpace U] in
theorem endpointDerivative_sub_mem (L : U →L[ℝ] TimeLp T E) (Y : U) :
    endpointDerivative T hT m H K hK hH hsmall L Y - L Y ∈ transverseDerivatives T hT m :=
  stationaryPart_sub_mem _ _ _ _ _ (L Y)

omit [CompleteSpace U] in
/-- The stationary correction preserves the actual terminal trace. -/
theorem endpointDisplacement_terminal (L : U →L[ℝ] TimeLp T E) (Y : U) :
    endpointDisplacement T hT m H K hK hH hsmall L Y ⟨T, hT, le_rfl⟩ =
      initialPrimitive T hT (L Y) ⟨T, hT, le_rfl⟩ := by
  let v : transverseDerivatives T hT m :=
    ⟨endpointDerivative T hT m H K hK hH hsmall L Y - L Y,
      endpointDerivative_sub_mem T hT m H K hK hH hsmall L Y⟩
  have hv := initialPrimitive_transverse T hT m v ⟨T, hT, le_rfl⟩
  rw [terminalPrimitive_terminal] at hv
  change initialPrimitive T hT
    (endpointDerivative T hT m H K hK hH hsmall L Y - L Y) ⟨T, hT, le_rfl⟩ = 0 at hv
  rw [map_sub, ContinuousMap.sub_apply] at hv
  exact sub_eq_zero.mp hv

omit [CompleteSpace U] in
/-- A genuinely tangent trial produces a genuinely tangent stationary path. -/
theorem endpointDisplacement_tangent (L : U →L[ℝ] TimeLp T E)
    (hL : ∀ Y t, ⟪m t, initialPrimitive T hT (L Y) t⟫_ℝ = 0) (Y : U)
    (t : Icc (0 : ℝ) T) :
    ⟪m t, endpointDisplacement T hT m H K hK hH hsmall L Y t⟫_ℝ = 0 := by
  let v : transverseDerivatives T hT m :=
    ⟨endpointDerivative T hT m H K hK hH hsmall L Y - L Y,
      endpointDerivative_sub_mem T hT m H K hK hH hsmall L Y⟩
  have hv : ⟪m t, initialPrimitive T hT (v : TimeLp T E) t⟫_ℝ = 0 := by
    rw [initialPrimitive_transverse]
    exact v.property.2 t
  change ⟪m t, initialPrimitive T hT
    (endpointDerivative T hT m H K hK hH hsmall L Y - L Y) t⟫_ℝ = 0 at hv
  rw [map_sub, ContinuousMap.sub_apply, inner_sub_right, hL, sub_zero] at hv
  exact hv

omit [CompleteSpace U] in
/-- Every zero-endpoint transverse test satisfies the literal stationary weak equation. -/
theorem endpointDerivative_weak (L : U →L[ℝ] TimeLp T E) (Y : U)
    (v : transverseDerivatives T hT m) :
    ⟪endpointDerivative T hT m H K hK hH hsmall L Y, (v : TimeLp T E)⟫_ℝ -
      ⟪timeMultiplier T hT H
        (initialPrimitiveTimeLp T hT (endpointDerivative T hT m H K hK hH hsmall L Y)),
          transversePrimitive T hT m v⟫_ℝ = 0 := by
  have hh := stationaryPart_orthogonal (transverseDerivatives T hT m)
    (energyOperator T hT H) (1 / 2) (by norm_num)
    (energyOperator_coercive T hT H K hK hH hsmall) (L Y) v
  rw [energyOperator_inner, initialPrimitiveTimeLp_transverse] at hh
  exact hh

/-- The endpoint pairing is the actual kinetic-minus-potential energy pairing. -/
theorem dirichletToNeumann_inner (L : U →L[ℝ] TimeLp T E) (Y Z : U) :
    ⟪dirichletToNeumann T hT m H K hK hH hsmall L Y, Z⟫_ℝ =
      ⟪endpointDerivative T hT m H K hK hH hsmall L Y,
        endpointDerivative T hT m H K hK hH hsmall L Z⟫_ℝ -
      ⟪timeMultiplier T hT H
        (initialPrimitiveTimeLp T hT (endpointDerivative T hT m H K hK hH hsmall L Y)),
        initialPrimitiveTimeLp T hT (endpointDerivative T hT m H K hK hH hsmall L Z)⟫_ℝ := by
  rw [dirichletToNeumann, endpointOperator_inner, energyOperator_inner]
  rfl

/-- The source endpoint operator is symmetric positive semidefinite. -/
theorem dirichletToNeumann_positive (hHs : ∀ t, (H t).IsSymmetric)
    (L : U →L[ℝ] TimeLp T E) :
    (dirichletToNeumann T hT m H K hK hH hsmall L).IsPositive :=
  endpointOperator_positive _ _ _ _ _ (energyOperator_symmetric T hT H hHs) L

/-- The endpoint norm costs only trial energy, with no inverse or frame norm factor. -/
theorem dirichletToNeumann_norm_le (hHs : ∀ t, (H t).IsSymmetric)
    (L : U →L[ℝ] TimeLp T E) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ Y, ‖L Y‖ ^ 2 -
      ⟪timeMultiplier T hT H (initialPrimitiveTimeLp T hT (L Y)),
        initialPrimitiveTimeLp T hT (L Y)⟫_ℝ ≤ C * ‖Y‖ ^ 2) :
    ‖dirichletToNeumann T hT m H K hK hH hsmall L‖ ≤ C := by
  apply endpointOperator_norm_le _ _ _ _ _ (energyOperator_symmetric T hT H hHs) L C hC
  intro Y
  rw [energyOperator_inner, real_inner_self_eq_norm_sq]
  exact hL Y

end EulerTransverseEndpointEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Uniqueness and trial independence for the actual nonzero-terminal transverse
inverse.  Equal terminal traces and actual tangency place differences in the
existing zero-endpoint Hilbert space; the proved energy coercivity then
identifies all constructions of the same weak solution.
-/

noncomputable section


namespace EulerTransverseEndpointUniqueness

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTransverseVariationalInverse
  EulerTransverseEndpointEnergy EulerDirichletEndpointReduction

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (T : ℝ) (hT : 0 ≤ T) (m : Icc (0 : ℝ) T → E)

/-- This is membership in the actual zero-endpoint space, obtained from paths
and traces rather than supplied as a compatibility assumption. -/
theorem sub_mem_transverse_of_terminal (u v : TimeLp T E)
    (hu : ∀ t : Icc (0 : ℝ) T, ⟪m t, initialRealPrimitive T u t⟫_ℝ = 0)
    (hv : ∀ t : Icc (0 : ℝ) T, ⟪m t, initialRealPrimitive T v t⟫_ℝ = 0)
    (hterminal : initialRealPrimitive T u T = initialRealPrimitive T v T) :
    u - v ∈ transverseDerivatives T hT m := by
  apply derivative_mem_of_ac T hT m (u - v)
    (fun t => initialRealPrimitive T u t - initialRealPrimitive T v t)
    ((initialRealPrimitive_absolutelyContinuous T u).sub
      (initialRealPrimitive_absolutelyContinuous T v))
  · filter_upwards [initialRealPrimitive_hasDerivAt_ae T u,
      initialRealPrimitive_hasDerivAt_ae T v, Lp.coeFn_sub u v] with t hud hvd hsub
    rw [hsub]
    exact hud.sub hvd
  · simp only [initialRealPrimitive_initial, sub_self]
  · exact sub_eq_zero.mpr hterminal
  · intro t
    rw [inner_sub_right, hu t, hv t, sub_zero]

variable (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (K : ℝ) (hK : 0 ≤ K)
  (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

/-- Any actual weak endpoint solution equals the constructed inverse output. -/
theorem endpointDerivative_unique (L : V →L[ℝ] TimeLp T E) (Y : V)
    (hL : ∀ t : Icc (0 : ℝ) T, ⟪m t, initialRealPrimitive T (L Y) t⟫_ℝ = 0)
    (u : TimeLp T E)
    (hu : ∀ t : Icc (0 : ℝ) T, ⟪m t, initialRealPrimitive T u t⟫_ℝ = 0)
    (hterminal : initialRealPrimitive T u T = initialRealPrimitive T (L Y) T)
    (hweak : ∀ v : transverseDerivatives T hT m,
      ⟪u, (v : TimeLp T E)⟫_ℝ -
        ⟪timeMultiplier T hT H (initialPrimitiveTimeLp T hT u),
          transversePrimitive T hT m v⟫_ℝ = 0) :
    u = endpointDerivative T hT m H K hK hH hsmall L Y := by
  let w := endpointDerivative T hT m H K hK hH hsmall L Y
  have huw : u - w ∈ transverseDerivatives T hT m := by
    have h₁ := sub_mem_transverse_of_terminal T hT m u (L Y) hu hL hterminal
    have h₂ := endpointDerivative_sub_mem T hT m H K hK hH hsmall L Y
    have hh := (transverseDerivatives T hT m).sub_mem h₁ h₂
    have he : (u - L Y) - (w - L Y) = u - w := by abel
    exact he ▸ hh
  let d : transverseDerivatives T hT m := ⟨u - w, huw⟩
  have hdu : ⟪energyOperator T hT H u, (d : TimeLp T E)⟫_ℝ = 0 := by
    rw [energyOperator_inner, initialPrimitiveTimeLp_transverse T hT m d]
    exact hweak d
  have hdw : ⟪energyOperator T hT H w, (d : TimeLp T E)⟫_ℝ = 0 := by
    rw [energyOperator_inner, initialPrimitiveTimeLp_transverse T hT m d]
    exact endpointDerivative_weak T hT m H K hK hH hsmall L Y d
  have hz : ⟪energyOperator T hT H (u - w), u - w⟫_ℝ = 0 := by
    change ⟪energyOperator T hT H (u - w), (d : TimeLp T E)⟫_ℝ = 0
    rw [map_sub, inner_sub_left, hdu, hdw, sub_zero]
  have hc := energyOperator_coercive T hT H K hK hH hsmall (u - w)
  rw [hz] at hc
  have hn : ‖u - w‖ = 0 := by nlinarith only [hc, norm_nonneg (u - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The stationary output depends only on the terminal trace, not on the trial lift. -/
theorem endpointDerivative_eq_of_trial_terminal
    (L₁ L₂ : V →L[ℝ] TimeLp T E)
    (hL₁ : ∀ Y t, ⟪m t, initialRealPrimitive T (L₁ Y) t⟫_ℝ = 0)
    (hL₂ : ∀ Y t, ⟪m t, initialRealPrimitive T (L₂ Y) t⟫_ℝ = 0)
    (hterminal : ∀ Y, initialRealPrimitive T (L₁ Y) T = initialRealPrimitive T (L₂ Y) T) :
    endpointDerivative T hT m H K hK hH hsmall L₁ =
      endpointDerivative T hT m H K hK hH hsmall L₂ := by
  apply ContinuousLinearMap.ext
  intro Y
  exact stationaryPart_eq_of_sub_mem (transverseDerivatives T hT m) (energyOperator T hT H)
    (1 / 2) (by norm_num) (energyOperator_coercive T hT H K hK hH hsmall) (L₁ Y) (L₂ Y)
    (sub_mem_transverse_of_terminal T hT m (L₁ Y) (L₂ Y) (hL₁ Y) (hL₂ Y) (hterminal Y))

variable [CompleteSpace V]

theorem dirichletToNeumann_eq_of_trial_terminal
    (L₁ L₂ : V →L[ℝ] TimeLp T E)
    (hL₁ : ∀ Y t, ⟪m t, initialRealPrimitive T (L₁ Y) t⟫_ℝ = 0)
    (hL₂ : ∀ Y t, ⟪m t, initialRealPrimitive T (L₂ Y) t⟫_ℝ = 0)
    (hterminal : ∀ Y, initialRealPrimitive T (L₁ Y) T = initialRealPrimitive T (L₂ Y) T) :
    dirichletToNeumann T hT m H K hK hH hsmall L₁ =
      dirichletToNeumann T hT m H K hK hH hsmall L₂ := by
  have he := endpointDerivative_eq_of_trial_terminal T hT m H K hK hH hsmall
    L₁ L₂ hL₁ hL₂ hterminal
  apply ContinuousLinearMap.ext
  intro Y
  apply ext_inner_right ℝ
  intro Z
  rw [dirichletToNeumann_inner, dirichletToNeumann_inner, he]

end EulerTransverseEndpointUniqueness
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The nonzero-terminal variational inverse on the same fixed coordinate Hilbert
space used by the packet inverse.  The zero-trace correction is an actual
coercive solve.  Full-range frame transport proves exact equality with the
physical endpoint solution, rather than introducing a second unrelated solve.
-/

noncomputable section


namespace EulerTransverseFixedEndpoint

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerCoerciveProjection
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeH1FrameTransport
  EulerTransverseVariationalInverse EulerTransverseFixedSpaceInverse
  EulerTransverseEndpointEnergy

variable {U E V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

include hd in
theorem fixedFrameDerivative_trace_zero (v : zeroTraceDerivatives (U := U) T hT) :
    initialTrace T hT (fixedFrameDerivative T hT Q Q₁ v) = 0 := by
  have hv : initialTrace T hT (v : TimeLp T U) = 0 := v.property
  change initialTrace T hT (productDerivative T hT Q Q₁ (v : TimeLp T U)) = 0
  rw [initialTrace_productDerivative T hT Q Q₁ hd, hv, map_zero]

include hd in
/-- The fixed coordinate form is exactly the restriction of the physical initial-zero form. -/
theorem fixedFrame_energy (u v : zeroTraceDerivatives (U := U) T hT) :
    ⟪energyOperator T hT H (fixedFrameDerivative T hT Q Q₁ u),
      fixedFrameDerivative T hT Q Q₁ v⟫_ℝ =
        ⟪fixedFrameOperator T hT Q Q₁ H u, v⟫_ℝ := by
  rw [energyOperator_inner, fixedFrameOperator_inner,
    initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT _
      (fixedFrameDerivative_trace_zero T hT Q Q₁ hd u),
    initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT _
      (fixedFrameDerivative_trace_zero T hT Q Q₁ hd v)]
  rfl

def fixedEndpointCorrection (L : V →L[ℝ] TimeLp T E) :
    V →L[ℝ] zeroTraceDerivatives (U := U) T hT :=
  (coerciveInverse (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
    (fixedCoercivity_pos T hT Q Q₁ c hc)
    (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)).comp
      ((fixedFrameDerivative T hT Q Q₁).adjoint.comp ((energyOperator T hT H).comp L))

def fixedEndpointDerivative (L : V →L[ℝ] TimeLp T E) : V →L[ℝ] TimeLp T E :=
  L - (fixedFrameDerivative T hT Q Q₁).comp
    (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L)

theorem fixedEndpointCorrection_equation (L : V →L[ℝ] TimeLp T E) (Y : V)
    (v : zeroTraceDerivatives (U := U) T hT) :
    ⟪energyOperator T hT H (fixedFrameDerivative T hT Q Q₁
        (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y)),
      fixedFrameDerivative T hT Q Q₁ v⟫_ℝ =
        ⟪energyOperator T hT H (L Y), fixedFrameDerivative T hT Q Q₁ v⟫_ℝ := by
  rw [fixedFrame_energy T hT Q Q₁ H hd]
  change ⟪fixedFrameOperator T hT Q Q₁ H
    (coerciveInverse (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
      (fixedCoercivity_pos T hT Q Q₁ c hc)
      (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)
      ((fixedFrameDerivative T hT Q Q₁).adjoint (energyOperator T hT H (L Y)))), v⟫_ℝ = _
  rw [operator_inverse_apply, adjoint_inner_left]

theorem fixedEndpointDerivative_orthogonal (L : V →L[ℝ] TimeLp T E) (Y : V)
    (v : zeroTraceDerivatives (U := U) T hT) :
    ⟪energyOperator T hT H (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y),
      fixedFrameDerivative T hT Q Q₁ v⟫_ℝ = 0 := by
  change ⟪energyOperator T hT H (L Y - fixedFrameDerivative T hT Q Q₁
    (fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y)), _⟫_ℝ = 0
  rw [map_sub, inner_sub_left, fixedEndpointCorrection_equation, sub_self]

variable (m : Icc (0 : ℝ) T → E) (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
  (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)

include hm in
theorem fixedEndpointDerivative_sub_mem (L : V →L[ℝ] TimeLp T E) (Y : V) :
    fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y - L Y ∈
      transverseDerivatives T hT m := by
  let r := fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y
  have hr : fixedFrameDerivative T hT Q Q₁ r ∈ transverseDerivatives T hT m :=
    (transverseForward T hT Q Q₁ hd m hm r).property
  have he : fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y - L Y =
      -(fixedFrameDerivative T hT Q Q₁ r) := by
    change (L Y - fixedFrameDerivative T hT Q Q₁ r) - L Y = _
    abel
  rw [he]
  exact (transverseDerivatives T hT m).neg_mem hr

include hm hRange in
theorem fixedEndpointDerivative_physical_orthogonal (L : V →L[ℝ] TimeLp T E) (Y : V)
    (v : transverseDerivatives T hT m) :
    ⟪energyOperator T hT H (fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y),
      (v : TimeLp T E)⟫_ℝ = 0 := by
  have hv := congrArg (fun z : transverseDerivatives T hT m => (z : TimeLp T E))
    (transverseForward_backward T hT Q Q₁ c hc hQ hd m hm hRange v)
  change fixedFrameDerivative T hT Q Q₁ (transverseBackward T hT Q Q₁ c hc hQ hd m v) =
    (v : TimeLp T E) at hv
  rw [← hv]
  exact fixedEndpointDerivative_orthogonal T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y _

include hm hRange in
/-- The fixed-space solve is the same nonzero-terminal inverse used by activation. -/
theorem fixedEndpointDerivative_eq_endpoint (L : V →L[ℝ] TimeLp T E) :
    fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L =
      endpointDerivative T hT m H K hK hH hsmall L := by
  apply ContinuousLinearMap.ext
  intro Y
  let u := fixedEndpointDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall L Y
  let w := endpointDerivative T hT m H K hK hH hsmall L Y
  have hdiff : u - w ∈ transverseDerivatives T hT m := by
    have h₁ := fixedEndpointDerivative_sub_mem T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm L Y
    have h₂ := endpointDerivative_sub_mem T hT m H K hK hH hsmall L Y
    have hh := (transverseDerivatives T hT m).sub_mem h₁ h₂
    have he : (u - L Y) - (w - L Y) = u - w := by abel
    exact he ▸ hh
  let d : transverseDerivatives T hT m := ⟨u - w, hdiff⟩
  have hu : ⟪energyOperator T hT H u, (d : TimeLp T E)⟫_ℝ = 0 :=
    fixedEndpointDerivative_physical_orthogonal T hT Q Q₁ H c hc hQ hd K hK hH hsmall m hm hRange L Y d
  have hw : ⟪energyOperator T hT H w, (d : TimeLp T E)⟫_ℝ = 0 := by
    rw [energyOperator_inner, initialPrimitiveTimeLp_transverse T hT m d]
    exact endpointDerivative_weak T hT m H K hK hH hsmall L Y d
  have hz : ⟪energyOperator T hT H (u - w), u - w⟫_ℝ = 0 := by
    change ⟪energyOperator T hT H (u - w), (d : TimeLp T E)⟫_ℝ = 0
    rw [map_sub, inner_sub_left, hu, hw, sub_zero]
  have hc' := energyOperator_coercive T hT H K hK hH hsmall (u - w)
  rw [hz] at hc'
  have hn : ‖u - w‖ = 0 := by nlinarith only [hc', norm_nonneg (u - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end EulerTransverseFixedEndpoint
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Actual parameter regularity of the nonzero-terminal transverse inverse.
The initial-zero energy and fixed-coordinate correction depend smoothly on
the coefficient paths.  An explicit affine coordinate trial implements the
same terminal coordinate at neighboring labels.
-/

noncomputable section


namespace EulerTransverseEndpointParameter

open Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeH1FrameTransport
  EulerTimeLpCoefficientMap EulerTransverseVariationalInverse EulerTransverseGramInverse
  EulerTransverseFixedSpaceInverse EulerTransverseParameterRegularity
  EulerTransverseEndpointEnergy EulerTransverseFixedEndpoint
  EulerCoerciveProjection EulerHilbertCoerciveParameter
open scoped ContDiff

variable {P U E V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : P → C(Icc (0 : ℝ) T, E →L[ℝ] E))
  {n : ℕ∞ω}

theorem contDiff_initialEnergy (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (fun x => energyOperator T hT (H x)) :=
  contDiff_const.sub
    (contDiff_const.clm_comp ((contDiff_timeMultiplier T hT H hH).clm_comp contDiff_const))

omit [CompleteSpace U] [CompleteSpace E] in
theorem contDiff_initialProductDerivative (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) :
    ContDiff ℝ n (fun x => initialProductDerivative T hT (Q x) (Q₁ x)) :=
  ((contDiff_timeMultiplier T hT Q₁ hQ₁).clm_comp contDiff_const).add
    (contDiff_timeMultiplier T hT Q hQ)

variable (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c * ‖v‖ ^ 2 ≤ ‖Q x t v‖ ^ 2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hPotential : ∀ x t v, ⟪H x t v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

theorem contDiff_fixedEndpointCorrection
    (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) (hH : ContDiff ℝ n H)
    (L : P → V →L[ℝ] TimeLp T E) (hL : ContDiff ℝ n L) :
    ContDiff ℝ n (fun x => fixedEndpointCorrection T hT (Q x) (Q₁ x) (H x)
      c hc (hLower x) (hd x) K hK (hPotential x) hsmall (L x)) := by
  have hA := contDiff_fixedFrameOperator T hT Q Q₁ H hQ hQ₁ hH
  have hi := contDiff_coerciveInverse_variable
    (fun x => fixedFrameOperator T hT (Q x) (Q₁ x) (H x))
    (fun x => fixedCoercivity T (Q x) (Q₁ x) c)
    (fun x => fixedCoercivity_pos T hT (Q x) (Q₁ x) c hc)
    (fun x => fixedFrameOperator_coercive T hT (Q x) (Q₁ x) (H x)
      c hc (hLower x) (hd x) K hK (hPotential x) hsmall) hA
  have hD := contDiff_fixedFrameDerivative T hT Q Q₁ hQ hQ₁
  have hE := contDiff_initialEnergy T hT H hH
  exact hi.clm_comp ((contDiff_adjoint hD).clm_comp (hE.clm_comp hL))

theorem contDiff_fixedEndpointDerivative
    (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) (hH : ContDiff ℝ n H)
    (L : P → V →L[ℝ] TimeLp T E) (hL : ContDiff ℝ n L) :
    ContDiff ℝ n (fun x => fixedEndpointDerivative T hT (Q x) (Q₁ x) (H x)
      c hc (hLower x) (hd x) K hK (hPotential x) hsmall (L x)) :=
  hL.sub ((contDiff_fixedFrameDerivative T hT Q Q₁ hQ hQ₁).clm_comp
    (contDiff_fixedEndpointCorrection T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
      hQ hQ₁ hH L hL))

include c hc hLower hd in
/-- The physical endpoint solution inherits the proved parameter regularity. -/
theorem contDiff_endpointDerivative
    (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) (hH : ContDiff ℝ n H)
    (L : P → V →L[ℝ] TimeLp T E) (hL : ContDiff ℝ n L)
    (m : P → Icc (0 : ℝ) T → E) (hm : ∀ x t v, ⟪m x t, Q x t v⟫_ℝ = 0)
    (hRange : ∀ x t η, ⟪m x t, η⟫_ℝ = 0 → ∃ v : U, Q x t v = η) :
    ContDiff ℝ n (fun x => endpointDerivative T hT (m x) (H x)
      K hK (hPotential x) hsmall (L x)) := by
  have he : (fun x => endpointDerivative T hT (m x) (H x)
      K hK (hPotential x) hsmall (L x)) =
      (fun x => fixedEndpointDerivative T hT (Q x) (Q₁ x) (H x)
        c hc (hLower x) (hd x) K hK (hPotential x) hsmall (L x)) := by
    funext x
    exact (fixedEndpointDerivative_eq_endpoint T hT (Q x) (Q₁ x) (H x)
      c hc (hLower x) (hd x) K hK (hPotential x) hsmall (m x) (hm x) (hRange x) (L x)).symm
  rw [he]
  exact contDiff_fixedEndpointDerivative T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
    hQ hQ₁ hH L hL

section AffineTrial

variable (A A₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))

/-- The exact derivative of `(t/T) Q(t) ξT`. -/
def affineTrial : U →L[ℝ] TimeLp T E :=
  (initialProductDerivative T hT A A₁).comp
    ((constantFieldOperator T hT).comp (T⁻¹ • ContinuousLinearMap.id ℝ U))

theorem affineTrial_primitive
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A₁ t) (Icc (0 : ℝ) T) t)
    (ξT : U) (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT (affineTrial T hT A A₁ ξT) t =
      A t (((t : ℝ) / T) • ξT) := by
  change initialPrimitive T hT
    (initialProductDerivative T hT A A₁ (constantFieldOperator T hT (T⁻¹ • ξT))) t = _
  rw [initialPrimitive_initialProductDerivative T hT A A₁ hA,
    initialPrimitive_constantFieldOperator, smul_smul, div_eq_mul_inv]

theorem affineTrial_terminal (hTpos : 0 < T)
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A₁ t) (Icc (0 : ℝ) T) t)
    (ξT : U) :
    initialPrimitive T hT (affineTrial T hT A A₁ ξT) ⟨T, hT, le_rfl⟩ =
      A ⟨T, hT, le_rfl⟩ ξT := by
  rw [affineTrial_primitive T hT A A₁ hA, div_self hTpos.ne', one_smul]

theorem affineTrial_tangent
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A₁ t) (Icc (0 : ℝ) T) t)
    (m : Icc (0 : ℝ) T → E) (hm : ∀ t v, ⟪m t, A t v⟫_ℝ = 0)
    (ξT : U) (t : Icc (0 : ℝ) T) :
    ⟪m t, initialPrimitive T hT (affineTrial T hT A A₁ ξT) t⟫_ℝ = 0 := by
  rw [affineTrial_primitive T hT A A₁ hA]
  exact hm t _

end AffineTrial

omit [CompleteSpace U] [CompleteSpace E] in
theorem contDiff_affineTrial (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) :
    ContDiff ℝ n (fun x => affineTrial T hT (Q x) (Q₁ x)) :=
  (contDiff_initialProductDerivative T hT Q Q₁ hQ hQ₁).clm_comp contDiff_const

include c hc hLower hd in
/-- Neighboring labels use precisely the same terminal coordinate, and the
resulting physical derivatives have the coefficient parameter regularity. -/
theorem contDiff_affineEndpoint
    (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) (hH : ContDiff ℝ n H)
    (m : P → Icc (0 : ℝ) T → E) (hm : ∀ x t v, ⟪m x t, Q x t v⟫_ℝ = 0)
    (hRange : ∀ x t η, ⟪m x t, η⟫_ℝ = 0 → ∃ v : U, Q x t v = η) (ξT : U) :
    ContDiff ℝ n (fun x => endpointDerivative T hT (m x) (H x)
      K hK (hPotential x) hsmall (affineTrial T hT (Q x) (Q₁ x)) ξT) :=
  (contDiff_endpointDerivative T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
    hQ hQ₁ hH (fun x => affineTrial T hT (Q x) (Q₁ x))
    (contDiff_affineTrial T hT Q Q₁ hQ hQ₁) m hm hRange).clm_apply contDiff_const

end EulerTransverseEndpointParameter
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Coefficient-only estimates for the nonzero-terminal transverse construction.
Both primitives, the actual affine trial, and the fixed-coordinate form are
estimated in their genuine Bochner and operator norms.
-/

noncomputable section


namespace EulerTransverseEndpointBounds

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeH1FrameTransport
  EulerTimeLpCoefficientMap EulerTimeLpCoefficientGevrey
  EulerTransverseVariationalInverse EulerTransverseFixedSpaceInverse
  EulerTransverseEndpointEnergy EulerTransverseFixedEndpoint
  EulerTransverseEndpointParameter EulerCoerciveProjection EulerCoerciveEndpointBounds

variable {U E V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (T : ℝ) (hT : 0 ≤ T)

omit [CompleteSpace E] in
theorem initialPrimitive_norm_le_time : ‖initialPrimitiveTimeLp (E := E) T hT‖ ≤ T := by
  apply opNorm_le_bound _ hT
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT (norm_nonneg _))).1
  rw [mul_pow]
  exact (initialPrimitiveTimeLp_norm_sq_le T hT u).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg T]) (sq_nonneg ‖u‖))

omit [CompleteSpace U] in
theorem constantFieldOperator_norm_le : ‖constantFieldOperator (E := U) T hT‖ ≤ 1 + T := by
  apply opNorm_le_bound _ (by linarith)
  intro u
  have he : ‖constantFieldOperator T hT u‖ ^ 2 = T * ‖u‖ ^ 2 := by
    change ‖pathLp T hT (ContinuousMap.const _ u)‖ ^ 2 = _
    rw [pathLp_norm_sq]
    simp only [extendPath, ContinuousMap.const_apply, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).1
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg T, hT]) (sq_nonneg ‖u‖)

omit [CompleteSpace U] [CompleteSpace E] in
theorem multiplier_sub_norm_le (A B : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖timeMultiplier T hT A - timeMultiplier T hT B‖ ≤ ‖A-B‖ := by
  change ‖coefficientMap T hT A - coefficientMap T hT B‖ ≤ _
  rw [← map_sub]
  exact timeMultiplier_norm T hT (A-B)

omit [CompleteSpace U] [CompleteSpace E] in
theorem product_norm_le (J : TimeLp T U →L[ℝ] TimeLp T U) (hJ : ‖J‖ ≤ T)
    (A A₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖(timeMultiplier T hT A₁).comp J + timeMultiplier T hT A‖ ≤ T * ‖A₁‖ + ‖A‖ := by
  apply ((norm_add_le _ _).trans (add_le_add ((opNorm_comp_le _ _).trans
    (mul_le_mul (timeMultiplier_norm T hT A₁) hJ (by positivity) (by positivity)))
      (timeMultiplier_norm T hT A))).trans_eq
  ring

omit [CompleteSpace U] [CompleteSpace E] in
theorem product_sub_norm_le (J : TimeLp T U →L[ℝ] TimeLp T U) (hJ : ‖J‖ ≤ T)
    (A A₁ B B₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖((timeMultiplier T hT A₁).comp J + timeMultiplier T hT A) -
      ((timeMultiplier T hT B₁).comp J + timeMultiplier T hT B)‖ ≤
        T * ‖A₁-B₁‖ + ‖A-B‖ := by
  have he : ((timeMultiplier T hT A₁).comp J + timeMultiplier T hT A) -
      ((timeMultiplier T hT B₁).comp J + timeMultiplier T hT B) =
      ((timeMultiplier T hT A₁ - timeMultiplier T hT B₁).comp J) +
        (timeMultiplier T hT A - timeMultiplier T hT B) := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [comp_apply, add_apply, sub_apply]
    abel
  rw [he]
  apply ((norm_add_le _ _).trans (add_le_add ((opNorm_comp_le _ _).trans
    (mul_le_mul (multiplier_sub_norm_le T hT A₁ B₁) hJ (by positivity) (by positivity)))
      (multiplier_sub_norm_le T hT A B))).trans_eq
  ring

omit [CompleteSpace U] [CompleteSpace E] in
theorem fixedFrameDerivative_norm_le (A A₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖fixedFrameDerivative T hT A A₁‖ ≤ T * ‖A₁‖ + ‖A‖ := by
  apply (opNorm_comp_le _ _).trans
  have h := mul_le_mul
    (product_norm_le T hT (primitiveTimeLp T hT) (primitive_norm_le_time T hT) A A₁)
    (zeroTraceDerivatives (U := U) T hT).norm_subtypeL_le
    (by positivity) (by positivity)
  simpa only [mul_one, productDerivative] using h

omit [CompleteSpace U] [CompleteSpace E] in
theorem fixedFrameDerivative_sub_norm_le (A A₁ B B₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖fixedFrameDerivative T hT A A₁ - fixedFrameDerivative T hT B B₁‖ ≤
      T * ‖A₁-B₁‖ + ‖A-B‖ := by
  change ‖(productDerivative T hT A A₁).comp _ - (productDerivative T hT B B₁).comp _‖ ≤ _
  rw [← sub_comp]
  apply (opNorm_comp_le _ _).trans
  have h := mul_le_mul
    (product_sub_norm_le T hT (primitiveTimeLp T hT) (primitive_norm_le_time T hT) A A₁ B B₁)
    (zeroTraceDerivatives (U := U) T hT).norm_subtypeL_le
    (by positivity) (by positivity)
  simpa only [mul_one, productDerivative] using h

theorem potential_norm_le (J : TimeLp T E →L[ℝ] TimeLp T E) (hJ : ‖J‖ ≤ T)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    ‖J.adjoint.comp ((timeMultiplier T hT H).comp J)‖ ≤ T ^ 2 * ‖H‖ := by
  have hi := (opNorm_comp_le (timeMultiplier T hT H) J).trans
    (mul_le_mul (timeMultiplier_norm T hT H) hJ (by positivity) (by positivity))
  apply ((opNorm_comp_le _ _).trans (mul_le_mul
    (by simpa only [LinearIsometryEquiv.norm_map] using hJ) hi (norm_nonneg _) hT)).trans_eq
  ring

theorem dirichlet_norm_le (J : TimeLp T E →L[ℝ] TimeLp T E) (hJ : ‖J‖ ≤ T)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    ‖dirichletOperator J (timeMultiplier T hT H)‖ ≤ 1 + T ^ 2 * ‖H‖ :=
  (norm_sub_le _ _).trans (add_le_add norm_id_le (potential_norm_le T hT J hJ H))

theorem dirichlet_sub_norm_le (J : TimeLp T E →L[ℝ] TimeLp T E) (hJ : ‖J‖ ≤ T)
    (H H' : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    ‖dirichletOperator J (timeMultiplier T hT H) -
      dirichletOperator J (timeMultiplier T hT H')‖ ≤ T ^ 2 * ‖H-H'‖ := by
  have he : dirichletOperator J (timeMultiplier T hT H) -
      dirichletOperator J (timeMultiplier T hT H') =
      -(J.adjoint.comp ((timeMultiplier T hT (H-H')).comp J)) := by
    change (ContinuousLinearMap.id ℝ _ - J.adjoint.comp ((coefficientMap T hT H).comp J)) -
      (ContinuousLinearMap.id ℝ _ - J.adjoint.comp ((coefficientMap T hT H').comp J)) = _
    change _ = -(J.adjoint.comp ((coefficientMap T hT (H-H')).comp J))
    rw [map_sub, sub_comp, comp_sub]
    abel
  rw [he, norm_neg]
  exact potential_norm_le T hT J hJ (H-H')

theorem energyOperator_norm_le (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    ‖energyOperator T hT H‖ ≤ 1 + T ^ 2 * ‖H‖ :=
  dirichlet_norm_le T hT _ (initialPrimitive_norm_le_time T hT) H

theorem energyOperator_sub_norm_le (H H' : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    ‖energyOperator T hT H - energyOperator T hT H'‖ ≤ T ^ 2 * ‖H-H'‖ :=
  dirichlet_sub_norm_le T hT _ (initialPrimitive_norm_le_time T hT) H H'

/-- The affine coordinate trial costs a fixed polynomial in time and its reciprocal. -/
def affineCost (T : ℝ) : ℝ := (1+T) * |T⁻¹|

omit [CompleteSpace U] [CompleteSpace E] in
theorem affineTrial_norm_le (A A₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖affineTrial T hT A A₁‖ ≤ affineCost T * (T * ‖A₁‖ + ‖A‖) := by
  have hconst : ‖(constantFieldOperator T hT).comp (T⁻¹ • ContinuousLinearMap.id ℝ U)‖ ≤
      affineCost T := by
    have hscale : ‖T⁻¹ • ContinuousLinearMap.id ℝ U‖ ≤ |T⁻¹| := by
      rw [norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_id_le (𝕜 := ℝ) (E := U)) (abs_nonneg T⁻¹)
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul (constantFieldOperator_norm_le T hT) hscale (norm_nonneg _) (by linarith))
  apply ((opNorm_comp_le _ _).trans (mul_le_mul
    (product_norm_le T hT _ (initialPrimitive_norm_le_time T hT) A A₁)
    hconst (norm_nonneg _) (by positivity))).trans_eq
  ring

omit [CompleteSpace U] [CompleteSpace E] in
theorem affineTrial_sub_norm_le (A A₁ B B₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    ‖affineTrial T hT A A₁ - affineTrial T hT B B₁‖ ≤
      affineCost T * (T * ‖A₁-B₁‖ + ‖A-B‖) := by
  have hconst : ‖(constantFieldOperator T hT).comp (T⁻¹ • ContinuousLinearMap.id ℝ U)‖ ≤
      affineCost T := by
    have hscale : ‖T⁻¹ • ContinuousLinearMap.id ℝ U‖ ≤ |T⁻¹| := by
      rw [norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_id_le (𝕜 := ℝ) (E := U)) (abs_nonneg T⁻¹)
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul (constantFieldOperator_norm_le T hT) hscale (norm_nonneg _) (by linarith))
  unfold affineTrial
  rw [← sub_comp]
  apply ((opNorm_comp_le _ _).trans (mul_le_mul
    (product_sub_norm_le T hT _ (initialPrimitive_norm_le_time T hT) A A₁ B B₁)
    hconst (norm_nonneg _) (by positivity))).trans_eq
  ring

end EulerTransverseEndpointBounds
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Actual moving-frame coordinates for initial-zero H¹ paths with arbitrary
terminal value.  The coordinate derivative is constructed in Bochner L².
The physical reconstruction and its differentiated identity follow from the
coefficient left inverse, the H¹ product rule and uniqueness of derivatives.
-/

noncomputable section


namespace EulerTransverseInitialCoordinates

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeH1FieldProduct
  EulerTransverseGramInverse EulerTransverseGramPath
open scoped Topology

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)

def initialCoordinates (u : TimeLp T E) (t : ℝ) : U :=
  extendPath T hT (frameLeftInversePath T Q c hc hQ) t (initialRealPrimitive T u t)

def initialCoordinateField (u : TimeLp T E) : TimeLp T U :=
  timeMultiplier T hT (frameLeftInversePath T Q c hc hQ) (initialPrimitiveTimeLp T hT u)

def initialCoordinateDerivative (u : TimeLp T E) : TimeLp T U :=
  fieldProductDerivative T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ) (initialPrimitiveTimeLp T hT u) u

theorem initialCoordinates_initial (u : TimeLp T E) :
    initialCoordinates T hT Q c hc hQ u 0 = 0 := by
  simp only [initialCoordinates, initialRealPrimitive_initial, map_zero]

theorem initialCoordinateField_ae (u : TimeLp T E) :
    (initialCoordinateField T hT Q c hc hQ u : ℝ → U) =ᵐ[timeMeasure T]
      initialCoordinates T hT Q c hc hQ u :=
  fieldProduct_ae T hT (frameLeftInversePath T Q c hc hQ)
    (initialPrimitiveTimeLp T hT u) (initialRealPrimitive T u)
    (initialPrimitiveTimeLp_ae T hT u)

variable (hd : ∀ t : Icc (0 : ℝ) T,
  HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)

include hd in
theorem initialCoordinates_h1 (u : TimeLp T E) :
    AbsolutelyContinuousOnInterval (initialCoordinates T hT Q c hc hQ u) 0 T ∧
      (initialCoordinateField T hT Q c hc hQ u : ℝ → U) =ᵐ[timeMeasure T]
        initialCoordinates T hT Q c hc hQ u ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt (initialCoordinates T hT Q c hc hQ u)
          (initialCoordinateDerivative T hT Q Q₁ c hc hQ u t) t :=
  fieldProduct_h1 T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
    (frameLeftInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd)
    (initialPrimitiveTimeLp T hT u) u (initialRealPrimitive T u)
    (initialRealPrimitive_absolutelyContinuous T u)
    (initialPrimitiveTimeLp_ae T hT u) (initialRealPrimitive_hasDerivAt_ae T u)

/-- The constructed coordinates reconstruct the actual nonzero-terminal path. -/
theorem initialCoordinates_reconstruct (u : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = initialRealPrimitive T u t)
    (t : Icc (0 : ℝ) T) :
    Q t (initialCoordinates T hT Q c hc hQ u t) = initialRealPrimitive T u t := by
  obtain ⟨x, hx⟩ := huRange t
  simp only [initialCoordinates, extendPath, projIcc_of_mem hT t.property]
  rw [← hx]
  change Q t (frameLeftInverse (Q t) c hc (hQ t) (Q t x)) = Q t x
  rw [frameLeftInverse_apply]

include hd in
/-- Differentiating reconstruction gives the literal physical velocity a.e. -/
theorem initialCoordinateDerivative_reconstruct_ae (u : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = initialRealPrimitive T u t) :
    ∀ᵐ t ∂timeMeasure T,
      u t = extendPath T hT Q₁ t (initialCoordinates T hT Q c hc hQ u t) +
        extendPath T hT Q t (initialCoordinateDerivative T hT Q Q₁ c hc hQ u t) := by
  let ξ := initialCoordinateField T hT Q c hc hQ u
  let v := initialCoordinateDerivative T hT Q Q₁ c hc hQ u
  have hξ := initialCoordinates_h1 T hT Q Q₁ c hc hQ hd u
  have hprod := fieldProduct_hasDerivAt_ae T hT Q Q₁ hd ξ v
    (initialCoordinates T hT Q c hc hQ u) hξ.2.1 hξ.2.2
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem, initialRealPrimitive_hasDerivAt_ae T u, hprod,
    fieldProductDerivative_ae T hT Q Q₁ ξ v, hξ.2.1] with t ht hud hpd hp hξt
  have he : initialRealPrimitive T u =ᶠ[𝓝 t]
      (fun s => extendPath T hT Q s (initialCoordinates T hT Q c hc hQ u s)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simpa only [extendPath, projIcc_of_mem hT hs] using
      (initialCoordinates_reconstruct T hT Q c hc hQ u huRange ⟨s, hs⟩).symm
  have hu := hud.unique (hpd.congr_of_eventuallyEq he)
  change u t = fieldProductDerivative T hT Q Q₁ ξ v t at hu
  rw [hu, hp]
  exact congrArg (fun a => extendPath T hT Q₁ t a + extendPath T hT Q t (v t)) hξt

end EulerTransverseInitialCoordinates
end
end EulerChunkUnit


