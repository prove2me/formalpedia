-- Prove2me | Definitions.hex_7e.hex_25.Def_EulerChunk3641_012f2
-- name    : EulerChunk3641_012f2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:36:03.238125+00:00
-- url     : https://prove2.me/theorems/7e25a83a-fa6a-568a-8e93-7b56f0ee92ea
-- title:
--   EulerChunk3641_012f2
-- statement:
--   EulerChunk3641_012f2 is the next chunk in the Euler comparator development, following the published chunk 012eb2. It continues the analytic construction involving slopes, derivatives, and manifold structure used in the Euler chunk sequence, with the same statements and proofs as the staged chunk 012f apart from the updated predecessor import to 012eb2.
-- source:
--   Local v4.33.1 port; see handoffs/euler/012f2/chunk_012f2.lean (gate run169).

import Definitions.hex_e0.hex_a0.Def_EulerChunk3641_012eb2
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

/-! Smooth parameter dependence in actual L² from square-integrable fiberwise jets. -/

noncomputable section


namespace EulerLpSmoothFamily

open MeasureTheory Filter EulerLpDerivative
open scoped ContDiff Topology

universe u v w

variable {X : Type u} [MeasurableSpace X] {P : Type v}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual parameter jets on almost every fiber, with one L² majorant per derivative order. -/
structure SmoothFamily (μ : Measure X) (P : Type v) (V : Type w)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : P → X → V
  smooth : ∀ᵐ x ∂μ, ContDiff ℝ ∞ (fun a => field a x)
  jet : (n : ℕ) → P → Lp (P [×n]→L[ℝ] V) 2 μ
  jet_ae : ∀ n a, jet n a =ᵐ[μ] fun x => iteratedFDeriv ℝ n (fun b => field b x) a
  bound : ℕ → Lp ℝ 2 μ
  bounded : ∀ n, ∀ᵐ x ∂μ, ∀ a, ‖iteratedFDeriv ℝ n (fun b => field b x) a‖ ≤ bound n x

namespace SmoothFamily

variable {μ : Measure X}

def value (A : SmoothFamily μ P V) (a : P) : Lp V 2 μ :=
  (continuousMultilinearCurryFin0 ℝ P V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    2 μ (A.jet 0 a)

theorem value_ae (A : SmoothFamily μ P V) (a : P) : A.value a =ᵐ[μ] A.field a := by
  filter_upwards [(continuousMultilinearCurryFin0 ℝ P V).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
    (A.jet 0 a), A.jet_ae 0 a] with x hx hj
  rw [show A.value a x = continuousMultilinearCurryFin0 ℝ P V (A.jet 0 a x) from hx, hj]
  rw [iteratedFDeriv_zero_eq_comp]
  exact (continuousMultilinearCurryFin0 ℝ P V).apply_symm_apply _

def derivative (A : SmoothFamily μ P V) : SmoothFamily μ P (P →L[ℝ] V) where
  field a x := fderiv ℝ (fun b => A.field b x) a
  smooth := A.smooth.mono (fun _ hx => hx.fderiv_right (m := ∞) (by simp))
  jet n a := (continuousMultilinearCurryRightEquiv' ℝ n P V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    2 μ (A.jet (n+1) a)
  jet_ae n a := by
    let L : (P [×(n+1)]→L[ℝ] V) →L[ℝ] (P [×n]→L[ℝ] (P →L[ℝ] V)) :=
      (continuousMultilinearCurryRightEquiv' ℝ n P V).toContinuousLinearEquiv.toContinuousLinearMap
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (𝕜 := ℝ) (𝕜' := ℝ)
      (E := P [×(n+1)]→L[ℝ] V) (F := P [×n]→L[ℝ] (P →L[ℝ] V))
      (σ := RingHom.id ℝ) L (A.jet (n+1) a), A.jet_ae (n+1) a] with x hx hj
    rw [hx, hj, iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ n P V).apply_symm_apply _
  bound n := A.bound (n+1)
  bounded n := (A.bounded (n+1)).mono (fun x hx a => by
    simpa only [norm_iteratedFDeriv_fderiv] using hx a)

theorem bound_nonneg (A : SmoothFamily μ P V) (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ A.bound n x :=
  (A.bounded n).mono (fun _ hx => (norm_nonneg _).trans (hx 0))

theorem hasFDerivAt_value (A : SmoothFamily μ P V) (a : P) :
    HasFDerivAt A.value (derivativeMap μ (A.derivative.value a)) a := by
  have hshift : HasFDerivAt (fun b => A.value (b+a))
      (derivativeMap μ (A.derivative.value a)) 0 := by
    apply EulerLpDerivative.hasFDerivAt_of_dominated μ
      (fun b => A.value (b+a)) (fun b x => A.field (b+a) x)
      (fun b => A.value_ae (b+a)) (A.derivative.value a) _ (A.bound 1)
      (Lp.memLp (A.bound 1)) (A.bound_nonneg 1)
    · apply Eventually.of_forall
      intro b
      filter_upwards [A.smooth, A.bounded 1] with x hx hb
      have hd (c : P) : ‖fderiv ℝ (fun d => A.field d x) c‖ ≤ A.bound 1 x := by
        simpa only [norm_iteratedFDeriv_one] using hb c
      have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (f := fun c => A.field c x) (s := Set.univ)
        (fun c _ => hx.differentiable (by simp) c) (fun c _ => hd c)
        (convex_univ : Convex ℝ (Set.univ : Set P)) (Set.mem_univ a) (Set.mem_univ (b+a))
      simpa only [zero_add, add_sub_cancel_right] using hh
    · filter_upwards [A.smooth, A.derivative.value_ae a] with x hx hd
      rw [hd]
      change HasFDerivAt (fun b => A.field (b+a) x)
        (fderiv ℝ (fun b => A.field b x) a) (0 : P)
      apply (hasFDerivAt_comp_add_right (f := fun b => A.field b x) a).mpr
      simpa only [zero_add] using (hx.differentiable (by simp) a).hasFDerivAt
  simpa only [zero_add] using (hasFDerivAt_comp_add_right a).mp hshift

theorem fderiv_value (A : SmoothFamily μ P V) :
    fderiv ℝ A.value = fun a => derivativeBundling μ (A.derivative.value a) :=
  funext (fun a => (A.hasFDerivAt_value a).fderiv)

end SmoothFamily

end EulerLpSmoothFamily
end
end EulerChunkUnit

section EulerChunkUnit

/-! All-order L² parameter regularity with the original square-integrable derivative bounds. -/

noncomputable section


namespace EulerLpSmoothFamily.SmoothFamily

open MeasureTheory Filter EulerLpDerivative
open scoped ContDiff Topology

universe u w

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem contDiff_value_nat_aux (n : ℕ) :
    ∀ (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothFamily μ P V),
      ContDiff ℝ n A.value := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun a => (A.hasFDerivAt_value a).continuousAt))
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a => (A.hasFDerivAt_value a).differentiableAt, by simp, ?_⟩
    rw [A.fderiv_value]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : WithTop ℕ∞))
      (E := Lp (P →L[ℝ] V) 2 μ) (F := P →L[ℝ] Lp V 2 μ)
      (derivativeBundling μ)).comp (ih (P →L[ℝ] V) A.derivative)

/-- Genuine smoothness in the full L² norm, not merely pointwise in the measured variable. -/
theorem contDiff_value (A : SmoothFamily μ P V) : ContDiff ℝ ∞ A.value :=
  contDiff_infty.mpr (fun n => contDiff_value_nat_aux n V A)

theorem norm_value_le (A : SmoothFamily μ P V) (a : P) : ‖A.value a‖ ≤ ‖A.bound 0‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [A.value_ae a, A.bounded 0] with x hx hb
  rw [hx]
  have hh : ‖A.field a x‖ ≤ A.bound 0 x := by simpa only [norm_iteratedFDeriv_zero] using hb a
  exact hh.trans (le_abs_self (A.bound 0 x))

private theorem norm_iteratedFDeriv_value_aux (n : ℕ) :
    ∀ (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothFamily μ P V) (a : P),
      ‖iteratedFDeriv ℝ n A.value a‖ ≤ ‖A.bound n‖ := by
  induction n with
  | zero =>
    intro V _ _ A a
    rw [norm_iteratedFDeriv_zero]
    exact A.norm_value_le a
  | succ n ih =>
    intro V _ _ A a
    rw [← norm_iteratedFDeriv_fderiv, A.fderiv_value]
    have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := P)
      (F := Lp (P →L[ℝ] V) 2 μ) (G := P →L[ℝ] Lp V 2 μ)
      (derivativeBundling μ) (A.derivative.contDiff_value.contDiffAt (x := a)) (n := n) ENat.LEInfty.out
    have hi := ih (P →L[ℝ] V) A.derivative a
    rw [show A.derivative.bound n = A.bound (n+1) from rfl] at hi
    exact h.trans ((mul_le_mul_of_nonneg_right
      (derivativeBundling_norm_le_one (P := P) (V := V) μ) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hi))

/-- Each true L² derivative inherits its original fiberwise L² majorant with constant one. -/
theorem norm_iteratedFDeriv_value_le (A : SmoothFamily μ P V) (n : ℕ) (a : P) :
    ‖iteratedFDeriv ℝ n A.value a‖ ≤ ‖A.bound n‖ := norm_iteratedFDeriv_value_aux n V A a

end EulerLpSmoothFamily.SmoothFamily
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual spatial derivatives of the forcing supply the time-space translation hypotheses. -/

noncomputable section


namespace EulerMeanForcing

open MeasureTheory EulerSmoothLimit EulerLpTranslation EulerLpDerivative
  EulerTimeLp EulerTimeLpBoundedMap EulerLpSmoothFamily Filter
open scoped ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem orbitJet_memLp (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t => (A t).jetLp n) 2 (timeMeasure T)) (n : ℕ) (a : Space) :
    MemLp (fun t => iteratedFDeriv ℝ n (fun b : Space => translation b (A t).toLp) a)
      2 (timeMeasure T) := by
  have h := ((hA n).continuousLinearMap_comp (translation (V := Space [×n]→L[ℝ] V) a).toContinuousLinearMap).continuousLinearMap_comp
    (multilinearBundling (P := Space) (V := V) volume n)
  exact h.ae_eq (Eventually.of_forall (fun t => (A t).iteratedFDeriv_translation_eq n a |>.symm))

def forcingFamily (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t => (A t).jetLp n) 2 (timeMeasure T)) :
    SmoothFamily (timeMeasure T) Space (L2Space V) where
  field a t := translation a (A t).toLp
  smooth := Eventually.of_forall (fun t => (A t).translation_contDiff)
  jet n a := (orbitJet_memLp T A hA n a).toLp
    (fun t => iteratedFDeriv ℝ n (fun b : Space => translation b (A t).toLp) a)
  jet_ae n a := (orbitJet_memLp T A hA n a).coeFn_toLp
  bound n := (hA n).norm.toLp (fun t => ‖(A t).jetLp n‖)
  bounded n := by
    filter_upwards [(hA n).norm.coeFn_toLp] with t ht
    intro a
    rw [ht]
    exact (A t).norm_iteratedFDeriv_translation_le n a

theorem forcingFamily_value_eq (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t => (A t).jetLp n) 2 (timeMeasure T))
    (f : TimeLp T (L2Space V)) (hf : f =ᵐ[timeMeasure T] fun t => (A t).toLp) (a : Space) :
    (forcingFamily T A hA).value a = timeLiftIsometry T (translation a) f := by
  apply Lp.ext
  filter_upwards [(forcingFamily T A hA).value_ae a,
    timeLift_ae T (translation a).toContinuousLinearMap f, hf] with t hv ht he
  change (forcingFamily T A hA).value a t = timeLift T (translation a).toContinuousLinearMap f t
  rw [hv, ht, he]
  rfl

/-- Smooth forcing slices with actual square-integrable spatial jets have a smooth Bochner translation orbit. -/
theorem forcing_translation_contDiff (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t => (A t).jetLp n) 2 (timeMeasure T))
    (f : TimeLp T (L2Space V)) (hf : f =ᵐ[timeMeasure T] fun t => (A t).toLp) :
    ContDiff ℝ ∞ (fun a : Space => timeLiftIsometry T (translation a) f) := by
  have he : (fun a : Space => timeLiftIsometry T (translation a) f) = (forcingFamily T A hA).value :=
    funext (fun a => (forcingFamily_value_eq T A hA f hf a).symm)
  rw [he]
  exact (forcingFamily T A hA).contDiff_value

/-- The true time-space derivative norm is bounded by the original ordinary spatial jet norm, without extra factors. -/
theorem forcing_translation_jet_bound (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t => (A t).jetLp n) 2 (timeMeasure T))
    (f : TimeLp T (L2Space V)) (hf : f =ᵐ[timeMeasure T] fun t => (A t).toLp)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => timeLiftIsometry T (translation b) f) a‖ ≤
      ‖(hA n).toLp (fun t => (A t).jetLp n)‖ := by
  have he : (fun b : Space => timeLiftIsometry T (translation b) f) = (forcingFamily T A hA).value :=
    funext (fun b => (forcingFamily_value_eq T A hA f hf b).symm)
  have h := (forcingFamily T A hA).norm_iteratedFDeriv_value_le n a
  have hn : ‖(forcingFamily T A hA).bound n‖ = ‖(hA n).toLp (fun t => (A t).jetLp n)‖ := by
    change ‖(hA n).norm.toLp (fun t => ‖(A t).jetLp n‖)‖ = _
    simp only [Lp.norm_toLp, eLpNorm_norm]
  exact (congrArg (fun g : Space → TimeLp T (L2Space V) =>
    ‖iteratedFDeriv ℝ n g a‖) he).trans_le (h.trans_eq hn)

end EulerMeanForcing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Continuous ordinary forcing jets supply the Bochner hypotheses

On the compact time interval, continuous actual spatial L² jets are
automatically square integrable. The continuous and Bochner orbit theorems
therefore use the same concrete forcing data.
-/

noncomputable section

namespace EulerContinuousForcing

open Set MeasureTheory EulerSmoothLimit EulerLpTranslation EulerTimeLp EulerVolterraConvolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem spatialJets_memLp (T : ℝ) (hT : 0 ≤ T) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t : Icc (0 : ℝ) T => (A t).jetLp n)) (n : ℕ) :
    MemLp (fun t => (A t).jetLp n) 2 (timeMeasure T) := by
  let J : C(Icc (0 : ℝ) T,L2Space (Space [×n]→L[ℝ] V)) :=
    spatialJetPath (fun t : Icc (0 : ℝ) T => A t) hA n
  apply (path_memLp T hT J).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change (A (projIcc 0 T hT t)).jetLp n = (A t).jetLp n
  rw [projIcc_of_mem hT ht]

theorem forcing_representation (T : ℝ) (hT : 0 ≤ T) (A : ℝ → SmoothL2Field V)
    (fC : C(Icc (0 : ℝ) T,L2Space V)) (hC : ∀ t, fC t = (A t).toLp)
    (f : TimeLp T (L2Space V))
    (hf : (f : ℝ → L2Space V) =ᵐ[timeMeasure T] extendPath T hT fC) :
    (f : ℝ → L2Space V) =ᵐ[timeMeasure T] fun t => (A t).toLp := by
  filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht]
  change fC (projIcc 0 T hT t) = (A t).toLp
  rw [hC, projIcc_of_mem hT hmem]

end EulerContinuousForcing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Concrete source data for the mean packet provider

This record contains only the given matrix coefficients and the manuscript's
pointwise inequalities and time identities. Its solver and strong evolution
are the previously constructed actual variational inverse, not input fields.
-/

noncomputable section

namespace EulerMeanPacketProvider

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanCoefficients EulerMeanBoundary EulerMeanHarmonic
  EulerMeanSourceInverse EulerMeanVariationalInverse EulerLiftedPressure EulerTimeLp EulerVolterraConvolution
open scoped ContDiff NNReal

/-- Literal coefficient data and source smallness hypotheses. -/
structure Data where
  T : ℝ
  T_pos : 0 < T
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  ℓ_le_one : ℓ ≤ 1
  F : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)
  F₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)
  F₂ : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)
  M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)
  H : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)
  FInv : C(Icc (0 : ℝ) T,Field)
  M0 : BoundedSmoothField (Space →L[ℝ] Space)
  Be : ℝ
  Bc : ℝ
  L : ℝ
  r : ℝ
  K : ℝ
  Be_nonneg : 0 ≤ Be
  Bc_nonneg : 0 ≤ Bc
  L_lower : boundaryLocalizationC1*Bc ≤ L
  r_nonneg : 0 ≤ r
  r_le_quarter : r ≤ 1/4
  K_nonneg : 0 ≤ K
  exterior_lower : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : Space, -Be*‖v‖^2 ≤ ⟪M0.field x v,v⟫_ℝ
  core_lower : ∀ x, ‖ℓ • x‖ < r → ∀ v : Space, -Bc*‖v‖^2 ≤ ⟪M0.field x v,v⟫_ℝ
  inverse_left : ∀ t x v, FInv t x (F.field t x v) = v
  inverse_right : ∀ t x v, F.field t x (FInv t x v) = v
  inverse_initial : ∀ x v, FInv ⟨0, le_rfl, T_pos.le⟩ x v = v
  derivative_initial : ∀ x, F₁.field ⟨0, le_rfl, T_pos.le⟩ x = M0.field x
  frame_time : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
    HasDerivWithinAt (fun s => extendPath (Y := Field) T T_pos.le F.field s x)
      (extendPath (Y := Field) T T_pos.le F₁.field t x) (Icc (0 : ℝ) T) t
  derivative_time : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
    HasDerivWithinAt (fun s => extendPath (Y := Field) T T_pos.le F₁.field s x)
      (extendPath (Y := Field) T T_pos.le F₂.field t x) (Icc (0 : ℝ) T) t
  second_equation : ∀ t x v, F₂.field t x v = -(H.field t x (F.field t x v))
  strain_equation : ∀ t x v, F₁.field t x v = M.field t x (F.field t x v)
  curvature_upper : ∀ t x v, ⟪H.field t x v,v⟫_ℝ ≤ K*‖v‖^2
  small : K*(T^2/2)+Be*T+boundaryLocalizationC2*Bc*r^3*T ≤ 1/2

namespace Data

variable (D : Data)

abbrev opF := operatorPath D.T D.F.field
abbrev opF₁ := operatorPath D.T D.F₁.field
abbrev opF₂ := operatorPath D.T D.F₂.field
abbrev opM := operatorPath D.T D.M.field
abbrev opH := operatorPath D.T D.H.field
abbrev opInv := operatorPath D.T D.FInv

theorem opInv_left : ∀ t v, D.opInv t (D.opF t v) = v :=
  operatorPath_inverse D.T D.FInv D.F.field D.inverse_left

theorem opInv_right : ∀ t v, D.opF t (D.opInv t v) = v :=
  operatorPath_inverse D.T D.F.field D.FInv D.inverse_right

theorem opInv_initial : D.opInv ⟨0, le_rfl, D.T_pos.le⟩ = ContinuousLinearMap.id ℝ L2 :=
  operatorPath_identity_at D.T D.FInv ⟨0, le_rfl, D.T_pos.le⟩ D.inverse_initial

theorem opF_time : ∀ t : Icc (0 : ℝ) D.T,
    HasDerivWithinAt (extendPath D.T D.T_pos.le D.opF) (D.opF₁ t) (Icc (0 : ℝ) D.T) t :=
  operatorPath_hasDerivWithinAt D.T D.T_pos.le D.F.field D.F₁.field D.frame_time

theorem opF₁_time : ∀ t : Icc (0 : ℝ) D.T,
    HasDerivWithinAt (extendPath D.T D.T_pos.le D.opF₁) (D.opF₂ t) (Icc (0 : ℝ) D.T) t :=
  operatorPath_hasDerivWithinAt D.T D.T_pos.le D.F₁.field D.F₂.field D.derivative_time

theorem opF₁_initial : D.opF₁ ⟨0, le_rfl, D.T_pos.le⟩ =
    coefficientOperator D.M0.field D.M0.field.continuous.aestronglyMeasurable
      ‖D.M0.field‖₊ D.M0.field.norm_coe_le_norm :=
  operatorPath_initial_coefficient D.T D.T_pos.le D.F₁.field D.M0.field
    D.derivative_initial ‖D.M0.field‖₊ D.M0.field.norm_coe_le_norm

theorem opF₂_eq : ∀ t, D.opF₂ t = -(D.opH t).comp (D.opF t) := by
  intro t
  apply ContinuousLinearMap.ext
  intro v
  exact operatorPath_neg_comp D.T D.H.field D.F.field D.F₂.field D.second_equation t v

theorem opStrain_eq : ∀ t v, D.opF₁ t v = D.opM t (D.opF t v) :=
  operatorPath_comp D.T D.M.field D.F.field D.F₁.field D.strain_equation

theorem opCurvature_upper : ∀ t v, ⟪D.opH t v,v⟫_ℝ ≤ D.K*‖v‖^2 :=
  operatorPath_quadratic_upper D.T D.H.field D.K D.curvature_upper

/-- The actual source weak inverse with the harmonic boundary estimate discharged. -/
def solver : TimeLp D.T L2 →L[ℝ] meanDerivatives D.T D.T_pos.le D.opInv :=
  sourceMeanSolver D.T D.T_pos.le D.ℓ D.ℓ_pos D.M0.field D.M0.field.continuous.aestronglyMeasurable
    ‖D.M0.field‖₊ D.M0.field.norm_coe_le_norm D.Be D.Bc D.L D.r D.Be_nonneg D.Bc_nonneg
    D.L_lower D.r_nonneg D.r_le_quarter D.exterior_lower D.core_lower
    D.opInv D.opH D.K D.K_nonneg D.opInv_initial D.opCurvature_upper D.small

/-- The source strong evolution is obtained from the constructed inverse. -/
def evolution (f : TimeLp D.T L2) :
    StrongMeanEvolution D.T D.T_pos.le D.opInv D.opF D.opF₁
      (boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos)) D.L (D.solver f) f :=
  Classical.choice (sourceMeanSolver_strong D.T D.T_pos.le D.ℓ D.ℓ_pos
    D.M0.field D.M0.field.continuous.aestronglyMeasurable ‖D.M0.field‖₊ D.M0.field.norm_coe_le_norm
    D.Be D.Bc D.L D.r D.Be_nonneg D.Bc_nonneg D.L_lower D.r_nonneg D.r_le_quarter
    D.exterior_lower D.core_lower D.opInv D.opF D.opF₁ D.opF₂ D.opH D.K D.K_nonneg
    D.opInv_initial D.opCurvature_upper D.small D.opF_time D.opF₁_time
    D.opInv_left D.opInv_right D.opF₁_initial D.opF₂_eq f)

abbrev frameLower : ℝ := meanFrameCoercivity D.T D.opInv

theorem frameLower_pos : 0 < D.frameLower := meanFrameCoercivity_pos D.T D.opInv

theorem frame_lower : ∀ t v, D.frameLower*‖v‖^2 ≤ ‖solenoidalFrame D.T D.opF t v‖^2 :=
  solenoidalFrame_lower D.T D.opInv D.opF D.opInv_left

end Data

end EulerMeanPacketProvider
end
end EulerChunkUnit


