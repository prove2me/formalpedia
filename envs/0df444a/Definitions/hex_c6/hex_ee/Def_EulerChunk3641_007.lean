-- Prove2me | Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
-- name    : EulerChunk3641_007
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T03:58:24.060651+00:00
-- url     : https://prove2.me/theorems/c6ee0b3e-c137-5fb2-a8f6-fd3f7331267a
-- title:
--   Euler blowup chunk 007 (#3641)
-- statement:
--   Chunk 007 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_23.hex_26.Def_EulerChunk3641_005
import Definitions.hex_bc.hex_28.Def_EulerChunk3641_006
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

section EulerChunkUnit

/-! The actual nonlinear correction source is identical across compatible Sobolev levels. -/

noncomputable section

namespace EulerCorrectionSourceRestriction

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevTransport EulerAsymmetricTransport
  EulerSobolevNonlinearCompatibility EulerSobolevCorrectionCompatibility EulerCorrectionOperators
  EulerCorrectionLowerData EulerGevreyOrderZero
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual quadratic transport field restricts to the same lower-order transport. -/
theorem truncate_transport {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period ((q+1)+1)) :
    truncateOperator period q (transportBilinear period (by omega : 6 ≤ q+1) L hL u v) =
      transportBilinear period hq L hL (truncateOperator period (q+1) u) (truncateOperator period (q+1) v) := by
  have h := restrict_asymmetricTransport period (by omega : 6 ≤ q+1) hq (by omega : q ≤ q+1)
    L hL (truncateOperator period (q+1) u) v
  rw [asymmetricTransport_eq period (by omega : 6 ≤ q+1) L hL u v] at h
  exact h.trans (asymmetricTransport_eq period hq L hL
    (truncateOperator period (q+1) u) (truncateOperator period (q+1) v))

/-- Restricting the literal nonlinear raw source gives the raw source of the actual lower data. -/
theorem truncate_rawSource {q : ℕ} (hq : 6 ≤ q) {T : ℝ}
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (t : Icc (0 : ℝ) T) (u : SobolevSpace period ((q+1)+1)) :
    truncateOperator period q (D.rawSource period (by omega : 6 ≤ q+1) t u) =
      (lowerData period D KG KL KQ hG hL hQ).rawSource period hq t (truncateOperator period (q+1) u) := by
  let L := velocityComponents D.κ D.direction
  have hL1 := velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound
  have ht := truncate_transport period hq L hL1 (D.approximation t+u) u
  have hf := restrict_orderZeroSource period (by omega : 6 ≤ q+1) hq (by omega : q ≤ q+1)
    L hL1 (D.linear.coefficient t) (D.linear.jet t) (KL t) (fun i => (D.quadratic i).coefficient t)
    (fun i => (D.quadratic i).jet t) (fun i => KQ i t) (D.approximation t) (D.residual t)
    (truncateOperator period (q+1) u)
  rw [correctionData_rawSource_split period D (by omega : 6 ≤ q+1),map_add]
  rw [correctionData_rawSource_split period (lowerData period D KG KL KQ hG hL hQ) hq]
  exact congrArg₂ (fun x y : SobolevSpace period q => x+y) ht hf

/-- The actual projected nonlinear mild source commutes exactly with Sobolev restriction. -/
theorem truncate_source {q : ℕ} (hq : 6 ≤ q) {T : ℝ}
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (t : Icc (0 : ℝ) T) (u : SobolevSpace period ((q+1)+1)) :
    truncateOperator period q ((D.coefficients period (by omega : 6 ≤ q+1)).apply t u) =
      ((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply t (truncateOperator period (q+1) u) := by
  change truncateOperator period q (-projectedSourceOperator period (D.metric.jet t) D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period (by omega : 6 ≤ q+1) t u)) =
    -projectedSourceOperator period (KG t) D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos t)
      ((lowerData period D KG KL KQ hG hL hQ).rawSource period hq t (truncateOperator period (q+1) u))
  rw [map_neg]
  have hp := restrict_projectedSource period (by omega : q ≤ q+1) (D.metric.jet t) (KG t)
    D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period (by omega : 6 ≤ q+1) t u)
  exact (congrArg Neg.neg hp).trans
    (congrArg (fun v => -projectedSourceOperator period (KG t) D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos t) v)
      (truncate_rawSource period hq D KG KL KQ hG hL hQ t u))

end EulerCorrectionSourceRestriction
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual pressure-projected quadratic source passes to uniform Sobolev path limits. -/

noncomputable section

namespace EulerQuadraticSourceLimit

open Set EulerQuadraticSource EulerVolterraConvolution
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The literal quadratic source evaluated along an actual continuous state path. -/
def sourcePath {T : ℝ} (C : Coefficients (Icc (0 : ℝ) T) X Y) (u : C(Icc (0 : ℝ) T,X)) :
    C(Icc (0 : ℝ) T,Y) := pathNonlinearity T C.apply C.continuous u

/-- The actual nonlinear source map obeys the proved ball Lipschitz bound in uniform path norm. -/
theorem sourcePath_sub_bound {T : ℝ} (C : Coefficients (Icc (0 : ℝ) T) X Y)
    (R : ℝ) (hR : 0 ≤ R) (u v : C(Icc (0 : ℝ) T,X)) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖sourcePath C u-sourcePath C v‖ ≤ C.ballLipschitz R*‖u-v‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (C.ballLipschitz_nonneg R hR) (norm_nonneg (u-v)))).mpr
  intro t
  have h := C.apply_sub_bound R hR t (u t) (v t)
    ((u.norm_coe_le_norm t).trans hu) ((v.norm_coe_le_norm t).trans hv)
  exact h.trans (mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm t) (C.ballLipschitz_nonneg R hR))

/-- Uniform convergence of actual bounded state paths gives uniform convergence of the literal quadratic source paths. -/
theorem sourcePath_tendsto {T : ℝ} (C : Coefficients (Icc (0 : ℝ) T) X Y)
    (R : ℝ) (hR : 0 ≤ R) (u : ℕ → C(Icc (0 : ℝ) T,X)) (v : C(Icc (0 : ℝ) T,X))
    (hu : ∀ n, ‖u n‖ ≤ R) (hv : ‖v‖ ≤ R) (h : Filter.Tendsto u Filter.atTop (𝓝 v)) :
    Filter.Tendsto (fun n => sourcePath C (u n)) Filter.atTop (𝓝 (sourcePath C v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => sourcePath_sub_bound C R hR (u n) v (hu n) hv)
  simpa only [mul_zero] using h.const_mul (C.ballLipschitz R)

end EulerQuadraticSourceLimit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Passing genuine Banach-valued evolution equations through uniform time-path limits. -/

noncomputable section

namespace EulerIntegralPathLimit

open MeasureTheory Set EulerVolterraConvolution
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration of the actual clamped time path is a bounded linear operator. -/
def pathIntegralOperator (T : ℝ) (hT : 0 ≤ T) (a b : ℝ) : C(Icc (0 : ℝ) T,E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t in a..b, extendPath T hT f t
      map_add' := by
        intro f g
        exact intervalIntegral.integral_add ((extendPath_continuous T hT f).intervalIntegrable a b)
          ((extendPath_continuous T hT g).intervalIntegrable a b)
      map_smul' := by
        intro c f
        exact intervalIntegral.integral_smul c (extendPath T hT f) }
    |b-a| (fun f => by
      change ‖∫ t in a..b, extendPath T hT f t‖ ≤ _
      have h : ‖∫ t in a..b, extendPath T hT f t‖ ≤ ‖f‖*|b-a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => extendPath_norm_le T hT f t)
      exact h.trans_eq (mul_comm _ _))

/-- The time-integral operator is the literal Bochner interval integral. -/
theorem pathIntegralOperator_apply (T : ℝ) (hT : 0 ≤ T) (a b : ℝ) (f : C(Icc (0 : ℝ) T,E)) :
    pathIntegralOperator T hT a b f = ∫ t in a..b, extendPath T hT f t := rfl

variable [CompleteSpace E]

/-- Interior time derivatives with continuous endpoint traces give the exact integral evolution formula. -/
theorem integral_equation_of_hasDerivAt (T : ℝ) (hT : 0 ≤ T)
    (u f : C(Icc (0 : ℝ) T,E))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (extendPath T hT u) (extendPath T hT f t) t)
    (t : Icc (0 : ℝ) T) :
    u t = u ⟨0,le_rfl,hT⟩ + pathIntegralOperator T hT 0 t.val f := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    (extendPath_continuous T hT u).continuousOn
    (fun r hr => hd r ⟨hr.1,hr.2.trans_le t.property.2⟩)
    ((extendPath_continuous T hT f).intervalIntegrable 0 t.val)
  change pathIntegralOperator T hT 0 t.val f =
    u (projIcc 0 T hT t.val)-u (projIcc 0 T hT 0) at h
  rw [projIcc_of_mem hT t.property,projIcc_of_mem hT ⟨le_rfl,hT⟩] at h
  exact (eq_add_of_sub_eq h.symm).trans (add_comm _ _)

omit [CompleteSpace E] in
/-- Actual integral evolution equations pass to uniform limits of the solution and derivative paths. -/
theorem integral_equation_limit (T : ℝ) (hT : 0 ≤ T)
    (u f : ℕ → C(Icc (0 : ℝ) T,E)) (v g : C(Icc (0 : ℝ) T,E))
    (hu : Filter.Tendsto u Filter.atTop (𝓝 v)) (hf : Filter.Tendsto f Filter.atTop (𝓝 g))
    (heq : ∀ n t, u n t = u n ⟨0,le_rfl,hT⟩ + pathIntegralOperator T hT 0 t.val (f n))
    (t : Icc (0 : ℝ) T) :
    v t = v ⟨0,le_rfl,hT⟩ + pathIntegralOperator T hT 0 t.val g := by
  have hv := ((ContinuousMap.evalCLM ℝ t).continuous.tendsto v).comp hu
  have hz := ((ContinuousMap.evalCLM ℝ ⟨0,le_rfl,hT⟩).continuous.tendsto v).comp hu
  have hi := ((pathIntegralOperator T hT 0 t.val).continuous.tendsto g).comp hf
  exact tendsto_nhds_unique hv ((hz.add hi).congr (fun n => (heq n t).symm))

/-- A continuous path satisfying the actual integral equation has the prescribed interior derivative. -/
theorem hasDerivAt_of_integral_equation (T : ℝ) (hT : 0 ≤ T)
    (u f : C(Icc (0 : ℝ) T,E))
    (heq : ∀ t, u t = u ⟨0,le_rfl,hT⟩ + pathIntegralOperator T hT 0 t.val f)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT u) (extendPath T hT f t) t := by
  have hd := ((extendPath_continuous T hT f).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (u ⟨0,le_rfl,hT⟩)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  change u (projIcc 0 T hT r) = _
  rw [projIcc_of_mem hT ⟨hr.1.le,hr.2.le⟩]
  exact heq ⟨r,hr.1.le,hr.2.le⟩

end EulerIntegralPathLimit
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual viscous derivative expressed using the identical lower-order nonlinear source. -/

noncomputable section

namespace EulerCorrectionLimitDerivative

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionSourceRestriction EulerQuadraticSource EulerQuadraticSourceLimit
  EulerViscosityDefect EulerViscosityCauchy EulerVolterraConvolution EulerMildEquationBridge EulerSobolevHeatGenerator
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on each actual Sobolev value space. -/
local instance limitDerivativeGroup (s : ℕ) : NormedAddCommGroup (SobolevSpace period s) := inferInstance

/-- The inherited real normed space on each actual Sobolev value space. -/
local instance limitDerivativeSpace (s : ℕ) : NormedSpace ℝ (SobolevSpace period s) := inferInstance

/-- The actual derivative of a high-order mild correction equals viscosity plus the literal lower-order nonlinear source. -/
theorem lower_mild_value_derivative {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (ν : ℝ) (hν : 0 < ν) (u : C(Icc (0 : ℝ) T,SobolevSpace period ((q+1)+1)))
    (hsol : ∀ t, u t = quadraticDuhamel period ν hν hT le_rfl
      (D.coefficients period (by omega : 6 ≤ q+1)) 0 u t)
    (r : ℝ) (hr : r ∈ Ioo 0 T) :
    HasDerivAt (fun x => value period (extendPath T hT u x))
      (ν • laplacianEvaluation period ((q+1)+1) (by omega) (u ⟨r,hr.1.le,hr.2.le⟩) +
        value period (((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply
          ⟨r,hr.1.le,hr.2.le⟩ (truncateOperator period (q+1) (u ⟨r,hr.1.le,hr.2.le⟩)))) r := by
  let τ : Icc (0 : ℝ) T := ⟨r,hr.1.le,hr.2.le⟩
  have hx := viscous_mild_hasDerivAt period (by omega : 2 ≤ q+1) ν hν T hT 0
    (D.coefficients period (by omega : 6 ≤ q+1)).apply
    (D.coefficients period (by omega : 6 ≤ q+1)).continuous u hsol r hr
  have hs := congrArg (value period (q := q)) (truncate_source period hq D KG KL KQ hG hL hQ τ (u τ))
  rw [value_truncateOperator] at hs
  apply hx.congr_deriv
  exact congrArg (fun v => ν • laplacianEvaluation period ((q+1)+1) (by omega) (u τ)+v) hs

end EulerCorrectionLimitDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-! A pointwise viscous derivative expressed as a continuous path. -/

noncomputable section

namespace EulerViscousPathDerivative

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeatGenerator
  EulerViscosityDefect EulerViscosityCauchy EulerVolterraConvolution

variable (period : ℝ) [Fact (0 < period)]

/-- The actual pointwise viscous derivative equals evaluation of its continuous source path. -/
theorem hasDerivAt_path {s q : ℕ} (hs : 2 ≤ s) (ν T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T,SobolevSpace period s))
    (f : C(Icc (0 : ℝ) T,SobolevSpace period q))
    (r : ℝ) (hr : r ∈ Ioo 0 T)
    (hd : HasDerivAt (fun x => value period (extendPath T hT u x))
      (ν • laplacianEvaluation period s hs (u ⟨r,hr.1.le,hr.2.le⟩) +
        value period (f ⟨r,hr.1.le,hr.2.le⟩)) r) :
    HasDerivAt (extendPath T hT (valuePath period T u))
      (extendPath T hT (viscousDefect period hs ν T u + valuePath period T f) r) r := by
  apply hd.congr_deriv
  change _ = (viscousDefect period hs ν T u + valuePath period T f) (projIcc 0 T hT r)
  rw [projIcc_of_mem hT ⟨hr.1.le,hr.2.le⟩]
  rfl

end EulerViscousPathDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual viscous derivative expressed using the identical lower-order nonlinear source. -/

noncomputable section

namespace EulerCorrectionLimitPathDerivative

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionSourceRestriction EulerQuadraticSource EulerQuadraticSourceLimit
  EulerViscosityDefect EulerViscosityCauchy EulerVolterraConvolution EulerMildEquationBridge EulerSobolevHeatGenerator
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on each actual Sobolev value space. -/
local instance limitDerivativeGroup (s : ℕ) : NormedAddCommGroup (SobolevSpace period s) := inferInstance

/-- The inherited real normed space on each actual Sobolev value space. -/
local instance limitDerivativeSpace (s : ℕ) : NormedSpace ℝ (SobolevSpace period s) := inferInstance

/-- The actual derivative of a high-order mild correction equals viscosity plus the literal lower-order nonlinear source. -/
theorem lower_mild_path_derivative {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (ν : ℝ) (hν : 0 < ν) (u : C(Icc (0 : ℝ) T,SobolevSpace period ((q+1)+1)))
    (hsol : ∀ t, u t = quadraticDuhamel period ν hν hT le_rfl
      (D.coefficients period (by omega : 6 ≤ q+1)) 0 u t)
    (r : ℝ) (hr : r ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT (valuePath period T u))
      (extendPath T hT (viscousDefect period (by omega : 2 ≤ (q+1)+1) ν T u +
        valuePath period T (sourcePath ((lowerData period D KG KL KQ hG hL hQ).coefficients period hq)
          ((truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u))) r) r := by
  exact EulerViscousPathDerivative.hasDerivAt_path period (by omega : 2 ≤ (q+1)+1) ν T hT u
    (sourcePath ((lowerData period D KG KL KQ hG hL hQ).coefficients period hq)
      ((truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u)) r hr
    (EulerCorrectionLimitDerivative.lower_mild_value_derivative period hq T hT D KG KL KQ hG hL hQ ν hν u hsol r hr)

end EulerCorrectionLimitPathDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-! Strong convergence of the actual nonlinear and viscous right-hand sides. -/

noncomputable section

namespace EulerViscousSourcePathLimit

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerQuadraticSource EulerQuadraticSourceLimit EulerSobolevPathLimits
  EulerViscosityDefect EulerViscosityCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on each actual Sobolev value space. -/
local instance sourceLimitGroup (s : ℕ) : NormedAddCommGroup (SobolevSpace period s) := inferInstance

/-- The inherited real normed space on each actual Sobolev value space. -/
local instance sourceLimitSpace (s : ℕ) : NormedSpace ℝ (SobolevSpace period s) := inferInstance

/-- The literal continuous viscous right-hand side with the source evaluated one Sobolev order lower. -/
def viscousSourcePath {q : ℕ} (hq : 2 ≤ (q+1)+1) (ν T : ℝ)
    (C : Coefficients (Icc (0 : ℝ) T) (SobolevSpace period (q+1)) (SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T,SobolevSpace period ((q+1)+1))) :
    C(Icc (0 : ℝ) T,LiftL2 period) :=
  viscousDefect period hq ν T u + valuePath period T
    (sourcePath C ((truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u))

/-- Uniformly bounded strongly convergent states have convergent actual nonlinear-viscous right-hand sides. -/
theorem viscousSourcePath_tendsto {q : ℕ} (hq : 2 ≤ (q+1)+1) (T : ℝ)
    (C : Coefficients (Icc (0 : ℝ) T) (SobolevSpace period (q+1)) (SobolevSpace period q))
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period ((q+1)+1)))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) (M : ℝ) (huM : ∀ n, ‖u n‖ ≤ M)
    (hconv : Filter.Tendsto (fun n => (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
      Filter.atTop (𝓝 e)) :
    Filter.Tendsto (fun n => viscousSourcePath period hq (viscositySequence n) T C (u n))
      Filter.atTop (𝓝 (valuePath period T (sourcePath C e))) := by
  let v := fun n => (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n)
  have hM : 0 ≤ M := (norm_nonneg (u 0)).trans (huM 0)
  have hvM : ∀ n, ‖v n‖ ≤ M := fun n =>
    (restrict_path_norm period (by omega : q+1 ≤ (q+1)+1) T (u n)).trans (huM n)
  have heM : ‖e‖ ≤ M := limit_norm_bound period T M v e hconv hvM
  have hg := sourcePath_tendsto C M hM v e hvM heM hconv
  have hgval := ((valueOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T)).continuous.tendsto
    (sourcePath C e) |>.comp hg
  have hv := viscousDefect_tendsto_zero period hq T M u huM
  simpa only [viscousSourcePath,v,valuePath,Function.comp_def,zero_add] using hv.add hgval

/-- Strong convergence after restriction preserves the underlying continuous L² path. -/
theorem valuePath_tendsto_of_truncate {q : ℕ} (T : ℝ)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period q))
    (hconv : Filter.Tendsto (fun n => (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
      Filter.atTop (𝓝 e)) :
    Filter.Tendsto (fun n => valuePath period T (u n)) Filter.atTop (𝓝 (valuePath period T e)) :=
  ((valueOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T)).continuous.tendsto e |>.comp hconv

end EulerViscousSourcePathLimit
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal inviscid correction equation follows from the actual strongly convergent viscous family. -/

noncomputable section

namespace EulerCorrectionLimitEquation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionSourceRestriction EulerQuadraticSource EulerQuadraticSourceLimit EulerIntegralPathLimit
  EulerSobolevPathLimits EulerViscosityDefect EulerViscosityCauchy EulerVolterraConvolution
  EulerMildEquationBridge EulerSobolevHeatGenerator EulerCorrectionLimitPathDerivative
  EulerViscousPathDerivative EulerViscousSourcePathLimit
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on each actual Sobolev value space. -/
local instance limitEquationGroup (s : ℕ) : NormedAddCommGroup (SobolevSpace period s) := inferInstance

/-- The inherited real normed space on each actual Sobolev value space. -/
local instance limitEquationSpace (s : ℕ) : NormedSpace ℝ (SobolevSpace period s) := inferInstance

/-- A genuine bounded viscous family converging one Sobolev order lower solves the actual inviscid correction equation at the limit.
The nonlinear source restriction and convergence, the vanishing viscosity term, and the integral passage are proved internally. -/
theorem correction_limit_equation {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period ((q+1)+1)))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) (M : ℝ) (huM : ∀ n, ‖u n‖ ≤ M)
    (hconv : Filter.Tendsto (fun n => (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
      Filter.atTop (𝓝 e))
    (hsol : ∀ n t, u n t = quadraticDuhamel period (viscositySequence n) (viscositySequence_pos n) hT le_rfl
      (D.coefficients period (by omega : 6 ≤ q+1)) 0 (u n) t)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (extendPath T hT e r))
      (value period (((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply
        ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩))) t := by
  let Dlow := lowerData period D KG KL KQ hG hL hQ
  let g := valuePath period T (sourcePath (Dlow.coefficients period hq) e)
  let f := fun n => viscousSourcePath period (by omega : 2 ≤ (q+1)+1)
    (viscositySequence n) T (Dlow.coefficients period hq) (u n)
  have hf : Filter.Tendsto f Filter.atTop (𝓝 g) :=
    viscousSourcePath_tendsto period (by omega : 2 ≤ (q+1)+1) T
      (Dlow.coefficients period hq) u e M huM hconv
  have huval := valuePath_tendsto_of_truncate period T u e hconv
  have hd : ∀ n r, r ∈ Ioo 0 T → HasDerivAt (extendPath T hT (valuePath period T (u n)))
      (extendPath T hT (f n) r) r := by
    intro n r hr
    exact lower_mild_path_derivative period hq T hT D KG KL KQ hG hL hQ
      (viscositySequence n) (viscositySequence_pos n) (u n) (hsol n) r hr
  have heq : ∀ τ, valuePath period T e τ = valuePath period T e ⟨0,le_rfl,hT⟩ +
      pathIntegralOperator T hT 0 τ.val g :=
    integral_equation_limit T hT (fun n => valuePath period T (u n)) f (valuePath period T e) g huval hf
      (fun n => integral_equation_of_hasDerivAt T hT (valuePath period T (u n)) (f n) (hd n))
  have hder := hasDerivAt_of_integral_equation T hT (valuePath period T e) g heq t ht
  change HasDerivAt (fun r => value period (extendPath T hT e r))
    (value period ((Dlow.coefficients period hq).apply (projIcc 0 T hT t) (e (projIcc 0 T hT t)))) t at hder
  rw [projIcc_of_mem hT ⟨ht.1.le,ht.2.le⟩] at hder
  exact hder

end EulerCorrectionLimitEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Lifting an actual continuous evolution equation through an injective bounded linear map. -/

noncomputable section

namespace EulerInjectivePathDerivative

open MeasureTheory Set EulerVolterraConvolution EulerIntegralPathLimit
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A bounded linear map commutes with the integral of an actual continuous time path. -/
theorem map_pathIntegral (L : E →L[ℝ] F) (T : ℝ) (hT : 0 ≤ T) (a b : ℝ)
    (f : C(Icc (0 : ℝ) T,E)) :
    L (pathIntegralOperator T hT a b f) =
      pathIntegralOperator T hT a b (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) := by
  exact (L.intervalIntegral_comp_comm ((extendPath_continuous T hT f).intervalIntegrable a b)).symm

/-- An evolution equation in the weaker space gives its exact integral equation in the stronger space when the embedding is injective and the proposed derivative is continuous there. -/
theorem integral_equation_of_injective_map (L : E →L[ℝ] F) (hL : Function.Injective L)
    (T : ℝ) (hT : 0 ≤ T) (u f : C(Icc (0 : ℝ) T,E))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => L (extendPath T hT u r))
      (L (extendPath T hT f t)) t) (t : Icc (0 : ℝ) T) :
    u t = u ⟨0,le_rfl,hT⟩ + pathIntegralOperator T hT 0 t.val f := by
  apply hL
  rw [L.map_add,map_pathIntegral L T hT 0 t.val f]
  exact integral_equation_of_hasDerivAt T hT (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) u)
    (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) hd t

/-- A continuous stronger-space right-hand side lifts a genuine derivative equation through an injective bounded embedding, without assuming the stronger derivative exists. -/
theorem hasDerivAt_of_injective_map (L : E →L[ℝ] F) (hL : Function.Injective L)
    (T : ℝ) (hT : 0 ≤ T) (u f : C(Icc (0 : ℝ) T,E))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => L (extendPath T hT u r))
      (L (extendPath T hT f t)) t) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT u) (extendPath T hT f t) t := by
  exact hasDerivAt_of_integral_equation T hT u f
    (integral_equation_of_injective_map L hL T hT u f hd) t ht

end EulerInjectivePathDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual finite-order Sobolev time regularity of the inviscid cylinder correction. -/

noncomputable section

namespace EulerInviscidSobolevEvolution

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerQuadraticSource EulerQuadraticSourceLimit
  EulerVolterraConvolution EulerInjectivePathDerivative EulerSobolevCoefficientPressure
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited Sobolev group structure used for the stronger time equation. -/
local instance evolutionSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real Sobolev module used for the stronger time equation. -/
local instance evolutionSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- A genuine continuous quadratic Sobolev source upgrades the actual L² evolution to an Hq time derivative of the truncated H(q+1) path. -/
theorem sobolev_hasDerivAt {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (A : Coefficients (Icc (0 : ℝ) T) (SobolevSpace period (q+1)) (SobolevSpace period q))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hd : ∀ t (ht : t ∈ Ioo 0 T), HasDerivAt (fun r => value period (extendPath T hT e r))
      (value period (A.apply ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩))) t)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => truncateOperator period q (extendPath T hT e r))
      (A.apply ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩)) t := by
  let u := (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) e
  let f := sourcePath A e
  have hweak : ∀ r ∈ Ioo 0 T,
      HasDerivAt (fun s => valueOperator period q (extendPath T hT u s))
        (valueOperator period q (extendPath T hT f r)) r := by
    intro r hr
    change HasDerivAt (fun s => value period (extendPath T hT e s))
      (value period (A.apply (projIcc 0 T hT r) (e (projIcc 0 T hT r)))) r
    simpa only [projIcc_of_mem hT ⟨hr.1.le,hr.2.le⟩] using hd r hr
  have h := hasDerivAt_of_injective_map (valueOperator period q) (value_injective period)
    T hT u f hweak t ht
  change HasDerivAt (fun r => truncateOperator period q (extendPath T hT e r))
    (A.apply (projIcc 0 T hT t) (e (projIcc 0 T hT t))) t at h
  simpa only [projIcc_of_mem hT ⟨ht.1.le,ht.2.le⟩] using h

/-- The actual projected Sobolev source equals the literal non-pressure source and signed coercive pressure already before passing to L². -/
theorem CorrectionData.source_sobolev {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (e : SobolevSpace period (q+1)) :
    (D.coefficients period hq).apply t e = -D.rawSource period hq t e -
      coefficientSobolevOperator period (D.metric.jet t) (D.pressure period hq t e) := by
  apply value_injective period
  change value period ((D.coefficients period hq).apply t e) =
    -value period (D.rawSource period hq t e) -
      value period (coefficientSobolevOperator period (D.metric.jet t) (D.pressure period hq t e))
  rw [coefficientSobolevOperator_value]
  exact D.source_value period hq t e

/-- The actual correction equation has its literal signed-pressure time derivative in Hq whenever its continuous H(q+1) path satisfies the constructed L² equation. -/
theorem correction_sobolev_hasDerivAt {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hd : ∀ t (ht : t ∈ Ioo 0 T), HasDerivAt (fun r => value period (extendPath T hT e r))
      (value period ((D.coefficients period hq).apply ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩))) t)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => truncateOperator period q (extendPath T hT e r))
      (-D.rawSource period hq ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩) -
        coefficientSobolevOperator period (D.metric.jet ⟨t,ht.1.le,ht.2.le⟩)
          (D.pressure period hq ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩))) t := by
  simpa only [CorrectionData.source_sobolev] using
    sobolev_hasDerivAt period T hT (D.coefficients period hq) e hd t ht

end EulerInviscidSobolevEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-! Whole-interval inviscid correction retaining quantitative Gevrey bounds and its actual finite-Sobolev pressure equation. -/

noncomputable section

namespace EulerGlobalInviscidGevrey

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerGevreyMetricEstimate
  EulerQuadraticSource EulerPacketWeights EulerGevreyInviscidEnergyCompactness EulerCorrectionLimitEquation EulerVolterraConvolution
  EulerInviscidSobolevEvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Concrete Gevrey data construct an actual global inviscid correction, retaining both quantitative energy bounds at every surviving cutoff, with its literal signed-pressure derivative in Hq. -/
theorem exists_global_inviscid_gevrey_PDE {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
    (D : CorrectionData period ((q+1)+1) (Icc (0 : ℝ) S))
    (KG1 : ∀ t, CoefficientJet period standardDirection (q+1) (D.metric.coefficient t))
    (KL1 : ∀ t, CoefficientJet period standardDirection (q+1) (D.linear.coefficient t))
    (KQ1 : ∀ i t, CoefficientJet period standardDirection (q+1) ((D.quadratic i).coefficient t))
    (hG1 : Continuous (fun t => coefficientSobolevOperator period (KG1 t)))
    (hL1 : Continuous (fun t => coefficientSobolevOperator period (KL1 t)))
    (hQ1 : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ1 i t)))
    (KG0 : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL0 : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ0 : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG0 : Continuous (fun t => coefficientSobolevOperator period (KG0 t)))
    (hL0 : Continuous (fun t => coefficientSobolevOperator period (KL0 t)))
    (hQ0 : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ0 i t)))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N+6 ≤ (q+1)+1) (hNfull : (q+1)+1 ≤ N+6) (R : C(Icc (0 : ℝ) S,ℝ))
    (B : SpatialBudget period (hq.trans (Nat.le_succ q) |>.trans (Nat.le_succ (q+1))) D N R) (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(B.B0+Δ)*S ≤ ρ0/2) (hscale : ρ0*B.Rc ≤ 1)
    (hsmall : 2*B.residual*Real.exp (3*C*S) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(B.B0+Δ)*t.val)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    let Dlow := lowerData period (lowerData period D KG1 KL1 KQ1 hG1 hL1 hQ1)
      KG0 KL0 KQ0 hG0 hL0 hQ0
    ∃ e : C(Icc (0 : ℝ) S,SobolevSpace period (q+1)),
      e ⟨0,le_rfl,hS.le⟩=0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
      ‖e‖ ≤ metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N ∧
      (∀ (P : ℕ) (_ : P ≤ N) (hP : P+6 ≤ q+1) t,
        energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤
          2*B.residual*Real.exp (3*C*t.val) ∧
        energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤ Δ/2) ∧
      ∀ t (ht : t ∈ Ioo 0 S),
        HasDerivAt (fun r => truncateOperator period q (extendPath S hS.le e r))
          (-Dlow.rawSource period hq ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩) -
            coefficientSobolevOperator period (Dlow.metric.jet ⟨t,ht.1.le,ht.2.le⟩)
              (Dlow.pressure period hq ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩))) t := by
  obtain ⟨u,e,hu,hconv,hi,hd,hM,hE⟩ := exists_gevrey_inviscid_energy_limit period (q := q+1)
    (hq.trans (Nat.le_succ q)) S hS D KG1 KL1 KQ1 hG1 hL1 hQ1 hG
    N hN hNfull R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR hz
  refine ⟨e,hi,hd,hM,hE,?_⟩
  apply correction_sobolev_hasDerivAt period hq S hS.le
    (lowerData period (lowerData period D KG1 KL1 KQ1 hG1 hL1 hQ1)
      KG0 KL0 KQ0 hG0 hL0 hQ0) e
  exact correction_limit_equation period hq S hS.le (lowerData period D KG1 KL1 KQ1 hG1 hL1 hQ1)
    KG0 KL0 KQ0 hG0 hL0 hQ0 u e (metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N)
    (fun n => (hu n).2.2.2) hconv (fun n => (hu n).2.2.1)

end EulerGlobalInviscidGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal difference equation of two actual inviscid corrections. -/

noncomputable section

namespace EulerInviscidDifferencePDE

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCorrectionOperators
  EulerCorrectionDifferencePDE EulerVolterraConvolution

variable (period : ℝ) [Fact (0 < period)]

/-- Subtracting the actual inviscid correction equations gives the zero-viscosity difference equation. -/
theorem inviscid_difference_hasDerivAt {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T))
    (u v : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT u r))
        (value period ((D.coefficients period hq).apply ⟨t,ht.1.le,ht.2.le⟩ (u ⟨t,ht.1.le,ht.2.le⟩))) t)
    (hv : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT v r))
        (value period ((D.coefficients period hq).apply ⟨t,ht.1.le,ht.2.le⟩ (v ⟨t,ht.1.le,ht.2.le⟩))) t)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (extendPath T hT u r)-value period (extendPath T hT v r))
      (differenceRhs period D hq 0 0 ⟨t,ht.1.le,ht.2.le⟩ (u ⟨t,ht.1.le,ht.2.le⟩) (v ⟨t,ht.1.le,ht.2.le⟩)) t := by
  have hd := (hu t ht).sub (hv t ht)
  rw [D.source_value period hq,D.source_value period hq] at hd
  apply hd.congr_deriv
  have he := differenceRhs_eq_sub period D hq 0 0 ⟨t,ht.1.le,ht.2.le⟩
    (u ⟨t,ht.1.le,ht.2.le⟩) (v ⟨t,ht.1.le,ht.2.le⟩)
  simpa only [zero_smul,zero_sub] using he.symm

end EulerInviscidDifferencePDE
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniqueness of the actual finite-order inviscid correction equation. -/

noncomputable section

namespace EulerInviscidCorrectionUniqueness

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerCylinderSobolevSpace EulerCorrectionOperators EulerQuadraticSource EulerVolterraConvolution
  EulerSobolevHeat EulerCorrectionDifferencePDE EulerCorrectionDifferenceMetric EulerCorrectionStabilityConstants
  EulerCorrectionStabilityBudget EulerSquaredMetricStability EulerMetricEnergyEvolution EulerInviscidDifferencePDE
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The existing Sobolev normed-group instance for the actual viscosity comparison. -/
local instance comparisonSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The existing real Sobolev module instance for the actual viscosity comparison. -/
local instance comparisonSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Actual inviscid corrections with equal initial data and the concrete metric/coefficient bounds are unique.
The squared energy inequality and the zero-difference conclusion are derived from their actual equations. -/
theorem inviscid_correction_unique {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T)) (B : StabilityBudget period hT D)
    (u v : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hi : u ⟨0,le_rfl,hT⟩ = v ⟨0,le_rfl,hT⟩)
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT u r))
        (value period ((D.coefficients period hq).apply ⟨t,ht.1.le,ht.2.le⟩ (u ⟨t,ht.1.le,ht.2.le⟩))) t)
    (hv : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT v r))
        (value period ((D.coefficients period hq).apply ⟨t,ht.1.le,ht.2.le⟩ (v ⟨t,ht.1.le,ht.2.le⟩))) t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ t, value period (u t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hvd : ∀ t, value period (v t) ∈ divergenceFreeSpace period D.κ D.direction) : u = v := by
  let R := max ‖u‖ ‖v‖
  have huR : ‖u‖ ≤ R := le_max_left _ _
  have hvR : ‖v‖ ≤ R := le_max_right _ _
  let K := fun s : ℝ => (B.metric (projIcc 0 T hT s)).operator
  let e := fun s : ℝ => value period (extendPath T hT u s)-value period (extendPath T hT v s)
  let E := fun s : ℝ => ⟪K s (e s),e s⟫_ℝ
  have hR : 0 ≤ R := (norm_nonneg u).trans huR
  have hKc : Continuous K := B.continuous.comp continuous_projIcc
  have hec : Continuous e := ((valueOperator period (q+1)).continuous.comp (extendPath_continuous T hT u)).sub
    ((valueOperator period (q+1)).continuous.comp (extendPath_continuous T hT v))
  have hEc : Continuous E := (hKc.clm_apply hec).inner (𝕜 := ℝ) hec
  have hKv (t : Icc (0 : ℝ) T) : K t.val=(B.metric t).operator := by
    simp only [K,projIcc_of_mem hT t.property]
  have hev (t : Icc (0 : ℝ) T) : e t.val=value period (u t-v t) := by
    change value period (u (projIcc 0 T hT t.val))-value period (v (projIcc 0 T hT t.val))=_
    rw [projIcc_of_mem hT t.property]
    rfl
  have hzero : E 0 ≤ 0 := by
    have he0 : e 0=0 := by rw [hev ⟨0,le_rfl,hT⟩,hi,sub_self]; rfl
    simp only [E,he0,map_zero,inner_zero_left,le_refl]
  have hder (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt E (deriv E t) t := by
    let τ : Icc (0 : ℝ) T := ⟨t,ht.1.le,ht.2.le⟩
    have he' := inviscid_difference_hasDerivAt period hq T hT D u v hu hv t ht
    have hs : ∀ a b, ⟪K t a,b⟫_ℝ=⟪a,K t b⟫_ℝ := by
      rw [hKv τ]
      exact coefficientOperator_inner_swap (B.metric τ).coefficient (B.metric τ).measurable
        (B.metric τ).bound (B.metric τ).norm_bound (B.symmetric τ)
    have hd := metric_energy_hasDerivAt K e t (extendPath T hT B.derivative t)
      (differenceRhs period D hq 0 0 τ (u τ) (v τ)) (B.hasDeriv t ht) he' hs
    exact hd.differentiableAt.hasDerivAt
  have hineq (t : ℝ) (ht : t ∈ Ioo 0 T) :
      deriv E t ≤ B.growth period R*E t+0 := by
    let τ : Icc (0 : ℝ) T := ⟨t,ht.1.le,ht.2.le⟩
    have hd := inviscid_difference_hasDerivAt period hq T hT D u v hu hv t ht
    have htime : ‖extendPath T hT B.derivative t‖ ≤ B.time := by
      change ‖B.derivative (projIcc 0 T hT t)‖ ≤ _
      exact B.time_le _
    have hb := difference_metric_deriv_bound period D hq τ (u τ) (v τ) (B.metric τ) K e t 0 0
      B.c B.bound B.first B.time B.linear B.quadratic ‖D.approximation‖ R (extendPath T hT B.derivative t)
      B.c_pos (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) (hKv τ) (hev τ) (B.hasDeriv t ht) hd (B.bound_le τ) (B.first_le τ) htime
      (B.linear_le τ) (B.quadratic_le τ) (D.approximation.norm_coe_le_norm τ)
      ((u.norm_coe_le_norm τ).trans huR) ((v.norm_coe_le_norm τ).trans hvR)
      (B.symmetric τ) (B.coercive τ) (B.inverse τ) (hz τ) (hud τ) (hvd τ)
    simpa only [E,StabilityBudget.growth,sub_self,abs_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using hb
  have hbound := linear_growth_bound E (deriv E) (B.growth period R)
    0 T (B.growth_nonneg period R hR) (le_refl 0) hT hEc.continuousOn hzero hder hineq
  apply ContinuousMap.ext
  intro t
  have hc : B.c^2*‖value period (u t-v t)‖^2 ≤ E t.val := by
    change _ ≤ ⟪K t.val (e t.val),e t.val⟫_ℝ
    rw [hKv t,hev t]
    exact coefficientOperator_coercive (B.metric t).coefficient (B.metric t).measurable
      (B.metric t).bound (B.metric t).norm_bound (B.c^2) (B.coercive t) _
  have heB : E t.val ≤ 0 := by
    simpa only [zero_mul] using hbound t.val t.property
  have hn : ‖value period (u t-v t)‖ = 0 := by
    have hcpos := sq_pos_of_pos B.c_pos
    have hsq : ‖value period (u t-v t)‖^2 ≤ 0 :=
      (mul_le_mul_iff_right₀ hcpos).mp (by simpa only [mul_zero] using hc.trans heB)
    exact (sq_nonpos_iff _).mp hsq
  apply value_injective period
  exact sub_eq_zero.mp (show value period (u t)-value period (v t)=0 from norm_eq_zero.mp hn)

end EulerInviscidCorrectionUniqueness
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual inviscid corrections agree across compatible Sobolev levels. -/

noncomputable section

namespace EulerInviscidCorrectionRestriction

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionSourceRestriction EulerQuadraticSource EulerVolterraConvolution
  EulerCorrectionStabilityBudget EulerInviscidCorrectionUniqueness

variable (period : ℝ) [Fact (0 < period)]

/-- The literal inviscid equation is preserved by lowering the actual Sobolev order. -/
theorem inviscid_equation_restrict {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (u : C(Icc (0 : ℝ) T,SobolevSpace period ((q+1)+1)))
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT u r))
        (value period ((D.coefficients period (by omega : 6 ≤ q+1)).apply
          ⟨t,ht.1.le,ht.2.le⟩ (u ⟨t,ht.1.le,ht.2.le⟩))) t)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (extendPath T hT
      ((truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u) r))
      (value period (((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply
        ⟨t,ht.1.le,ht.2.le⟩ (truncateOperator period (q+1) (u ⟨t,ht.1.le,ht.2.le⟩)))) t := by
  have hs := congrArg (value period (q := q))
    (truncate_source period hq D KG KL KQ hG hL hQ ⟨t,ht.1.le,ht.2.le⟩ (u ⟨t,ht.1.le,ht.2.le⟩))
  rw [value_truncateOperator] at hs
  exact (hu t ht).congr_deriv hs

end EulerInviscidCorrectionRestriction
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual inviscid corrections agree across compatible Sobolev levels. -/

noncomputable section

namespace EulerInviscidCorrectionCompatibility

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionSourceRestriction EulerQuadraticSource EulerVolterraConvolution
  EulerCorrectionStabilityBudget EulerInviscidCorrectionUniqueness

variable (period : ℝ) [Fact (0 < period)]

/-- Actual inviscid corrections constructed at neighboring Sobolev orders coincide after restriction. -/
theorem inviscid_corrections_compatible {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (u : C(Icc (0 : ℝ) T,SobolevSpace period ((q+1)+1)))
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT u r))
        (value period ((D.coefficients period (by omega : 6 ≤ q+1)).apply
          ⟨t,ht.1.le,ht.2.le⟩ (u ⟨t,ht.1.le,ht.2.le⟩))) t)
    (B : StabilityBudget period hT (lowerData period D KG KL KQ hG hL hQ))
    (v : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hv : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT v r))
        (value period (((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply
          ⟨t,ht.1.le,ht.2.le⟩ (v ⟨t,ht.1.le,ht.2.le⟩))) t)
    (hi : truncateOperator period (q+1) (u ⟨0,le_rfl,hT⟩) = v ⟨0,le_rfl,hT⟩)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ t, value period (u t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hvd : ∀ t, value period (v t) ∈ divergenceFreeSpace period D.κ D.direction) :
    (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u = v := by
  let w := (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u
  apply inviscid_correction_unique period hq T hT (lowerData period D KG KL KQ hG hL hQ) B w v hi
  · exact EulerInviscidCorrectionRestriction.inviscid_equation_restrict period hq T hT D KG KL KQ hG hL hQ u hu
  · exact hv
  · exact hz
  · exact hud
  · exact hvd

end EulerInviscidCorrectionCompatibility
end
end EulerChunkUnit

section EulerChunkUnit

/-! Coherent prescribed cylinder data at every finite Sobolev order. -/

noncomputable section

namespace EulerAllOrderCorrectionData

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure
  EulerCorrectionLowerData EulerCorrectionEnergyData
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A single actual coefficient field with genuine derivative jets and continuous multiplier action at every finite order. -/
structure CoefficientTower (T : ℝ) where
  /-- The actual smooth bounded coefficient at each time. -/
  coefficient : Icc (0 : ℝ) T → SmoothCoefficient period
  /-- Genuine strong derivative jets of this same coefficient. -/
  jet : ∀ q t, CoefficientJet period standardDirection q (coefficient t)
  /-- Actual multiplier continuity at every finite Sobolev order. -/
  continuous : ∀ q, Continuous (fun t => coefficientSobolevOperator period (jet q t))

/-- A single prescribed L² path realized by actual continuous Sobolev paths at every order. -/
structure FieldTower (T : ℝ) where
  /-- The common actual L² field path. -/
  field : C(Icc (0 : ℝ) T,LiftL2 period)
  /-- Actual finite-order Sobolev realizations of that field. -/
  realization : ∀ q, C(Icc (0 : ℝ) T,SobolevSpace period q)
  /-- Each realization represents exactly the prescribed field. -/
  value_eq : ∀ q t, value period (realization q t)=field t

/-- Coherence of prescribed Sobolev realizations follows from genuine derivative uniqueness. -/
theorem FieldTower.truncate {T : ℝ} (f : FieldTower period T) (q : ℕ) :
    (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) (f.realization (q+1)) =
      f.realization q := by
  apply ContinuousMap.ext
  intro t
  apply value_injective period
  change value period (truncateOperator period q (f.realization (q+1) t))=value period (f.realization q t)
  rw [value_truncateOperator,f.value_eq,f.value_eq]

/-- Actual all-order prescribed coefficient, approximation and residual data; no correction solution or energy estimate is contained here. -/
structure Data (T : ℝ) where
  /-- The fixed spatial scale in the lifted derivative. -/
  κ : ℝ
  /-- The fixed angular direction. -/
  direction : Vector3
  /-- The actual scale bound used by transport. -/
  scale_bound : |κ| ≤ 1
  /-- The actual direction bound used by transport. -/
  direction_bound : ‖direction‖ ≤ 1
  /-- The actual pressure coefficient and all its derivative jets. -/
  metric : CoefficientTower period T
  /-- The coefficient is continuous as an actual L² multiplier. -/
  metric_continuous : Continuous (fun t => (metric.coefficient t).operator)
  /-- The actual positive coercivity constant. -/
  coercivity : ℝ
  /-- Strict positivity of that constant. -/
  coercivity_pos : 0 < coercivity
  /-- Pointwise coercivity of the actual coefficient. -/
  metric_pos : ∀ t x v, coercivity*‖v‖^2 ≤ inner ℝ ((metric.coefficient t).coefficient x v) v
  /-- The actual order-zero linear coefficient. -/
  linear : CoefficientTower period T
  /-- The three actual order-zero quadratic coefficients. -/
  quadratic : Fin 3 → CoefficientTower period T
  /-- The prescribed approximate solution, with all actual Sobolev realizations. -/
  approximation : FieldTower period T
  /-- The prescribed residual, with all actual Sobolev realizations. -/
  residual : FieldTower period T

/-- The literal finite-order correction data extracted from a coherent prescribed tower. -/
def Data.atOrder {T : ℝ} (A : Data period T) (q : ℕ) : CorrectionData period q (Icc (0 : ℝ) T) where
  κ := A.κ
  direction := A.direction
  scale_bound := A.scale_bound
  direction_bound := A.direction_bound
  metric := ⟨A.metric.coefficient,A.metric.jet q,A.metric.continuous q⟩
  coercivity := A.coercivity
  coercivity_pos := A.coercivity_pos
  metric_pos := A.metric_pos
  linear := ⟨A.linear.coefficient,A.linear.jet q,A.linear.continuous q⟩
  quadratic i := ⟨(A.quadratic i).coefficient,(A.quadratic i).jet q,(A.quadratic i).continuous q⟩
  approximation := A.approximation.realization (q+1)
  residual := A.residual.realization q

/-- Lowering the actual prescribed data gives exactly the next member of the same tower. -/
theorem Data.lower_atOrder {T : ℝ} (A : Data period T) (q : ℕ) :
    lowerData period (A.atOrder period (q+1)) (A.metric.jet q) (A.linear.jet q)
      (fun i => (A.quadratic i).jet q) (A.metric.continuous q) (A.linear.continuous q)
      (fun i => (A.quadratic i).continuous q) = A.atOrder period q := by
  unfold lowerData Data.atOrder
  congr 1
  · exact A.approximation.truncate period (q+1)
  · exact A.residual.truncate period q

/-- A single actual inverse-metric budget applies to every finite realization of the same coefficient field. -/
def Data.metricBudget {T : ℝ} (A : Data period T) (hT : 0 ≤ T)
    (K : MetricBudget period T hT (A.atOrder period 1)) (q : ℕ) :
    MetricBudget period T hT (A.atOrder period (q+1)) where
  metric := K.metric
  continuous := K.continuous
  derivative := K.derivative
  hasDeriv := K.hasDeriv
  c := K.c
  c_pos := K.c_pos
  symmetric := K.symmetric
  coercive := K.coercive
  inverse := K.inverse
  bound := K.bound
  first := K.first
  time := K.time
  bound_nonneg := K.bound_nonneg
  first_nonneg := K.first_nonneg
  time_nonneg := K.time_nonneg
  bound_le := K.bound_le
  first_le := K.first_le
  time_le := K.time_le

end EulerAllOrderCorrectionData
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact repeated restriction of coherent prescribed coefficient and field data. -/

noncomputable section

namespace EulerAllOrderCorrectionData

open Set EulerCorrectionLowerData EulerCylinderSobolevSpace

variable (period : ℝ) [Fact (0 < period)]

/-- Two genuine lower-data operations return precisely the prescribed lower-order data, including the approximation and residual paths. -/
theorem Data.lower_twice {T : ℝ} (A : Data period T) (q : ℕ) :
    lowerData period
      (lowerData period (A.atOrder period ((q+1)+1)) (A.metric.jet (q+1)) (A.linear.jet (q+1))
        (fun i => (A.quadratic i).jet (q+1)) (A.metric.continuous (q+1))
        (A.linear.continuous (q+1)) (fun i => (A.quadratic i).continuous (q+1)))
      (A.metric.jet q) (A.linear.jet q) (fun i => (A.quadratic i).jet q)
      (A.metric.continuous q) (A.linear.continuous q) (fun i => (A.quadratic i).continuous q) =
        A.atOrder period q := by
  unfold lowerData Data.atOrder
  congr 1
  · rw [A.approximation.truncate period ((q+1)+1),A.approximation.truncate period (q+1)]
  · rw [A.residual.truncate period (q+1),A.residual.truncate period q]

end EulerAllOrderCorrectionData
end
end EulerChunkUnit

section EulerChunkUnit

/-! Concrete uniform Gevrey budgets for one coherent family of prescribed data. -/

noncomputable section

namespace EulerAllOrderCorrectionBudget

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerCorrectionOperators EulerCorrectionEnergyData EulerCorrectionEnergyMajorants
  EulerAllOrderCorrectionData EulerGevreyMetricEstimate EulerGlobalInviscidGevrey
  EulerCorrectionLowerData EulerVolterraConvolution EulerInviscidSobolevEvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Actual all-order data budgets with common radius, error size and time interval; these are coefficient/background/residual inequalities, not solution or energy hypotheses. -/
structure Budget {T : ℝ} (hT : 0 < T) (A : Data period T) where
  /-- The common actual inverse metric and its genuine time derivative. -/
  metric : MetricBudget period T hT.le (A.atOrder period 1)
  /-- The common positive shrinking-radius path. -/
  radius : C(Icc (0 : ℝ) T,ℝ)
  /-- The common scalar growth coefficient. -/
  constant : ℝ
  /-- The common desired error size. -/
  delta : ℝ
  /-- The common initial radius. -/
  initialRadius : ℝ
  /-- Genuine coefficient, background and residual bounds at each finite construction cutoff. -/
  spatial : ∀ q (hq : 6 ≤ q), SpatialBudget period (hq.trans (by omega : q ≤ (q+1)+1))
    (A.atOrder period ((q+1)+1)) (q-4) radius
  /-- The fixed scalar dominates each proved nonlinear energy constant. -/
  constant_bound : ∀ q hq, combinedConstant period (spatial q hq)
    (A.metricBudget period hT.le metric (q+1)) ≤ constant
  /-- Strictly positive target error size. -/
  delta_pos : 0 < delta
  /-- The target error is at most one. -/
  delta_le_one : delta ≤ 1
  /-- Strictly positive initial radius. -/
  radius_pos : 0 < initialRadius
  /-- Every construction retains half the common initial radius. -/
  decay : ∀ q hq, 2*constant*((spatial q hq).B0+delta)*T ≤ initialRadius/2
  /-- The coefficient scale fits the common initial radius. -/
  scale : ∀ q hq, initialRadius*(spatial q hq).Rc ≤ 1
  /-- The actual residual budgets beat the genuine Gronwall factor. -/
  small : ∀ q hq, 2*(spatial q hq).residual*Real.exp (3*constant*T) ≤ delta/2
  /-- Every finite construction uses the same actual shrinking radius. -/
  radius_eq : ∀ q hq t, radius t=initialRadius-2*constant*((spatial q hq).B0+delta)*t.val
  /-- The prescribed approximate field is genuinely lifted divergence-free. -/
  divergence : ∀ t, A.approximation.field t ∈ divergenceFreeSpace period A.κ A.direction

/-- The concrete all-order budgets construct an actual finite-order inviscid correction, with retained Gevrey energy and its actual equation. -/
theorem finite_exists {T : ℝ} (hT : 0 < T) (A : Data period T) (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) :
    ∃ e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)),
      e ⟨0,le_rfl,hT.le⟩=0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period A.κ A.direction) ∧
      (∀ (P : ℕ) (_ : P ≤ q-4) (hP : P+6 ≤ q+1) t,
        energyNorm period P hP (B.radius t) (B.metric.operatorPath period t) (e t) ≤ B.delta/2) ∧
      ∀ t (ht : t ∈ Ioo 0 T), HasDerivAt (fun r => value period (extendPath T hT.le e r))
        (value period (((A.atOrder period q).coefficients period hq).apply
          ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩))) t := by
  have h := exists_global_inviscid_gevrey_PDE period hq T hT (A.atOrder period ((q+1)+1))
    (A.metric.jet (q+1)) (A.linear.jet (q+1)) (fun i => (A.quadratic i).jet (q+1))
    (A.metric.continuous (q+1)) (A.linear.continuous (q+1)) (fun i => (A.quadratic i).continuous (q+1))
    (A.metric.jet q) (A.linear.jet q) (fun i => (A.quadratic i).jet q)
    (A.metric.continuous q) (A.linear.continuous q) (fun i => (A.quadratic i).continuous q)
    A.metric_continuous (q-4) (by omega) (by omega) B.radius (B.spatial q hq)
    (A.metricBudget period hT.le B.metric (q+1)) B.constant B.delta B.initialRadius
    (B.constant_bound q hq) B.delta_pos B.delta_le_one B.radius_pos (B.decay q hq)
    (B.scale q hq) (B.small q hq) (B.radius_eq q hq)
    (fun t => by simpa only [Data.atOrder,A.approximation.value_eq] using B.divergence t)
  rw [A.lower_twice period q] at h
  obtain ⟨e,hi,hd,_,he,hp⟩ := h
  refine ⟨e,hi,hd,(fun P hP hPq t => (he P hP hPq t).2),?_⟩
  intro t ht
  have hs := hp t ht
  rw [← CorrectionData.source_sobolev] at hs
  exact (valueOperator period q).hasFDerivAt.comp_hasDerivAt t hs

end EulerAllOrderCorrectionBudget
end
end EulerChunkUnit


