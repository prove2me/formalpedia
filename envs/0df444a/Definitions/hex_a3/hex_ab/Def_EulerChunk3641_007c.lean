-- Prove2me | Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
-- name    : EulerChunk3641_007c
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T04:13:50.345514+00:00
-- url     : https://prove2.me/theorems/a3ab5960-077e-5ae7-ae55-3f799227196f
-- title:
--   Euler blowup chunk 007c (#3641)
-- statement:
--   Chunk 007c of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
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

import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
section EulerChunkUnit

/-! Drift-aware version: A genuine uniformly bounded viscous approximation family with a uniformly vanishing PDE viscosity term. -/

noncomputable section

namespace EulerDriftViscousCorrectionFamily

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerGevreyMetricEstimate
  EulerQuadraticSource EulerPacketWeights EulerDriftGlobalGevreyCorrection EulerViscosityDefect
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual finite-cutoff correction has a viscosity approximation sequence with uniform energy control and a uniformly vanishing literal viscous term.
This theorem does not assert convergence of the nonlinear solution sequence itself. -/
theorem exists_viscous_correction_family {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N+6 ≤ q+1) (hNfull : q+1 ≤ N+6) (R : C(Icc (0 : ℝ) S,ℝ))
    (B : EulerDriftCorrectionBudget.Budget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(B.drift+Δ)*S ≤ ρ0/2) (hscale : ρ0*B.full.Rc ≤ 1)
    (hsmall : 2*B.full.residual*Real.exp (3*C*S) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(B.drift+Δ)*t.val)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ e : ℕ → C(Icc (0 : ℝ) S,SobolevSpace period (q+1)),
      (∀ n, (e n) ⟨0,le_rfl,hS.le⟩ = 0 ∧
        (∀ t, value period (e n t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
        (∀ t, e n t = quadraticDuhamel period (viscositySequence n) (viscositySequence_pos n) hS.le le_rfl
          ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 (e n) t) ∧
        (∀ t, energyNorm period N hN (R t) (K.operatorPath period t) (e n t)
            ≤ 2*B.full.residual*Real.exp (3*C*t.val) ∧
          energyNorm period N hN (R t) (K.operatorPath period t) (e n t) ≤ Δ/2) ∧
        ‖e n‖ ≤ metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N) ∧
      Filter.Tendsto (fun n => viscousDefect period (by omega : 2 ≤ q+1) (viscositySequence n) S (e n))
        Filter.atTop (𝓝 0) := by
  have h := fun n => EulerDriftGlobalGevreyCorrection.exists_global_gevrey_correction period hq S hS D KG KL KQ hGq hLq hQq hG
    N hN hNfull R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR
    (viscositySequence n) (viscositySequence_pos n) (viscositySequence_le_one n) hz
  choose e hi hd hm he hb using h
  refine ⟨e,fun n => ⟨hi n,hd n,hm n,he n,hb n⟩,?_⟩
  exact viscousDefect_tendsto_zero period (by omega : 2 ≤ q+1) S
    (metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N) e hb

end EulerDriftViscousCorrectionFamily
end
end EulerChunkUnit

section EulerChunkUnit

/-! Drift-aware version: Actual strong inviscid compactness retaining the quantitative Gevrey metric energies. -/

noncomputable section

namespace EulerDriftGevreyInviscidEnergyCompactness

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerGevreyMetricEstimate
  EulerQuadraticSource EulerPacketWeights EulerViscosityDefect EulerDriftViscousCorrectionFamily
  EulerGevreyStabilityBudget EulerViscosityCauchy EulerSobolevCauchyInterpolation EulerSobolevPathLimits EulerCorrectionFamilyCompactness EulerGevreyFamilyCompactness EulerGevreyEnergyPathLimit
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited Sobolev normed-group instance for compactness. -/
local instance energyCompactnessSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real Sobolev module instance for compactness. -/
local instance energyCompactnessSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual Gevrey correction construction produces its strong inviscid limit with both quantitative energy bounds at every retained cutoff.
No convergence, compactness, energy inequality, or comparison estimate is supplied as a hypothesis. -/
theorem exists_gevrey_inviscid_energy_limit {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N+6 ≤ q+1) (hNfull : q+1 ≤ N+6) (R : C(Icc (0 : ℝ) S,ℝ))
    (B : EulerDriftCorrectionBudget.Budget period (hq.trans (Nat.le_succ q)) D N R) (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(B.drift+Δ)*S ≤ ρ0/2) (hscale : ρ0*B.full.Rc ≤ 1)
    (hsmall : 2*B.full.residual*Real.exp (3*C*S) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(B.drift+Δ)*t.val)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ u : ℕ → C(Icc (0 : ℝ) S,SobolevSpace period (q+1)),
      ∃ e : C(Icc (0 : ℝ) S,SobolevSpace period q),
        (∀ n, u n ⟨0,le_rfl,hS.le⟩ = 0 ∧
          (∀ t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
          (∀ t, u n t = quadraticDuhamel period (viscositySequence n) (viscositySequence_pos n) hS.le le_rfl
            ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 (u n) t) ∧
          ‖u n‖ ≤ metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N) ∧
        Filter.Tendsto (fun n => (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) S) (u n))
          Filter.atTop (𝓝 e) ∧
        e ⟨0,le_rfl,hS.le⟩ = 0 ∧
        (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
        ‖e‖ ≤ metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N ∧
        ∀ (P : ℕ) (_ : P ≤ N) (hP : P+6 ≤ q) t,
          energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤
            2*B.full.residual*Real.exp (3*C*t.val) ∧
          energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤ Δ/2 := by
  obtain ⟨u,hu,hdefect⟩ := EulerDriftViscousCorrectionFamily.exists_viscous_correction_family period (q := q) hq S hS D KG KL KQ hGq hLq hQq hG
    N hN hNfull R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR hz
  refine ⟨u,?_⟩
  let M := metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N
  have huM (n : ℕ) : ‖u n‖ ≤ M := (hu n).2.2.2.2
  have hiFamily : ∀ n, u n ⟨0,le_rfl,hS.le⟩ = 0 := fun n => (hu n).1
  have hdFamily : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction :=
    fun n => (hu n).2.1
  have hmFamily : ∀ n t, u n t = quadraticDuhamel period (viscositySequence n) (viscositySequence_pos n) hS.le le_rfl
      ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 (u n) t :=
    fun n => (hu n).2.2.1
  have heFamily : ∀ n t, energyNorm period N hN (R t) (K.operatorPath period t) (u n t)
      ≤ 2*B.full.residual*Real.exp (3*C*t.val) ∧
      energyNorm period N hN (R t) (K.operatorPath period t) (u n t) ≤ Δ/2 :=
    fun n => (hu n).2.2.2.1
  clear hu hdefect hG hNfull hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR
  have hvc : CauchySeq viscositySequence := viscositySequence_tendsto.cauchySeq
  have hlim := exists_limit_of_gevrey_family period (q := q) hq S hS.le D KG KL KQ hGq hLq hQq N R B.full K
    viscositySequence viscositySequence_pos viscositySequence_le_one hvc
  apply Exists.imp (fun e he => ?_) (hlim u M huM hiFamily hmFamily hz hdFamily)
  refine ⟨(fun n => ⟨hiFamily n,hdFamily n,hmFamily n,huM n⟩),
    he.1,he.2.1,he.2.2.1,he.2.2.2,?_⟩
  intro P hPN hP t
  have hconv : Filter.Tendsto (fun n =>
      (restrictOperator period (Nat.le_succ q)).compLeftContinuous ℝ (Icc (0 : ℝ) S) (u n))
      Filter.atTop (𝓝 e) := by
    simpa only [restrict_eq_truncate] using he.1
  exact ⟨energyNorm_path_limit_bound period (Nat.le_succ q) hN S R B.full.radius_pos
      (K.operatorPath period) u e hconv (fun τ => 2*B.full.residual*Real.exp (3*C*τ.val))
      (fun n τ => (heFamily n τ).1) P hPN hP t,
    energyNorm_path_limit_bound period (Nat.le_succ q) hN S R B.full.radius_pos
      (K.operatorPath period) u e hconv (fun _ => Δ/2)
      (fun n τ => (heFamily n τ).2) P hPN hP t⟩

end EulerDriftGevreyInviscidEnergyCompactness
end
end EulerChunkUnit

section EulerChunkUnit

/-! Drift-aware version: Whole-interval inviscid correction retaining quantitative Gevrey bounds and its actual finite-Sobolev pressure equation. -/

noncomputable section

namespace EulerDriftGlobalInviscidGevrey

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerGevreyMetricEstimate
  EulerQuadraticSource EulerPacketWeights EulerDriftGevreyInviscidEnergyCompactness EulerCorrectionLimitEquation EulerVolterraConvolution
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
    (B : EulerDriftCorrectionBudget.Budget period (hq.trans (Nat.le_succ q) |>.trans (Nat.le_succ (q+1))) D N R) (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(B.drift+Δ)*S ≤ ρ0/2) (hscale : ρ0*B.full.Rc ≤ 1)
    (hsmall : 2*B.full.residual*Real.exp (3*C*S) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(B.drift+Δ)*t.val)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    let Dlow := lowerData period (lowerData period D KG1 KL1 KQ1 hG1 hL1 hQ1)
      KG0 KL0 KQ0 hG0 hL0 hQ0
    ∃ e : C(Icc (0 : ℝ) S,SobolevSpace period (q+1)),
      e ⟨0,le_rfl,hS.le⟩=0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
      ‖e‖ ≤ metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N ∧
      (∀ (P : ℕ) (_ : P ≤ N) (hP : P+6 ≤ q+1) t,
        energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤
          2*B.full.residual*Real.exp (3*C*t.val) ∧
        energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤ Δ/2) ∧
      ∀ t (ht : t ∈ Ioo 0 S),
        HasDerivAt (fun r => truncateOperator period q (extendPath S hS.le e r))
          (-Dlow.rawSource period hq ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩) -
            coefficientSobolevOperator period (Dlow.metric.jet ⟨t,ht.1.le,ht.2.le⟩)
              (Dlow.pressure period hq ⟨t,ht.1.le,ht.2.le⟩ (e ⟨t,ht.1.le,ht.2.le⟩))) t := by
  obtain ⟨u,e,hu,hconv,hi,hd,hM,hE⟩ := EulerDriftGevreyInviscidEnergyCompactness.exists_gevrey_inviscid_energy_limit period (q := q+1)
    (hq.trans (Nat.le_succ q)) S hS D KG1 KL1 KQ1 hG1 hL1 hQ1 hG
    N hN hNfull R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR hz
  refine ⟨e,hi,hd,hM,hE,?_⟩
  apply correction_sobolev_hasDerivAt period hq S hS.le
    (lowerData period (lowerData period D KG1 KL1 KQ1 hG1 hL1 hQ1)
      KG0 KL0 KQ0 hG0 hL0 hQ0) e
  exact correction_limit_equation period hq S hS.le (lowerData period D KG1 KL1 KQ1 hG1 hL1 hQ1)
    KG0 KL0 KQ0 hG0 hL0 hQ0 u e (metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N)
    (fun n => (hu n).2.2.2) hconv (fun n => (hu n).2.2.1)

end EulerDriftGlobalInviscidGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual finite inviscid corrections constructed from the all-order drift-aware input budget. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionEnergyData EulerCorrectionEnergyMajorants
  EulerAllOrderCorrectionData EulerCorrectionAssembly EulerGevreyMetricEstimate
  EulerDriftGlobalInviscidGevrey EulerVolterraConvolution EulerInviscidSobolevEvolution

variable (period : ℝ) [Fact (0 < period)]

/-- Genuine drift-aware input budgets construct an actual finite-order inviscid correction with quantitative retained Gevrey energy.
Finite existence, an energy inequality and convergence are conclusions of the imported actual construction, not hypotheses here. -/
theorem finite_exists {T : ℝ} (hT : 0 < T) (A : Data period T) (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) :
    ∃ e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)),
      e ⟨0, le_rfl, hT.le⟩ = 0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period A.κ A.direction) ∧
      (∀ (P : ℕ) (_ : P ≤ q-4) (hP : P+6 ≤ q+1) t,
        energyNorm period P hP (B.radius t) (B.metric.operatorPath period t) (e t) ≤
          2*(B.spatial q hq).full.residual*Real.exp (3*B.growthCoefficient*t.val) ∧
        energyNorm period P hP (B.radius t) (B.metric.operatorPath period t) (e t) ≤ B.delta/2) ∧
      ∀ t (ht : t ∈ Ioo 0 T), HasDerivAt (fun r => value period (extendPath T hT.le e r))
        (value period (((A.atOrder period q).coefficients period hq).apply
          ⟨t, ht.1.le, ht.2.le⟩ (e ⟨t, ht.1.le, ht.2.le⟩))) t := by
  have h := exists_global_inviscid_gevrey_PDE period hq T hT (A.atOrder period ((q+1)+1))
    (A.metric.jet (q+1)) (A.linear.jet (q+1)) (fun i => (A.quadratic i).jet (q+1))
    (A.metric.continuous (q+1)) (A.linear.continuous (q+1)) (fun i => (A.quadratic i).continuous (q+1))
    (A.metric.jet q) (A.linear.jet q) (fun i => (A.quadratic i).jet q)
    (A.metric.continuous q) (A.linear.continuous q) (fun i => (A.quadratic i).continuous q)
    A.metric_continuous (q-4) (by omega) (by omega) B.radius (B.spatial q hq)
    (A.metricBudget period hT.le B.metric (q+1)) B.growthCoefficient B.delta B.initialRadius
    (B.growth_bound q hq) B.delta_pos B.delta_le_one B.radius_pos (B.decay q hq)
    (B.scale q hq) (B.small q hq) (B.radius_eq q hq)
    (fun t => by simpa only [Data.atOrder, A.approximation.value_eq] using B.divergence t)
  rw [A.lower_twice period q] at h
  obtain ⟨e, hi, hd, _, he, hp⟩ := h
  refine ⟨e, hi, hd, he, ?_⟩
  intro t ht
  have hs := hp t ht
  rw [← CorrectionData.source_sobolev] at hs
  exact (valueOperator period q).hasFDerivAt.comp_hasDerivAt t hs

/-- The genuine finite solution chosen from the proved drift-aware construction. -/
def Budget.solution {T : ℝ} {hT : 0 < T} {A : Data period T} (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)) :=
  Classical.choose (finite_exists period hT A B q hq)

/-- The actual selected finite solutions retain both residual and target-error energy estimates. -/
theorem Budget.solution_energy {T : ℝ} {hT : 0 < T} {A : Data period T} (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (P : ℕ) (hPN : P ≤ q-4) (hP : P+6 ≤ q+1) (t : Icc (0 : ℝ) T) :
    energyNorm period P hP (B.radius t) (B.metric.operatorPath period t) (B.solution period q hq t) ≤
      2*(B.spatial q hq).full.residual*Real.exp (3*B.growthCoefficient*t.val) ∧
    energyNorm period P hP (B.radius t) (B.metric.operatorPath period t) (B.solution period q hq t) ≤ B.delta/2 :=
  (Classical.choose_spec (finite_exists period hT A B q hq)).2.2.1 P hPN hP t

/-- Actual drift-aware data construct the complete finite correction family; no finite-existence hypothesis is supplied. -/
def Budget.family {T : ℝ} {hT : 0 < T} {A : Data period T} (B : Budget period hT A) :
    FiniteFamily period hT A where
  solution := B.solution period
  initial q hq := (Classical.choose_spec (finite_exists period hT A B q hq)).1
  divergence q hq := (Classical.choose_spec (finite_exists period hT A B q hq)).2.1
  equation q hq := (Classical.choose_spec (finite_exists period hT A B q hq)).2.2.2

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Compatibility of independently supplied actual finite-order corrections, proved from their equations. -/

noncomputable section

namespace EulerCorrectionAssembly

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionLowerData EulerAllOrderCorrectionData
  EulerCorrectionStabilityBudget EulerInviscidCorrectionCompatibility
  EulerInviscidCorrectionUniqueness EulerVolterraConvolution

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- Adjacent supplied finite corrections coincide after restriction, by actual inviscid uniqueness. -/
theorem FiniteFamily.compatible (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) :
    (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (F.solution (q+1) (hq.trans (Nat.le_succ q))) = F.solution q hq := by
  have hs : StabilityBudget period hT.le
      (lowerData period (A.atOrder period (q+1)) (A.metric.jet q) (A.linear.jet q)
        (fun i => (A.quadratic i).jet q) (A.metric.continuous q) (A.linear.continuous q)
        (fun i => (A.quadratic i).continuous q)) := by
    rw [A.lower_atOrder period q]
    exact C.stabilityBudget period q
  apply inviscid_corrections_compatible period hq T hT.le (A.atOrder period (q+1))
    (A.metric.jet q) (A.linear.jet q) (fun i => (A.quadratic i).jet q)
    (A.metric.continuous q) (A.linear.continuous q) (fun i => (A.quadratic i).continuous q)
    (F.solution (q+1) (hq.trans (Nat.le_succ q)))
    (F.equation (q+1) (hq.trans (Nat.le_succ q))) hs (F.solution q hq)
  · simpa only [A.lower_atOrder period q] using F.equation q hq
  · rw [F.initial, F.initial, map_zero]
  · intro t
    change value period (A.approximation.realization ((q+1)+1) t) ∈ _
    rw [A.approximation.value_eq]
    exact C.divergence t
  · exact F.divergence (q+1) (hq.trans (Nat.le_succ q))
  · exact F.divergence q hq

/-- Adjacent actual finite corrections have the same underlying L² field. -/
theorem FiniteFamily.value_succ (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.solution (q+1) (hq.trans (Nat.le_succ q)) t) =
      value period (F.solution q hq t) :=
  congrArg (fun f => value period (f t)) (F.compatible period C q hq)

/-- All supplied finite corrections have the same actual base L² field. -/
theorem FiniteFamily.value_base (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.solution q hq t) = value period (F.solution 6 le_rfl t) := by
  exact Nat.le_induction (P := fun n hn => value period (F.solution n hn t) =
      value period (F.solution 6 le_rfl t)) rfl
    (fun n hn ih => (F.value_succ period C n hn t).trans ih) q hq

/-- Every other actual finite-order correction with zero trace and the same genuine PDE and divergence condition equals the supplied finite correction.
No comparison estimate or compatibility is assumed. -/
theorem FiniteFamily.unique_at_order (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hi : u ⟨0, le_rfl, hT.le⟩ = 0)
    (hd : ∀ t, value period (u t) ∈ divergenceFreeSpace period A.κ A.direction)
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT.le u r))
        (value period (((A.atOrder period q).coefficients period hq).apply
          ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩))) t) :
    u = F.solution q hq := by
  apply inviscid_correction_unique period hq T hT.le (A.atOrder period q)
    (C.stabilityBudget period q) u (F.solution q hq)
  · rw [hi, F.initial]
  · exact hu
  · exact F.equation q hq
  · intro t
    change value period (A.approximation.realization (q+1) t) ∈ _
    rw [A.approximation.value_eq]
    exact C.divergence t
  · exact hd
  · exact F.divergence q hq

end EulerCorrectionAssembly
end
end EulerChunkUnit

section EulerChunkUnit

/-! Classical lifted closedness of actual smooth representatives of the closed L² gradient space. -/

noncomputable section

namespace EulerClassicalPressureCurl

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerLiftedWeakDerivative EulerNoncompactTransport EulerLiftedCurl
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Product cylinder volume assigns positive measure to every nonempty open set. -/
instance liftMeasure_openPos : MeasureTheory.Measure.IsOpenPosMeasure (liftMeasure period) := by
  unfold liftMeasure
  infer_instance

omit [Fact (0 < period)] in
/-- The scalar directional product rule in the genuine cylinder covering coordinates. -/
theorem fieldDerivative_mul (a : LiftTangent) (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) (x : LiftDomain period) :
    fieldDerivative period a (fun y => f y * g y) x =
      fieldDerivative period a f x * g x + f x * fieldDerivative period a g x := by
  have h := ((((hf x).differentiable (by simp)) 0).hasFDerivAt.mul
    (((hg x).differentiable (by simp)) 0).hasFDerivAt).fderiv
  have he := congrArg (fun L : LiftTangent →L[ℝ] ℝ => L a) h
  simpa +unfoldPartialApp [fieldDerivative, localFieldLift, Pi.mul_def, mul_comm, add_comm] using he

/-- A smooth scalar field times a compact smooth scalar field is integrable. -/
theorem scalar_product_integrable (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hgc : HasCompactSupport g) :
    Integrable (fun x => f x * g x) (liftMeasure period) :=
  ((smoothField_continuous period f hf).mul (smoothField_continuous period g hg)).integrable_of_hasCompactSupport hgc.mul_left

/-- Scalar integration by parts with only the test factor compactly supported. -/
theorem scalar_integration_by_parts_test (a : LiftTangent) (f ψ : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hψ : ∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x))
    (hψc : HasCompactSupport ψ) :
    (∫ x, fieldDerivative period a f x * ψ x ∂liftMeasure period) =
      -(∫ x, f x * fieldDerivative period a ψ x ∂liftMeasure period) := by
  let Df := fieldDerivative period a f
  let Dψ := fieldDerivative period a ψ
  let F := fun n x => fieldDerivative period a (fun y => spatialCutoff period n y * f y) x * ψ x
  let G := fun n x => spatialCutoff period n x * (f x * Dψ x)
  have hDf := fieldDerivative_smooth period a f hf
  have hDψ := fieldDerivative_smooth period a ψ hψ
  have hI := scalar_product_integrable period Df ψ hDf hψ hψc
  have hJ := scalar_product_integrable period f ψ hf hψ hψc
  have hR := scalar_product_integrable period f Dψ hf hDψ (fieldDerivative_compact period a ψ hψc)
  have hs (n : ℕ) (x : LiftDomain period) :
      ContDiff ℝ ∞ (localFieldLift period (fun y => spatialCutoff period n y * f y) x) :=
    (spatialCutoff_smooth period n x).mul (hf x)
  have hFG (n : ℕ) : (∫ x, F n x ∂liftMeasure period) = -(∫ x, G n x ∂liftMeasure period) := by
    have h := scalar_integration_by_parts period a
      (fun y => spatialCutoff period n y * f y) ψ
      (spatialCutoff_compact period n).mul_right hψc (hs n) hψ
    simpa only [F, G, Dψ, mul_assoc] using h
  obtain ⟨M, hM, hMb⟩ := spatialCutoff_derivative_bound period
  have hDc (n : ℕ) (x : LiftDomain period) :
      ‖fieldDerivative period a (spatialCutoff period n) x‖ ≤ M * ‖a‖ := by
    calc
      _ ≤ M * cutoffScale n * ‖a‖ := hMb n x a
      _ ≤ M * 1 * ‖a‖ := by gcongr; exact cutoffScale_le_one n
      _ = _ := by ring
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) (liftMeasure period) :=
    ((smoothField_continuous period _ (fieldDerivative_smooth period a _ (hs n))).mul
      (smoothField_continuous period ψ hψ)).aestronglyMeasurable
  have hFb (n : ℕ) : ∀ᵐ x ∂liftMeasure period,
      ‖F n x‖ ≤ ‖Df x * ψ x‖ + (M * ‖a‖) * ‖f x * ψ x‖ := by
    apply Filter.Eventually.of_forall
    intro x
    have hc := spatialCutoff_bounds period n x
    have hcn : ‖spatialCutoff period n x‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hc.1] using hc.2
    have he : F n x = fieldDerivative period a (spatialCutoff period n) x * (f x * ψ x) +
        spatialCutoff period n x * (Df x * ψ x) := by
      dsimp [F, Df]
      rw [fieldDerivative_mul period a _ f (spatialCutoff_smooth period n) hf]
      ring
    rw [he]
    calc
      _ ≤ ‖fieldDerivative period a (spatialCutoff period n) x‖ * ‖f x * ψ x‖ +
          ‖spatialCutoff period n x‖ * ‖Df x * ψ x‖ := by
        simpa only [norm_mul] using norm_add_le
          (fieldDerivative period a (spatialCutoff period n) x * (f x * ψ x))
          (spatialCutoff period n x * (Df x * ψ x))
      _ ≤ (M * ‖a‖) * ‖f x * ψ x‖ + 1 * ‖Df x * ψ x‖ := by gcongr; exact hDc n x
      _ = _ := by ring
  have hFl : ∀ᵐ x ∂liftMeasure period, Filter.Tendsto (fun n => F n x) Filter.atTop (𝓝 (Df x * ψ x)) := by
    apply Filter.Eventually.of_forall
    intro x
    have hdc : Filter.Tendsto (fun n => fieldDerivative period a (spatialCutoff period n) x)
        Filter.atTop (𝓝 0) := spatialCutoff_derivative_tendsto period x a
    simp_rw [F, fieldDerivative_mul period a _ f (spatialCutoff_smooth period _) hf]
    simpa only [zero_mul, one_mul, zero_add] using ((hdc.mul_const (f x)).add
      ((spatialCutoff_tendsto period x).mul_const (Df x))).mul_const (ψ x)
  have hFt := tendsto_integral_of_dominated_convergence
    (fun x => ‖Df x * ψ x‖ + (M * ‖a‖) * ‖f x * ψ x‖)
    hFm (hI.norm.add (hJ.norm.const_mul (M * ‖a‖))) hFb hFl
  have hGm (n : ℕ) : AEStronglyMeasurable (G n) (liftMeasure period) :=
    ((smoothField_continuous period _ (spatialCutoff_smooth period n)).mul
      ((smoothField_continuous period f hf).mul (smoothField_continuous period Dψ hDψ))).aestronglyMeasurable
  have hGb (n : ℕ) : ∀ᵐ x ∂liftMeasure period, ‖G n x‖ ≤ ‖f x * Dψ x‖ := by
    apply Filter.Eventually.of_forall
    intro x
    have hc := spatialCutoff_bounds period n x
    have hcn : ‖spatialCutoff period n x‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hc.1] using hc.2
    change ‖spatialCutoff period n x * (f x * Dψ x)‖ ≤ ‖f x * Dψ x‖
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcn (norm_nonneg (f x * Dψ x))
  have hGl : ∀ᵐ x ∂liftMeasure period, Filter.Tendsto (fun n => G n x) Filter.atTop (𝓝 (f x * Dψ x)) :=
    Filter.Eventually.of_forall (fun x => by
      simpa only [G, one_mul] using (spatialCutoff_tendsto period x).mul_const (f x * Dψ x))
  have hGt := tendsto_integral_of_dominated_convergence (fun x => ‖f x * Dψ x‖)
    hGm hR.norm hGb hGl
  have hseq : (fun n => ∫ x, F n x ∂liftMeasure period) = fun n => -(∫ x, G n x ∂liftMeasure period) := funext hFG
  rw [hseq] at hFt
  exact tendsto_nhds_unique hFt hGt.neg

/-- A smooth scalar cylinder field annihilating every compact smooth test is pointwise zero. -/
theorem smooth_eq_zero_of_compact_test_integrals (q : LiftDomain period → ℝ)
    (hq : ∀ x, ContDiff ℝ ∞ (localFieldLift period q x))
    (htest : ∀ ψ : LiftDomain period → ℝ, HasCompactSupport ψ →
      (∀ x, ContDiff ℝ ∞ (localFieldLift period ψ x)) →
      (∫ x, q x * ψ x ∂liftMeasure period) = 0) :
    ∀ x, q x = 0 := by
  have hzero (n : ℕ) (x : LiftDomain period) : spatialCutoff period n x * (q x) ^ 2 = 0 := by
    have hcont : Continuous (fun y => spatialCutoff period n y * (q y) ^ 2) :=
      (smoothField_continuous period _ (spatialCutoff_smooth period n)).mul
        ((smoothField_continuous period q hq).pow 2)
    have hcomp : HasCompactSupport (fun y => spatialCutoff period n y * (q y) ^ 2) :=
      (spatialCutoff_compact period n).mul_right
    have hInt : (∫ y, spatialCutoff period n y * (q y) ^ 2 ∂liftMeasure period) = 0 := by
      have hh := htest (fun y => spatialCutoff period n y * q y)
        (spatialCutoff_compact period n).mul_right
        (fun y => (spatialCutoff_smooth period n y).mul (hq y))
      rw [← hh]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by ring)
    have hAE : (fun y => spatialCutoff period n y * (q y) ^ 2) =ᵐ[liftMeasure period] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun y => mul_nonneg (spatialCutoff_bounds period n y).1 (sq_nonneg (q y)))
        (hcont.integrable_of_hasCompactSupport hcomp)).mp hInt
    exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hAE hcont continuous_const) x
  intro x
  have ht := (spatialCutoff_tendsto period x).mul_const ((q x) ^ 2)
  have hseq : (fun n => spatialCutoff period n x * (q x) ^ 2) = fun _ : ℕ => 0 :=
    funext (fun n => hzero n x)
  rw [hseq] at ht
  have hh : (q x) ^ 2 = 0 := by
    simpa only [one_mul] using tendsto_nhds_unique ht tendsto_const_nhds
  exact sq_eq_zero_iff.mp hh

/-- Every smooth representative of an element of the closed lifted gradient space is classically closed. -/
theorem gradientSpace_classical_curl_zero (κ : ℝ) (m : Vector3)
    (p : LiftL2 period) (hp : p ∈ gradientSpace period κ m)
    (g : LiftDomain period → Vector3)
    (hrep : (p : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x i j, (fieldDerivative period (coordinateDirection κ m i) g x) j =
      (fieldDerivative period (coordinateDirection κ m j) g x) i := by
  intro x i j
  let φ : LiftDomain period → ℝ := fun y => g y i
  let χ : LiftDomain period → ℝ := fun y => g y j
  let a := coordinateDirection κ m j
  let b := coordinateDirection κ m i
  have hφ : ∀ y, ContDiff ℝ ∞ (localFieldLift period φ y) :=
    fun y => (EuclideanSpace.proj i : Vector3 →L[ℝ] ℝ).contDiff.comp (hg y)
  have hχ : ∀ y, ContDiff ℝ ∞ (localFieldLift period χ y) :=
    fun y => (EuclideanSpace.proj j : Vector3 →L[ℝ] ℝ).contDiff.comp (hg y)
  let q := fun y => fieldDerivative period a φ y - fieldDerivative period b χ y
  have hqa := fieldDerivative_smooth period a φ hφ
  have hqb := fieldDerivative_smooth period b χ hχ
  have hq : ∀ y, ContDiff ℝ ∞ (localFieldLift period q y) := fun y => (hqa y).sub (hqb y)
  have hzero := smooth_eq_zero_of_compact_test_integrals period q hq (fun ψ hψc hψ => by
    have hw := gradientSpace_weak_curl_zero period κ m hp i j ψ hψc hψ
    have hw' : (∫ y, φ y * fieldDerivative period a ψ y - χ y * fieldDerivative period b ψ y
        ∂liftMeasure period) = 0 := by
      rw [← hw]
      apply integral_congr_ae
      filter_upwards [hrep] with y hy
      rw [hy]
    have hDaψ := fieldDerivative_smooth period a ψ hψ
    have hDbψ := fieldDerivative_smooth period b ψ hψ
    have hIa := scalar_product_integrable period φ (fieldDerivative period a ψ) hφ hDaψ
      (fieldDerivative_compact period a ψ hψc)
    have hIb := scalar_product_integrable period χ (fieldDerivative period b ψ) hχ hDbψ
      (fieldDerivative_compact period b ψ hψc)
    rw [integral_sub hIa hIb] at hw'
    have ha := scalar_integration_by_parts_test period a φ ψ hφ hψ hψc
    have hb := scalar_integration_by_parts_test period b χ ψ hχ hψ hψc
    have hJa := scalar_product_integrable period (fieldDerivative period a φ) ψ hqa hψ hψc
    have hJb := scalar_product_integrable period (fieldDerivative period b χ) ψ hqb hψ hψc
    change (∫ y, (fieldDerivative period a φ y - fieldDerivative period b χ y) * ψ y
      ∂liftMeasure period) = 0
    simp_rw [sub_mul]
    rw [integral_sub hJa hJb]
    linarith)
  have ha : fieldDerivative period a φ x = (fieldDerivative period a g x) i :=
    fieldDerivative_linear period (EuclideanSpace.proj i) g hg a x
  have hb : fieldDerivative period b χ x = (fieldDerivative period b g x) j :=
    fieldDerivative_linear period (EuclideanSpace.proj j) g hg b x
  have hz := hzero x
  change fieldDerivative period a φ x - fieldDerivative period b χ x = 0 at hz
  rw [ha, hb] at hz
  exact (sub_eq_zero.mp hz).symm

end EulerClassicalPressureCurl
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual smooth representatives of the closed divergence-free space have pointwise lifted divergence zero. -/

noncomputable section

namespace EulerClassicalDivergence

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerLiftedWeakDerivative EulerLiftedCurl EulerClassicalPressureCurl
open scoped ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A genuine smooth representative of a weakly lifted-divergence-free L² field has zero pointwise lifted divergence. -/
theorem divergenceFree_classical_divergence_zero (κ : ℝ) (m : Vector3)
    (u : LiftL2 period) (hu : u ∈ divergenceFreeSpace period κ m)
    (g : LiftDomain period → Vector3)
    (hrep : (u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, (∑ i : Fin 3, (fieldDerivative period (coordinateDirection κ m i) g x) i) = 0 := by
  let φ := fun (i : Fin 3) (y : LiftDomain period) => g y i
  let a := coordinateDirection κ m
  let d := fun (i : Fin 3) => fieldDerivative period (a i) (φ i)
  let q := fun y => ∑ i : Fin 3, d i y
  have hφ (i : Fin 3) : ∀ y, ContDiff ℝ ∞ (localFieldLift period (φ i) y) :=
    fun y => (EuclideanSpace.proj i : Vector3 →L[ℝ] ℝ).contDiff.comp (hg y)
  have hd (i : Fin 3) : ∀ y, ContDiff ℝ ∞ (localFieldLift period (d i) y) :=
    fieldDerivative_smooth period (a i) (φ i) (hφ i)
  have hq : ∀ y, ContDiff ℝ ∞ (localFieldLift period q y) := by
    intro y
    change ContDiff ℝ ∞ (fun z => ∑ i : Fin 3, localFieldLift period (d i) y z)
    exact ContDiff.sum (fun i _ => hd i y)
  have hzero := smooth_eq_zero_of_compact_test_integrals period q hq (fun ψ hψc hψ => by
    have hw := weak_divergence_test_integral period κ m hu ψ ⟨hψc,hψ⟩
    have hw' : (∫ y, ∑ i : Fin 3, φ i y * fieldDerivative period (a i) ψ y ∂liftMeasure period) = 0 := by
      rw [← hw]
      apply integral_congr_ae
      filter_upwards [hrep] with y hy
      rw [hy,EuclideanSpace.inner_eq_star_dotProduct]
      change (∑ i : Fin 3, g y i * fieldDerivative period (coordinateDirection κ m i) ψ y) =
        ∑ i : Fin 3, g y i * liftedGradient period κ m ψ y i
      simp_rw [liftedGradient_component]
    have hI (i : Fin 3) := scalar_product_integrable period (d i) ψ (hd i) hψ hψc
    have hJ (i : Fin 3) := scalar_product_integrable period (φ i) (fieldDerivative period (a i) ψ)
      (hφ i) (fieldDerivative_smooth period (a i) ψ hψ) (fieldDerivative_compact period (a i) ψ hψc)
    change (∫ y, (∑ i : Fin 3, d i y) * ψ y ∂liftMeasure period) = 0
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => hI i)]
    calc
      _ = ∑ i : Fin 3, -(∫ y, φ i y * fieldDerivative period (a i) ψ y ∂liftMeasure period) := by
        apply Finset.sum_congr rfl
        intro i _
        exact scalar_integration_by_parts_test period (a i) (φ i) ψ (hφ i) hψ hψc
      _ = -(∫ y, ∑ i : Fin 3, φ i y * fieldDerivative period (a i) ψ y ∂liftMeasure period) := by
        rw [integral_finsetSum _ (fun i _ => hJ i),Finset.sum_neg_distrib]
      _ = 0 := by rw [hw',neg_zero])
  intro x
  calc
    _ = q x := by
      apply Finset.sum_congr rfl
      intro i _
      exact (fieldDerivative_linear period (EuclideanSpace.proj i) g hg (a i) x).symm
    _ = 0 := hzero x

end EulerClassicalDivergence
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual continuous representatives and point evaluation as bounded linear maps on cylinder H3. -/

noncomputable section

namespace EulerSobolevPointEvaluation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerMollifierUniform EulerClassicalPressureCurl
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual continuous representative of a genuine cylinder H3 field. -/
def representative (u : SobolevSpace period 3) : LiftDomain period → Vector3 :=
  Classical.choose (exists_continuous_representative period (value period u) (toJet period u))

/-- The chosen representative is actually continuous. -/
theorem representative_continuous (u : SobolevSpace period 3) : Continuous (representative period u) :=
  (Classical.choose_spec (exists_continuous_representative period (value period u) (toJet period u))).1

/-- The chosen representative agrees almost everywhere with the actual L² field. -/
theorem representative_ae (u : SobolevSpace period 3) :
    (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] representative period u :=
  (Classical.choose_spec (exists_continuous_representative period (value period u) (toJet period u))).2

/-- Continuous representatives of the same actual L² field agree pointwise. -/
theorem representative_eq (u : SobolevSpace period 3) (g : LiftDomain period → Vector3)
    (hg : Continuous g) (hrep : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g) :
    representative period u = g :=
  MeasureTheory.Measure.eq_of_ae_eq ((representative_ae period u).symm.trans hrep)
    (representative_continuous period u) hg

/-- The actual representative obeys the pointwise H3 evaluation bound at every point. -/
theorem representative_bound (u : SobolevSpace period 3) (x : LiftDomain period) :
    ‖representative period u x‖ ≤ sobolevEmbeddingConstant period 3*‖u‖ := by
  have hb : ∀ᵐ y ∂liftMeasure period, ‖representative period u y‖ ≤ sobolevEmbeddingConstant period 3*‖u‖ := by
    filter_upwards [value_ae_bound period (le_refl 3) u,representative_ae period u] with y hy he
    rwa [← he]
  have hc : IsClosed {y | ‖representative period u y‖ ≤ sobolevEmbeddingConstant period 3*‖u‖} :=
    isClosed_le (representative_continuous period u).norm continuous_const
  have hx := MeasureTheory.Measure.dense_of_ae hb x
  rwa [hc.closure_eq] at hx

/-- Addition of actual H3 fields gives pointwise addition of their continuous representatives. -/
theorem representative_add (u v : SobolevSpace period 3) :
    representative period (u+v) = fun x => representative period u x+representative period v x := by
  apply representative_eq period (u+v) _ ((representative_continuous period u).add (representative_continuous period v))
  filter_upwards [Lp.coeFn_add (value period u) (value period v),representative_ae period u,representative_ae period v] with x ha hu hv
  change (value period u+value period v) x = _
  simpa only [Pi.add_apply,hu,hv] using ha

/-- Scalar multiplication of actual H3 fields gives pointwise scalar multiplication of their continuous representatives. -/
theorem representative_smul (c : ℝ) (u : SobolevSpace period 3) :
    representative period (c • u) = fun x => c • representative period u x := by
  apply representative_eq period (c • u) _ ((representative_continuous period u).const_smul c)
  filter_upwards [Lp.coeFn_smul c (value period u),representative_ae period u] with x hs hu
  change (c • value period u) x = _
  simpa only [Pi.smul_apply,hu] using hs

/-- Evaluation of the actual continuous representative is a bounded linear map on cylinder H3. -/
def pointEvaluation (x : LiftDomain period) : SobolevSpace period 3 →L[ℝ] Vector3 :=
  ({ toFun := fun u => representative period u x
     map_add' := fun u v => congrFun (representative_add period u v) x
     map_smul' := fun c u => congrFun (representative_smul period c u) x } :
    SobolevSpace period 3 →ₗ[ℝ] Vector3).mkContinuous (sobolevEmbeddingConstant period 3)
      (fun u => representative_bound period u x)

/-- The bounded evaluation operator returns the value of every actual continuous representative. -/
theorem pointEvaluation_eq (x : LiftDomain period) (u : SobolevSpace period 3)
    (g : LiftDomain period → Vector3) (hg : Continuous g)
    (hrep : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g) :
    pointEvaluation period x u = g x := congrFun (representative_eq period u g hg hrep) x

end EulerSobolevPointEvaluation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint continuity of evaluation of genuine cylinder Sobolev fields. -/

noncomputable section

namespace EulerSobolevJointEvaluation

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevPointEvaluation

variable (period : ℝ) [Fact (0 < period)]

/-- The actual point-evaluation operators have a uniform bound independent of the spatial point. -/
theorem pointEvaluation_norm_le (x : LiftDomain period) :
    ‖pointEvaluation period x‖ ≤ sobolevEmbeddingConstant period 3 :=
  (pointEvaluation period x).opNorm_le_bound
    (sobolevEmbeddingConstant_nonneg period 3) (fun u => representative_bound period u x)

/-- Evaluation is jointly continuous in a genuine H3 field and a cylinder point. -/
theorem pointEvaluation_joint_continuous :
    Continuous (fun p : SobolevSpace period 3 × LiftDomain period =>
      pointEvaluation period p.2 p.1) := by
  apply continuous_prod_of_continuous_lipschitzWith _
    ⟨sobolevEmbeddingConstant period 3, sobolevEmbeddingConstant_nonneg period 3⟩
  · exact fun u => representative_continuous period u
  · intro x
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (f := pointEvaluation period x)
      (K := ⟨sobolevEmbeddingConstant period 3, sobolevEmbeddingConstant_nonneg period 3⟩)
      (pointEvaluation_norm_le period x)

/-- Every continuous genuine H3 path has a jointly continuous actual spatial representative. -/
theorem path_representative_joint_continuous {T : Type*} [TopologicalSpace T]
    (u : C(T, SobolevSpace period 3)) :
    Continuous (fun p : T × LiftDomain period => pointEvaluation period p.2 (u p.1)) :=
  (pointEvaluation_joint_continuous period).comp
    ((u.continuous.comp continuous_fst).prodMk continuous_snd)

end EulerSobolevJointEvaluation
end
end EulerChunkUnit


