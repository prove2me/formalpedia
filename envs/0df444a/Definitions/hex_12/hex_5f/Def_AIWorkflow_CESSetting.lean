-- Prove2me | Definitions.hex_12.hex_5f.Def_AIWorkflow_CESSetting
-- name    : AIWorkflow_CESSetting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:18.025582+00:00
-- url     : https://prove2.me/theorems/125f5285-7c89-5d58-ba51-1cb71145c126
-- title:
--   Appendix-C aggregation parameters, density, aggregates, and restricted locus
-- statement:
--   Appendix-C parameters have $\rho<0$, $\theta_A>0$, $\theta_M\ge0$, $\theta_A+\theta_M<1$, positive common skill-adjusted requirements $\tau_A,\tau_M$, and restriction (C.12). The output density is exactly (C.13). Aggregate output, AI-management labor, manual labor, and normalized capital $K=1$ are the integrals in (C.10) over producing firms $[u,1]$. Their participation-threshold image is the one-dimensional aggregation locus; the CES expression is (9)/(C.8).
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, Section 6.1 and Appendix C, p. 29 and OA-21-OA-30 (PDF 29, 66-75)

import Mathlib

open MeasureTheory

namespace AIWorkflow

/-- Appendix C's common organization and CES parameters.  Fixed `τA, τM` encode the common
ex-ante AI strategy and job design; (C.12) ties those requirements to the CES weights. -/
structure CESSetting where
  rho : ℝ
  thetaA : ℝ
  thetaM : ℝ
  tauA : ℝ
  tauM : ℝ
  rho_neg : rho < 0
  thetaA_pos : 0 < thetaA
  thetaM_nonneg : 0 ≤ thetaM
  weights_lt_one : thetaA + thetaM < 1
  tauA_pos : 0 < tauA
  tauM_pos : 0 < tauM
  restriction_C12 :
    thetaA * Real.rpow tauA rho + thetaM * Real.rpow tauM rho = 1

/-- The effective-AI-quality output density (C.13). -/
noncomputable def qualityDensity (S : CESSetting) (α : ℝ) : ℝ :=
  (1 / (1 - S.rho)) *
    Real.rpow ((1 - S.thetaA - S.thetaM) /
      (S.thetaA * Real.rpow S.tauA S.rho)) (1 / S.rho) *
    Real.rpow α (1 / (S.rho - 1)) *
    Real.rpow (1 - Real.rpow α (S.rho / (S.rho - 1)))
      (-(1 + S.rho) / S.rho)

/-- Aggregate output in (C.10) at participation threshold `u`. -/
noncomputable def aggregateOutput (S : CESSetting) (u : ℝ) : ℝ :=
  ∫ α in Set.Icc u 1, qualityDensity S α

/-- Aggregate AI-management labor in (C.10). -/
noncomputable def aggregateAI (S : CESSetting) (u : ℝ) : ℝ :=
  S.tauA * ∫ α in Set.Icc u 1, qualityDensity S α / α

/-- Aggregate manual labor in (C.10); common `τM` forces `M = τM Y`. -/
noncomputable def aggregateManual (S : CESSetting) (u : ℝ) : ℝ :=
  S.tauM * aggregateOutput S u

/-- Capital is normalized to one throughout Appendix C. -/
def aggregateCapital (_S : CESSetting) (_u : ℝ) : ℝ := 1

/-- The three-input CES expression in (9)/(C.8). -/
noncomputable def cesOutput (S : CESSetting) (A M K : ℝ) : ℝ :=
  Real.rpow
    (S.thetaA * Real.rpow A S.rho + S.thetaM * Real.rpow M S.rho +
      (1 - S.thetaA - S.thetaM) * Real.rpow K S.rho)
    (1 / S.rho)

/-- The one-dimensional input locus induced by common `(T,J,τM)`, parameterized by the
participation threshold `u`; it is not the set of arbitrary triples `(A,M,K)`. -/
def OnAggregationLocus (S : CESSetting) (A M K : ℝ) : Prop :=
  ∃ u ∈ Set.Ioo (0 : ℝ) 1,
    A = aggregateAI S u ∧ M = aggregateManual S u ∧ K = aggregateCapital S u

end AIWorkflow


