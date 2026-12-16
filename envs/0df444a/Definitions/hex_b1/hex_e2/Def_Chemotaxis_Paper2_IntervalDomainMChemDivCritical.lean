-- Prove2me | Definitions.hex_b1.hex_e2.Def_Chemotaxis_Paper2_IntervalDomainMChemDivCritical
-- name    : Chemotaxis_Paper2_IntervalDomainMChemDivCritical
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:43.298938+00:00
-- url     : https://prove2.me/theorems/b1e2e52e-b09c-5014-81be-438d804d8fd0
-- title:
--   Damping and net growth coefficients at a spatial minimum
-- statement:
--   For a spatial slice ceiling $M$, the definitions introduce a damping coefficient and the corresponding net linear growth rate for the general-mobility equation. Writing $C_\beta$ for the flux-bound coefficient as a function of its argument, they are
--   $$
--   D(M)=|\chi_0|M^{m-1}C_\beta(\nu M^\gamma)+bM^\alpha,\qquad r(M)=a-D(M).
--   $$
--
--   The damping coefficient collects the chemotactic and logistic contributions multiplying the spatial minimum in its differential inequality. The net rate records the linear growth remaining after these contributions are subtracted.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMChemDivCritical.lean, lines 86-96, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Definitions.hex_88.hex_93.Def_Chemotaxis_Paper2_IntervalDomainFluxCoeffBound
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMMinPersistence
/-- The coefficient multiplying the minimum in the faithful general-`m`
Hamilton inequality. -/
def generalMMinSlopeConst (p : CM2Params) (M : ℝ) : ℝ :=
  |p.χ₀| * (M ^ (p.m - 1) *
    Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β (p.ν * M ^ p.γ)) +
    p.b * M ^ p.α
/-- Net linear growth left at a spatial minimum after bounding the faithful
chemotaxis and logistic damping terms by a slice ceiling. -/
def generalMMinGrowthRate (p : CM2Params) (M : ℝ) : ℝ :=
  p.a - generalMMinSlopeConst p M
end Chemotaxis.Paper2.IntervalDomainMMinPersistence
end
end


