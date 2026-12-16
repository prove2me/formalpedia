-- Prove2me | Definitions.hex_8e.hex_37.Def_Chemotaxis_Paper1_WholeLineEnergyTimeLeibnizPDE
-- name    : Chemotaxis_Paper1_WholeLineEnergyTimeLeibnizPDE
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:54.76153+00:00
-- url     : https://prove2.me/theorems/8e378709-b1ab-50b4-b538-a42e4fa634a1
-- title:
--   Whole-line half-energy and its formal time term
-- statement:
--   For real-valued fields $\phi$ and $v$ on $\mathbb R\times\mathbb R$, the definitions introduce the half-energy density $\tfrac12\phi(t,x)^2$ and its formal time derivative density $\phi(t,x)v(t,x)$, where $v$ represents the proposed time derivative of $\phi$. Their spatial integrals are
--   $$
--   E(t)=\int_{\mathbb R}\frac12\phi(t,x)^2\,dx,\qquad T(t)=\int_{\mathbb R}\phi(t,x)v(t,x)\,dx.
--   $$
--
--   These definitions distinguish the whole-line energy from the spatially integrated term that would represent its time derivative. They do not assert that $v=\partial_t\phi$ or that $E'(t)=T(t)$.
-- source:
--   Chemotaxis/Paper1/WholeLineEnergyTimeLeibnizPDE.lean, lines 35-53, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Whole-line half-energy `1/2 ∫ phi(t,x)^2 dx`. -/
def wholeLineHalfEnergy (phi : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, (1 / 2 : ℝ) * (phi t x) ^ 2
/-- The half-energy integrand. -/
def wholeLineHalfEnergyIntegrand (phi : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (phi t x) ^ 2
/-- The formal time derivative of the half-energy integrand. -/
def wholeLineHalfEnergyIntegrandDeriv
    (phi phi_t : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  phi t x * phi_t t x
/-- Weighted time-derivative term `∫ phi phi_t`. -/
def wholeLineWeightedTimeTerm
    (phi phi_t : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, wholeLineHalfEnergyIntegrandDeriv phi phi_t t x
end Chemotaxis.Paper1
end
end


