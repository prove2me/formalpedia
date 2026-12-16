-- Prove2me | Definitions.hex_e4.hex_d1.Def_Chemotaxis_SlowChemotaxis_FiniteTimeVanishing
-- name    : Chemotaxis_SlowChemotaxis_FiniteTimeVanishing
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:24.018264+00:00
-- url     : https://prove2.me/theorems/e4d16f99-f4d8-5757-aaa8-c96598c26722
-- title:
--   Offset ramp datum and offset-independent mass
-- statement:
--   For $\varepsilon\in\mathbb R$, define an initial profile on $[0,1]$ and the mass of its offset-independent part by
--   $$
--   u_{0,\varepsilon}(x)=\varepsilon+(2x-1)_+,\qquad M=\int_0^1(2x-1)_+\,dx.
--   $$
--   Here $r_+=\max\{r,0\}$.
--
--   The profile varies through a constant offset, while $M$ records only the contribution of the ramp to the initial mass.
-- source:
--   Chemotaxis/SlowChemotaxis/FiniteTimeVanishing.lean, lines 31-70, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
noncomputable section
namespace Chemotaxis.SlowChemotaxis
/-- The initial datum `ε + (2x - 1)₊`. -/
def stepDatum (ε : ℝ) (x : intervalDomainPoint) : ℝ := ε + max 0 (2 * x.1 - 1)
/-- The mass of the part of the datum that does not depend on `ε`. -/
def stepMass : ℝ := ∫ x in (0 : ℝ)..1, max 0 (2 * x - 1)
end Chemotaxis.SlowChemotaxis
end
end


