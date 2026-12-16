-- Prove2me | Definitions.hex_4f.hex_10.Def_Chemotaxis_Paper1_WaveRotheSchauder
-- name    : Chemotaxis_Paper1_WaveRotheSchauder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:05.070594+00:00
-- url     : https://prove2.me/theorems/4f10461f-a50a-5e2c-b655-0683dabe7adc
-- title:
--   Monotone Wave Trap with a Prescribed Lower Barrier
-- statement:
--   For $\kappa,M\in\mathbb R$ and $\phi\colon\mathbb R\to\mathbb R$, the lower-constrained class consists of profiles $U\colon\mathbb R\to\mathbb R$ that belong to the monotone wave trap, with $U$ nonincreasing and bounded between zero and the upper barrier $\min\{M,e^{-\kappa x}\}$, and that satisfy
--   $$
--   \phi(x)\le U(x)\qquad(x\in\mathbb R).
--   $$
--   No separate positivity condition is imposed on $\phi$. The auxiliary implications recover ordinary trap membership and the pointwise lower bound separately from membership in this class.
--
--   The class specifies the additional pointwise constraint on profiles while retaining the original monotone wave trap.
-- source:
--   Chemotaxis/Paper1/WaveRotheSchauder.lean, lines 53-69, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Lower-pinned monotone trap: the usual monotone wave trap plus a pointwise
positive lower barrier `φ ≤ U`. -/
def InLowerPinnedMonotoneTrap
    (κ M : ℝ) (φ : ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  InMonotoneWaveTrapSet κ M U ∧ ∀ x, φ x ≤ U x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
namespace InLowerPinnedMonotoneTrap
theorem bare {κ M : ℝ} {φ U : ℝ → ℝ}
    (hU : InLowerPinnedMonotoneTrap κ M φ U) :
    InMonotoneWaveTrapSet κ M U :=
  hU.1
theorem lower {κ M : ℝ} {φ U : ℝ → ℝ}
    (hU : InLowerPinnedMonotoneTrap κ M φ U) :
    ∀ x, φ x ≤ U x :=
  hU.2
end InLowerPinnedMonotoneTrap
end Chemotaxis.Paper1
end
end


