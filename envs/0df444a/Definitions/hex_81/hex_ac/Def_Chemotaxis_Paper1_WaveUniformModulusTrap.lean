-- Prove2me | Definitions.hex_81.hex_ac.Def_Chemotaxis_Paper1_WaveUniformModulusTrap
-- name    : Chemotaxis_Paper1_WaveUniformModulusTrap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:49:46.521997+00:00
-- url     : https://prove2.me/theorems/81acac74-43b0-51f2-9450-0beab70bb070
-- title:
--   Monotone wave traps with a common spatial modulus
-- statement:
--   The uniform-modulus trap consists of profiles $u$ in the monotone wave trap with its prescribed order bounds at parameters $\kappa$ and $M$, subject to a common global Lipschitz bound $L$. The lower-pinned version also fixes a profile $\phi$ and requires it to lie below $u$ at every point. The respective added conditions are
--   $$|u(x)-u(y)|\le L|x-y|\qquad(x,y\in\mathbb R),\qquad \phi(x)\le u(x)\qquad(x\in\mathbb R).$$
--
--   The common modulus supplies equicontinuity on compact intervals for compactness in the topology of locally uniform convergence. The lower-pinned version retains the extra pointwise lower constraint.
-- source:
--   Chemotaxis/Paper1/WaveUniformModulusTrap.lean, lines 11-24, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The compact-open strengthening of the monotone wave trap: in
addition to
the paper order bounds, every profile has the same global spatial modulus.
A uniform `C^{2,β}` estimate implies this field through its first-derivative
bound; only this consequence is needed for compactness in `C⁰_loc`. -/
structure InUniformModulusMonotoneWaveTrap
    (κ M L : ℝ) (u : ℝ → ℝ) : Prop where
  bare : InMonotoneWaveTrapSet κ M u
  modulus : ∀ x y, |u x - u y| ≤ L * |x - y|
/-- The lower-pinned version used by the Paper 1 construction. -/
structure InLowerPinnedUniformModulusMonotoneTrap
    (κ M L : ℝ) (φ u : ℝ → ℝ) : Prop where
  uniformTrap : InUniformModulusMonotoneWaveTrap κ M L u
  lower : ∀ x, φ x ≤ u x
end Chemotaxis.Paper1
end
end


