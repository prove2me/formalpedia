-- Prove2me | Definitions.hex_38.hex_1f.Def_Chemotaxis_Paper1_WavePaperStationaryFloor
-- name    : Chemotaxis_Paper1_WavePaperStationaryFloor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:27.707986+00:00
-- url     : https://prove2.me/theorems/381f5417-e351-5edb-84b9-2c43954786b0
-- title:
--   Green source representation with a left limit
-- statement:
--   For fixed real $c$ and $\lambda$, a stationary profile $U$ on $\mathbb R$ has the specified source representation if there exist a continuous function $R$ on $\mathbb R$ and real constants $B,L$ such that
--   $$
--   |R(y)|\le B\quad\text{for every }y\in\mathbb R,\qquad \lim_{y\to-\infty}R(y)=L,\qquad U(x)=(G_{c,\lambda}*R)(x)\quad\text{for every }x\in\mathbb R.
--   $$
--   Here $G_{c,\lambda}$ denotes the Green kernel for the wave resolvent.
--
--   The condition supplies bounded continuous source data for analyzing the left tail of the stationary profile through convolution. It prescribes a left limit of the source, not a left limit of $U$ or a condition at $+\infty$.
-- source:
--   Chemotaxis/Paper1/WavePaperStationaryFloor.lean, lines 46-51, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8f.hex_8c.Def_Chemotaxis_Paper1_WaveGreenIdentity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
namespace Chemotaxis.Paper1
noncomputable section
open Filter Topology MeasureTheory Real Set
/-- Explicit Green source-tail data for a stationary profile.  This is the
non-flat analytic datum needed by the convolution-tail argument. -/
def FrozenStationaryGreenSourceTail (c lam : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ R : ℝ → ℝ, ∃ B L : ℝ,
    Continuous R ∧ (∀ y, |R y| ≤ B) ∧ Tendsto R atBot (𝓝 L) ∧
      U = fun x => greenConv c lam R x
end
end Chemotaxis.Paper1
end


