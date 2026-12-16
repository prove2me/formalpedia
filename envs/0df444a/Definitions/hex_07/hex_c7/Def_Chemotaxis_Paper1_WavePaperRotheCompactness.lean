-- Prove2me | Definitions.hex_07.hex_c7.Def_Chemotaxis_Paper1_WavePaperRotheCompactness
-- name    : Chemotaxis_Paper1_WavePaperRotheCompactness
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:24.747051+00:00
-- url     : https://prove2.me/theorems/07c75ebe-0d8f-59c0-8340-55238540c25b
-- title:
--   Whole-line Green representation with a left source limit
-- statement:
--   For real parameters $c$ and $\lambda$, a profile $U\colon\mathbb R\to\mathbb R$ has this representation if there exist a continuous source $R\colon\mathbb R\to\mathbb R$ and constants $B,L\in\mathbb R$ such that
--   $$
--   |R(y)|\le B\quad\text{for all }y\in\mathbb R,\qquad \lim_{y\to-\infty}R(y)=L,\qquad U(x)=(G_{c,\lambda}*R)(x)\quad\text{for all }x\in\mathbb R.
--   $$
--   Here $G_{c,\lambda}$ is the whole-line Green kernel.
--
--   The property records the bounded continuous source representation and its left-hand limit for use in the closed-graph formulation of the adaptive Green step. It imposes no right-hand source limit.
-- source:
--   Chemotaxis/Paper1/WavePaperRotheCompactness.lean, lines 27-32, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8f.hex_8c.Def_Chemotaxis_Paper1_WaveGreenIdentity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Whole-line source-tail representation retained by the adaptive Green
closed graph. -/
def PaperGreenSourceTailData (c lam : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ R : ℝ → ℝ, ∃ B L : ℝ,
    Continuous R ∧ (∀ y, |R y| ≤ B) ∧ Tendsto R atBot (nhds L) ∧
      U = fun x => greenConv c lam R x
end Chemotaxis.Paper1
end
end


