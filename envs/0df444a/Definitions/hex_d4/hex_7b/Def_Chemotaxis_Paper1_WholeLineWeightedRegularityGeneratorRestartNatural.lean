-- Prove2me | Definitions.hex_d4.hex_7b.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGeneratorRestartNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityGeneratorRestartNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:00.651899+00:00
-- url     : https://prove2.me/theorems/d47bfba1-c453-51fa-96ee-2700b1e453cb
-- title:
--   Undamped Duhamel candidate for a weighted moving heat restart
-- statement:
--   Let $S_{\eta,c}$ denote the full exponentially conjugated moving heat semigroup on $L^2(\mathbb R)$. For $\eta,c,a\in\mathbb R$, datum $Z_0\in L^2(\mathbb R)$, and forcing $F$ from $\mathbb R$ into $L^2(\mathbb R)$, the candidate at $t\in\mathbb R$ is defined by
--   $$
--   S_{\eta,c}(t-a)Z_0+\int_a^t S_{\eta,c}(t-q)F(q)\,dq.
--   $$
--
--   This is the mild restart candidate based at $a$. It combines propagation of the restart datum with accumulation of the forcing under the full semigroup, without a separate damping factor.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGeneratorRestartNatural.lean, lines 395-401, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- The undamped full-generator Duhamel candidate based at `a`. -/
def weightedMovingHeatFullGeneratorCandidate
    (eta c a : ℝ) (Z₀ : WholeLineRealL2)
    (F : ℝ → WholeLineRealL2) (t : ℝ) : WholeLineRealL2 :=
  weightedMovingHeatL2Semigroup eta c (t - a) Z₀ +
    ∫ q in a..t,
      weightedMovingHeatL2Semigroup eta c (t - q) (F q)
end Chemotaxis.Paper1
end
end


