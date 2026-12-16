-- Prove2me | Definitions.hex_48.hex_63.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFourProfileReaction
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityFourProfileReaction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:26.506245+00:00
-- url     : https://prove2.me/theorems/48636c3a-d041-57b7-aebb-f2517b82bdc4
-- title:
--   Lipschitz constant for the reaction derivative
-- statement:
--   Let $L_\alpha(M)$ denote the Lipschitz constant for the power $z\mapsto z^\alpha$ on $[0,M]$. The reaction derivative constant on that interval is defined by
--   $$
--   L_{R'}(\alpha,M)=(1+\alpha)L_\alpha(M).
--   $$
--
--   This constant measures the change in the derivative of $z(1-z^\alpha)$ between profile values in $[0,M]$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityFourProfileReaction.lean, lines 173-175, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Explicit Lipschitz constant of the reaction derivative on `[0,M]`. -/
def fourProfileReactionDerivativeLip (alpha M : ℝ) : ℝ :=
  (alpha + 1) * rpowLip alpha M
end Chemotaxis.Paper1
end
end


