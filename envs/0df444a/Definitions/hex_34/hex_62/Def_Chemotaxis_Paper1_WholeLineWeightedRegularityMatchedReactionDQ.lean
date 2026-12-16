-- Prove2me | Definitions.hex_34.hex_62.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedReactionDQ
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedReactionDQ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:03.731305+00:00
-- url     : https://prove2.me/theorems/3462e08f-d18f-5771-86f0-fad2744c4ac0
-- title:
--   Shifted reaction quotient coefficients
-- statement:
--   Let $L_\alpha(M)$ be the reaction Lipschitz constant at level $M$, and let $D_\alpha(M)$ be the Lipschitz constant for the reaction derivative in the four-profile comparison. The bundle defines two coefficients for the cap-weighted spatial difference quotient of the shifted reaction
--   $$
--   S=1+L_\alpha(M)+M D_\alpha(M),\qquad V=\eta S+D_\alpha(M)D_U.
--   $$
--   Here $\eta$ is the weight exponent and $D_U$ is the reference-profile derivative bound.
--
--   The coefficient $S$ multiplies the perturbation quotient contribution, while $V$ multiplies the contribution from the perturbation values.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityMatchedReactionDQ.lean, lines 12-20, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Definitions.hex_48.hex_63.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFourProfileReaction
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
def capShiftedReactionSpatialDQSelfConst
    (p : CMParams) (M : ℝ) : ℝ :=
  1 + reactionLip p.α M +
    fourProfileReactionDerivativeLip p.α M * M
def capShiftedReactionSpatialDQValueConst
    (p : CMParams) (M eta DU : ℝ) : ℝ :=
  capShiftedReactionSpatialDQSelfConst p M * eta +
    fourProfileReactionDerivativeLip p.α M * DU
end Chemotaxis.Paper1
end
end


