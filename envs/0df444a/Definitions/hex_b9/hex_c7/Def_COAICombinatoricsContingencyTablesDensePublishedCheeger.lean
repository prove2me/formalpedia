-- Prove2me | Definitions.hex_b9.hex_c7.Def_COAICombinatoricsContingencyTablesDensePublishedCheeger
-- name    : COAICombinatoricsContingencyTablesDensePublishedCheeger
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:36:40.791984+00:00
-- url     : https://prove2.me/theorems/b9c776b0-99cd-514a-a140-5b24880a82e4
-- title:
--   Contingency COAICombinatoricsContingencyTablesDensePublishedCheeger
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_74.hex_85.Def_COAICombinatoricsMatroidCountingCommonBasesW2
import Definitions.hex_be.hex_b1.Def_COAICombinatoricsMatroidCountingCommonBasesX2
import Definitions.hex_37.hex_30.Def_COAICombinatoricsMatroidCountingCommonBasesY2
import Definitions.hex_91.hex_82.Def_COAICombinatoricsMatroidCountingCommonBasesZ2

namespace OAI

/-!
# The published finite-chain Cheeger input

Levin and Peres, *Markov Chains and Mixing Times*, second edition (2017),
Theorem 13.10, equation (13.6), lower bound, together with the variational
characterization in Lemma 13.7. The theorem is attributed there to Sinclair
and Jerrum (1989) and Lawler and Sokal (1988).
Source: https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf

The finite reversible lazy-chain Poincaré consequence is expressed using
stationary cut flow and the symmetric Dirichlet energy.
-/

namespace ContingencyTables.PublishedInputs

open CommonBasesFPRAS
open scoped BigOperators Classical

noncomputable section

variable (X : Type*) [Fintype X]

/-- The smallest Cheeger consequence needed here. The cut inequality uses
unnormalized stationary flow across each cut once; `energy` includes the
usual factor one half in its symmetric pair-sum formula. -/
def FiniteCheeger : Prop :=
  ∀ (C : FiniteChain X) (κ : ℝ), 0 < κ →
    (∀ S : Finset X,
      κ * min (∑ x ∈ S, C.π x) (∑ x ∈ Sᶜ, C.π x) ≤
        ∑ x ∈ S, ∑ y ∈ Sᶜ, C.π x * C.P x y) →
    ∀ f : X → ℝ, C.variance f ≤ (2 / κ ^ 2) * C.energy f

end

end ContingencyTables.PublishedInputs

end OAI


