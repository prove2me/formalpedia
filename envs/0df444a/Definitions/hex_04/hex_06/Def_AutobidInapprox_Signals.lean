-- Prove2me | Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
-- name    : AutobidInapprox_Signals
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:50.545625+00:00
-- url     : https://prove2.me/theorems/0406192b-7e23-5b94-a8c9-aa4635bfd627
-- title:
--   γ-approximate signals (Definition 3.16)
-- statement:
--   Signals are $\gamma$-approximate if $\gamma v_{ij}\le\mathrm{sig}_{ij}\le v_{ij}$ for every autobidder $i$ and item $j$. The signal $\mathrm{sig}_{ij}$ is used as autobidder $i$'s reserve price for item $j$ (see the Model definition); $\gamma\in[0,1)$ is assumed by every result that uses signals.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Definition 3.16, p. 17 (PDF 19)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

namespace Instance

variable {N S : Type} (I : Instance N S)

/-- **γ-approximate signals** (Definition 3.16, arXiv:2602.09110v1, p. 17; Balseiro et al. 2021):
the signal of every autobidder `i` for every item `j` satisfies `sig_{ij} ∈ [γ · v_{ij}, v_{ij}]`.
The signal `I.signal i j` is used as autobidder `i`'s reserve price on item `j`
(see `Instance.effReserve`). The parameter `γ ∈ [0, 1)` is a hypothesis of the results that use
this definition. -/
def GammaSignals (γ : ℝ) : Prop :=
  ∀ i j, γ * I.val i j ≤ I.signal i j ∧ I.signal i j ≤ I.val i j

end Instance

end AutobidInapprox


