-- Prove2me | Definitions.hex_08.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent
-- name    : GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:41:11.496375+00:00
-- url     : https://prove2.me/theorems/08c5a7ba-e5b1-41db-b5f7-15f4d2412fa2
-- title:
--   PSh Tot Independent
-- statement:
--   Definitions and structural lemmas for PSh Tot Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShTotIndependent.lean

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
def shTotForm (a b : Fin d.f → ℚ) : MvPolynomial (Idx d) ℚ :=
  ∑ τ : Fin d.f, (C (a τ) * ∑ i ∈ univ.filter (fun i : Fin d.N => i.val < d.j), X (τ, i) +
    C (b τ) * ∑ i : Fin d.N, X (τ, i))
end GroundTheory.Heights₂.Heights.TheoremB


