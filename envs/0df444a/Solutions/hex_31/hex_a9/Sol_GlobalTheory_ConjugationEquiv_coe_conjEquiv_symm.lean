-- Prove2me | solution 1 for GlobalTheory.ConjugationEquiv.coe_conjEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:57:10.658972+00:00
-- url     : https://prove2.me/submissions/d1ed0bd5-315c-47c8-9a46-d237a6f7e9f1

import Mathlib
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CoeConjEquivSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjugationEquiv
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.ConjugationEquiv
theorem _root_.solution (N : Subgroup G) (b : G)
    (hb : ∀ u : G, u ∈ N ↔ b * u * b⁻¹ ∈ N) (u : N) :
    (((conjEquiv N b hb).symm u : N) : G) = b⁻¹ * (u : G) * b := rfl
end GlobalTheory.ConjugationEquiv
