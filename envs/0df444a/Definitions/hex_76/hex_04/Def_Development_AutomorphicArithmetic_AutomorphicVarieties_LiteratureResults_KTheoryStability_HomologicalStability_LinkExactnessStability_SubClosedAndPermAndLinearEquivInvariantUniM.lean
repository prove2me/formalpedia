-- Prove2me | Definitions.hex_76.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedAndPermAndLinearEquivInvariantUniM
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedAndPermAndLinearEquivInvariantUniM
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:28:10.560336+00:00
-- url     : https://prove2.me/theorems/7604e172-c82a-425e-8495-f42fa8d4273e
-- title:
--   Sub Closed And Perm And Linear Equiv Invariant Uni M
-- statement:
--   Definitions and structural lemmas for Sub Closed And Perm And Linear Equiv Invariant Uni M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SubClosedAndPermAndLinearEquivInvariantUniM.lean

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
namespace GlobalTheory.UniSeqBasic
def Orth (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (a b : M × (M →ₗ[R] R)) : Prop := a.2 b.1 = 0 ∧ b.2 a.1 = 0
end GlobalTheory.UniSeqBasic
section
open GlobalTheory.SeqCx Matrix
end


