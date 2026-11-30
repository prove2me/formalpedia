-- Prove2me | solution 1 for GlobalTheory.UniSeqBasic.orth_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:42:32.04514+00:00
-- url     : https://prove2.me/submissions/4cc05d3d-a111-4ddb-9e1d-10bcc633c04c

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_76.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedAndPermAndLinearEquivInvariantUniM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.UniSeqBasic
namespace GlobalTheory.UniSeqBasic
theorem _root_.solution (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    Symmetric (Orth R M) := fun _ _ h => ⟨h.2, h.1⟩
end GlobalTheory.UniSeqBasic
