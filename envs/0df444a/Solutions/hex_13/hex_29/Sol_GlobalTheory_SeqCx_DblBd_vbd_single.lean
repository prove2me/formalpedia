-- Prove2me | solution 1 for GlobalTheory.SeqCx.DblBd.vbd_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:30.466153+00:00
-- url     : https://prove2.me/submissions/915c7ae0-23fc-49fe-a3ab-5fe8eb25a2d4

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_13.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryCompBoundaryApply
import Definitions.hex_31.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqDoubleComplexBoundaryRelations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.DblBd
namespace GlobalTheory.SeqCx.DblBd
theorem _root_.solution (V W : Type) (z : List V × List W) :
    vbd V W (Finsupp.single z 1) =
      ∑ j ∈ Finset.range z.2.length, (-1 : ℤ) ^ j • Finsupp.single (z.1, z.2.eraseIdx j) (1 : ℤ) := by
  simp [vbd, bd, Finsupp.linearCombination_single, Finsupp.mapDomain_finset_sum,
    Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
end GlobalTheory.SeqCx.DblBd
