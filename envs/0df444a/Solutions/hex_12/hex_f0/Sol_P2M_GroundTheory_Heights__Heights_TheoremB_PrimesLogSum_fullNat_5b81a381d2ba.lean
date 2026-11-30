-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_PrimesLogSum_fullNat_5b81a381d2ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:58.435683+00:00
-- url     : https://prove2.me/submissions/fa5eb58a-8766-4873-816f-a06d59897cdb

import Mathlib
import Definitions.hex_b9.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPrimeLogSum
import Definitions.hex_f8.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ImportsBis
import Definitions.hex_71.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PPrimesLogSum
import Theorems.hex_a9.hex_96.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_PrimesLogSum_full_767323173842
import Theorems.hex_06.hex_31.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_PrimeLogSum_full_8c7b028900ff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open GroundTheory.Heights₂.Heights.TheoremB.PrimesLogSum
namespace GroundTheory.Heights₂.Heights.TheoremB.PrimesLogSum
theorem _root_.solution : NineStatements.PrimeLogSum.Statement :=
  NineStatements.PrimeLogSum.full
end GroundTheory.Heights₂.Heights.TheoremB.PrimesLogSum
