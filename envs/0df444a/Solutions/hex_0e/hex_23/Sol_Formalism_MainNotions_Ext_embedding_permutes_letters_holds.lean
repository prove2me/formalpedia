-- Prove2me | solution 1 for Formalism.MainNotions.Ext.embedding_permutes_letters_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:22:42.038221+00:00
-- url     : https://prove2.me/submissions/a48a233d-19e2-49eb-860f-897f7b3f4945

import Definitions.hex_e5.hex_2e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EmbeddingPermutesLetters
import Definitions.hex_0b.hex_9e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EmbPerm
import Definitions.hex_07.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharExtend
import Definitions.hex_50.hex_40.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EmbTraceSum
import Definitions.hex_42.hex_fe.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EmbeddingPermutesLettersHolds
import Theorems.hex_0b.hex_fd.Thm_Formalism_MainNotions_Ext_permEmb_holds
import Theorems.hex_93.hex_c4.Thm_Formalism_MainNotions_Ext_embedding_permutes_letters


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.StandardLatticesGL3.EmbeddingPermutesTypes D := embedding_permutes_letters permEmb_holds D
end Formalism.MainNotions.Ext
