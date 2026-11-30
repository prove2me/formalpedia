-- Prove2me | solution 1 for GlobalTheory.SeqCx.LinkSplit.restr_pad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:03:29.843608+00:00
-- url     : https://prove2.me/submissions/f316affd-423a-43db-910f-6c4573249dea

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_74.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLSplitSeqStandardOfStableRangeLe
import Definitions.hex_8c.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainExactAtMapIff
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedSplitSeqAndUniSeqWithMemIff
import Definitions.hex_71.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtLinkInSplitSeqOfExactAtSplitSeq
import Theorems.hex_e1.hex_7c.Thm_GlobalTheory_SeqCx_LinkSplit_pad_apply_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.LinkSplit
variable {R : Type} [CommRing R]
namespace GlobalTheory.SeqCx.LinkSplit
theorem _root_.solution {m N : ℕ} (h : m ≤ N) (v : Fin m → R) : restr h (pad (N := N) v) = v := by
  funext i
  exact pad_apply_lt v _ i.2
end GlobalTheory.SeqCx.LinkSplit
