-- Prove2me | solution 1 for GlobalTheory.T.second_jets_moret_bailly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:56:18.425084+00:00
-- url     : https://prove2.me/submissions/ac937776-26b1-4b64-89a1-4bd9cf5d2caf

import Mathlib
import Definitions.hex_91.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondJetsMoretBailly
import Definitions.hex_57.hex_ed.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsThetaMeanSquareNorm_a4389dd56d14ec00
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondJetsMoretBaillyStatement
import Theorems.hex_01.hex_df.Thm_GlobalTheory_SecJetLem_secJets4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → GlobalTheory.Published.MoretBaillyModel → GlobalTheory.LieHt.SecJets4 := by
  first | exact @GlobalTheory.SecJetLem.secJets4 | exact GlobalTheory.SecJetLem.secJets4 | (intros; apply GlobalTheory.SecJetLem.secJets4 <;> assumption)
end _root_.GlobalTheory.T
