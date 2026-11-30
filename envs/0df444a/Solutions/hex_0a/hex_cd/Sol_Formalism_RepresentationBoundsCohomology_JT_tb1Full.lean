-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.tb1Full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:09:54.360108+00:00
-- url     : https://prove2.me/submissions/242066d1-a114-4311-a6cd-5f197834b999

import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
import Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
import Theorems.hex_02.hex_c5.Thm_Formalism_RepresentationBoundsCohomology_JT_transport
import Theorems.hex_a1.hex_54.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_tbFull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution : StatTB1Full := by
  intro ℓ _ O _ X _ _ F x B u w s m e d U h
  obtain ⟨a1, a2, a3, a4, a5, hd, L, K, T, i1, i2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    b12, b13, b14, b15, b16⟩ := h
  have h' := B.map_f _ (tbFull ℓ u w s m e d a1 a2 a3 a4 a5 U B.D L K T i1 i2 hd b1 b2 b3 b4 b5 b6
    b7 b8 b9 b10 b11 b12 b13 b14 b15 b16)
  rw [transport O, B.map_y] at h'
  exact h'
end Formalism.RepresentationBoundsCohomology.JT
