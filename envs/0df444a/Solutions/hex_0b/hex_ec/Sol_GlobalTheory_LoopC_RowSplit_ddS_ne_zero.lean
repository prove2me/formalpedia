-- Prove2me | solution 1 for GlobalTheory.LoopC.RowSplit.ddS_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:37:21.126018+00:00
-- url     : https://prove2.me/submissions/5ecdbac0-4159-4f49-a84d-899015069df4

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
namespace GlobalTheory.LoopC.RowSplit
theorem _root_.solution (D : D7) : ddS D ≠ 0 := by
  unfold ddS
  rw [FractionalIdeal.coeIdeal_ne_zero, Ne, Ideal.map_eq_bot_iff_of_injective
    (FaithfulSMul.algebraMap_injective _ _)]
  exact differentIdeal_ne_bot
end GlobalTheory.LoopC.RowSplit
