-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcB_F_BlockFiniteConvolution_blkGrowth__9c25ed5eef0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:20.174698+00:00
-- url     : https://prove2.me/submissions/1c799da9-b3bf-4139-b68f-f456fee7368d

import Definitions.hex_ec.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_Imports
import Definitions.hex_0a.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_ImportsAlt
import Theorems.hex_44.hex_e3.Thm_P2M_PositivityTheory_Rg_BcB_F_BlockFiniteConvolution_blkOp__f6bc43074936
import Theorems.hex_6d.hex_15.Thm_P2M_PositivityTheory_Rg_BcB_F_BlockFiniteConvolution_blkWord__714c24b3fb2f
import Theorems.hex_b6.hex_55.Thm_PositivityTheory_Rg_BcB_F_blkGrowth
import Theorems.hex_38.hex_fe.Thm_PositivityTheory_Rg_BcB_F_blkSum
import Theorems.hex_fb.hex_3c.Thm_PositivityTheory_Rg_BcB_F_ellLin_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.BlockFiniteConvolution
namespace PositivityTheory.Rg.BcB.F.BlockFiniteConvolution
theorem _root_.solution : BlockEllipticGrowth := blkGrowth blkOp₀ blkWord₀ blkSum ellLin_holds
end PositivityTheory.Rg.BcB.F.BlockFiniteConvolution
