-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.locSub_holds2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:34:22.145311+00:00
-- url     : https://prove2.me/submissions/294de58e-ea8b-4f79-b316-509a3ba62c33

import Definitions.hex_32.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_AscSeedOfLocSub
import Definitions.hex_68.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LocSubOf
import Definitions.hex_75.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_FrobRecipHolds
import Definitions.hex_26.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ExistsProj2
import Definitions.hex_ba.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_RestrictAtPointHolds
import Definitions.hex_fb.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_AscSeedHolds2
import Theorems.hex_bb.hex_b1.Thm_PositivityTheory_Rg_Rs_C3_Rap_restrictAtPoint_holds
import Theorems.hex_2a.hex_ac.Thm_PositivityTheory_Rg_Rs_LsTop_locSub_of
import Theorems.hex_96.hex_86.Thm_PositivityTheory_Rg_Rs_existsProj2
import Theorems.hex_4f.hex_90.Thm_PositivityTheory_Rg_Rs_frobRecip_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.Rs
theorem _root_.solution : LocSub := LsTop.locSub_of C3.Rap.restrictAtPoint_holds existsProj2 frobRecip_holds
end PositivityTheory.Rg.Rs
