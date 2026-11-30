-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D9p4_c45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:17.288349+00:00
-- url     : https://prove2.me/submissions/38e93474-d2fe-49fc-95e2-8d2cb77228fa

import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Definitions.hex_c3.hex_74.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_all
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound
import Theorems.hex_d9.hex_50.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p4_all
import Definitions.hex_e1.hex_e7.Def_PinwheelDensity_ExactRange_Tree_m5D9p4_c45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover

def chHoles_m5D9p4_c45 : List Region :=
  []

end PinwheelDensity.ExactRange.Cover

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨247, 1600, true⟩, ⟨31, 200, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨23, 215, true⟩, ⟨1, 5, false⟩), (⟨8, 75, true⟩, ⟨1, 5, false⟩), (⟨5, 54, true⟩, ⟨1, 5, false⟩), (⟨3, 43, true⟩, ⟨1, 5, false⟩), (⟨1, 74, true⟩, ⟨1, 16, false⟩), (⟨0, 1, true⟩, ⟨1, 24, false⟩)] := by
  refine chunk_sound _ certM5D9p4All certOK_m5D9p4_all chHoles_m5D9p4_c45 ?_
    tree_m5D9p4_c45
    _ (by decide +kernel)
  simp [chHoles_m5D9p4_c45]
