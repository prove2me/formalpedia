-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25103
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:06.90443+00:00
-- url     : https://prove2.me/submissions/28daa216-396c-4d2f-8143-f7017f5c6496

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_d1.hex_e9.Thm_OAI_UniversalTensorSquare_sg5444
import Theorems.hex_ec.hex_77.Thm_OAI_UniversalTensorSquare_sg6910

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,3,3,2,2,2,2,2,2,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [8,7,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg23 _root_.OAI.UniversalTensorSquare.sg5444
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6910

end UniversalTensorSquare
end
end OAI
