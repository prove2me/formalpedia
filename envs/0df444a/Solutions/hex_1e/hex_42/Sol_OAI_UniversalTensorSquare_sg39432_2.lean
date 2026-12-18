-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39432
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:04.151355+00:00
-- url     : https://prove2.me/submissions/5daee9ec-ea98-4340-a1f8-f5a724a7f555

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_fc.hex_8a.Thm_OAI_UniversalTensorSquare_sg17839

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,8,6,3,2,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17839

end UniversalTensorSquare
end
end OAI
